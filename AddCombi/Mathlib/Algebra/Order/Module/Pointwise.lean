module

public import Mathlib.Algebra.Order.Module.Pointwise
public import Mathlib.Order.Interval.Set.OrderIso

public section

open scoped Pointwise

namespace Set
variable {α β : Type*} [Preorder α] [Preorder β] [GroupWithZero α] [Zero β]
  [MulActionWithZero α β] [PosSMulMono α β] [PosSMulReflectLE α β] {a : α}

@[simp]
lemma smul_Icc_of_pos (ha : 0 < a) (b c : β) : a • Icc b c = Icc (a • b) (a • c) :=
  (OrderIso.smulRight ha).image_Icc b c

end Set
