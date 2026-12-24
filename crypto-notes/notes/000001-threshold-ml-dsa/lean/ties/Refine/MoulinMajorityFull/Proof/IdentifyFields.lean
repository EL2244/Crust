import Refine.MoulinMajorityFull.Proof.FieldFp
import Refine.MoulinMajorityFull.Proof.FieldFq
import Refine.MoulinMajorityFull.Proof.IdentifySpec
noncomputable section
namespace Refine.MoulinMajorityFull.Plan
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Finset moulin_majority_full

theorem ok_of_iff {f : Result Bool} {p : Prop} (h : f ⦃ r => (r = true ↔ p) ⦄) : f = ok (decide p) := by
  obtain ⟨r, e, hr⟩ := spec_imp_exists h
  rw [e]; congr 1; rw [Bool.eq_iff_iff]; simpa using hr
def Arith.ofLaws {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] (L : Laws I m) (hm : 255 < m) : Arith I (ZMod m) where
  val := L.val
  good := L.good
  inj := L.inj
  zero := L.zero
  one := L.one
  add := L.add
  sub := L.sub
  mul := L.mul
  neg := L.neg
  inv a h _ := L.inv a h
  small x _ _ := L.small x
  eq a b := ok_of_iff (L.eq a b)
  ne a b := by simpa using ok_of_iff (L.ne a b)
  clone := L.clone
  apart a ha b hb e := by
    have := congrArg ZMod.val e
    rwa [ZMod.val_cast_of_lt (lt_of_le_of_lt ha hm), ZMod.val_cast_of_lt (lt_of_le_of_lt hb hm)] at this
def fields : Fields where
  P := Arith.ofLaws fpLaws (by decide)
  Q := Arith.ofLaws fqLaws (by decide)
  valP _ := rfl
  valQ _ := rfl
  goodP _ := Iff.rfl
  goodQ _ := Iff.rfl
end Refine.MoulinMajorityFull.Plan
