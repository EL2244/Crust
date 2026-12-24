import Refine.MoulinMajorityFull.Proof.FipsEval
import Moulin.Proof.Chain.WitSpec
open Common Shared.Gauss Moulin.Proof
noncomputable section
namespace Refine.MoulinMajorityFull.Steer
open Classical Shared.Games

variable (r : Row) (H : Bytes → Out) (A : Mat) (mu : Bytes) (wt : Digits)
def tildeAt (j : Fin 16) : Bytes := take 48 (H (points r A mu wt j))
def chalAt (j : Fin 16) : Chal := sampleInBall (H (tildeAt r H A mu wt j))
def steerOf : Option Pick :=
  (first (chalAt r H A mu wt)).map fun j => ⟨least r A wt j, tildeAt r H A mu wt j, chalAt r H A mu wt j⟩

theorem ev_steer (X : Tables) : Tables.ev X.ora (pickOffset r MoulinMajority.hash A mu wt) = steerOf r X.H A mu wt := by
  simp only [pickOffset, Fips.ev_bind, Fips.ev_each]
  rfl
theorem of_steerOf {y : Pick} (h : y ∈ steerOf r H A mu wt) :
    ∃ j, y.k = least r A wt j ∧ y.ct = take 48 (H (points r A mu wt j)) ∧ y.c = sampleInBall (H y.ct) := by
  obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨j, rfl, by rw [tildeAt], by rw [chalAt]⟩

theorem first_some {c : Fin 16 → Chal} {j : Fin 16} (h : Moulin.Proof.Filter (c j)) (hb : ∀ i < j, ¬ Moulin.Proof.Filter (c i)) :
    first c = some j := by
  rw [first, List.find?_eq_some_iff_getElem]
  refine ⟨by simpa using h, j, by simp, by simp, fun i hi => ?_⟩
  simpa using hb ⟨i, hi.trans j.isLt⟩ hi
theorem first_none {c : Fin 16 → Chal} (h : ∀ i, ¬ Moulin.Proof.Filter (c i)) : first c = none := by
  rw [first, List.find?_eq_none]; intro i _; simpa using h i

def shiftInt (k : Fin 8192) : Vec 5 ℤ := fun p =>
  if p.val = k.val % 256 then (if k.val % 512 < 256 then 1 else -1) else if p.val = 256 + k.val / 512 then 1 else 0
theorem modq_shiftInt (k : Fin 8192) : modq (shiftInt k) = Chain.shiftOf k := funext fun p => by
  have := k.isLt
  have := p.isLt
  have a : p.divNat.val = p.val / 256 := rfl
  have b : p.modNat.val = p.val % 256 := rfl
  have c : (0 : Fin 5).val = 0 := rfl
  have d : (1 : Fin 5).val = 1 := rfl
  rw [modq, shiftInt, Chain.shiftOf]
  dsimp only
  split_ifs <;> simp only [Fin.ext_iff] at * <;> first | omega | exact Int.cast_one | exact Int.cast_zero | exact Int.cast_negSucc 0
end Refine.MoulinMajorityFull.Steer
