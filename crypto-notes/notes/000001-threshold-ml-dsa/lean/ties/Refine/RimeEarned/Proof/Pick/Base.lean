import Refine.RimeEarned.Proof.Tri
import Refine.RimeEarned.Proof.Accept
import Refine.RimeEarned.Proof.Bits
import Refine.RimeEarned.Proof.Math.Pick
/-! # Readings for the pick -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
namespace Choice
open Basics ControlFlow Picks
instance : Inhabited pick.Width := ⟨⟨default, default⟩⟩
instance : Inhabited pick.Candidate := ⟨⟨default, default, default, default⟩⟩
/-- The words hold the centred places X. -/
def IsCentred (ρ : Row) (v : List I32) (X : ℕ → ℤ) : Prop := v.length = ρ.nP ∧ ∀ p < ρ.nP, (v[p]!).val = X p ∧ |X p| ≤ 261888
/-- The array holds the sixteen places N, which differ. -/
def IsNear (ρ : Row) (v : Array Usize 16#usize) (N : List ℕ) : Prop :=
  (∀ i < 16, (v.val[i]!).val = N[i]! ∧ N[i]! < ρ.nP) ∧ N.length = 16 ∧ N.Nodup
/-- The bytes hold the values W mod 16. -/
def IsHigh (ρ : Row) (v : List U8) (W : ℕ → ℤ) : Prop := v.length = ρ.nP ∧ ∀ p < ρ.nP, ((v[p]!).val : ℤ) = W p % 16
theorem get_concat {T : Type} [Inhabited T] (l : List T) (j : ℕ) (z : T) : (l ++ [z])[j]! = if j = l.length then z else l[j]! := by
  split
  · subst j; simp
  · by_cases c : j < l.length
    · simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left c]
    · simp only [List.getElem!_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
theorem q_val : mldsa.ring.Q.val = 8380417 := by simp [mldsa.ring.Q]
theorem near_val : pick.NEAR.val = 16 := by unfold pick.NEAR; rfl
theorem places_scored {u I} (hρ : ρ.Sizes) (hu : IsPlaces ρ u I) : I.Nodup ∧ ∀ p ∈ I, 256 ≤ p ∧ p < ρ.nP := by
  have := hρ.nP
  refine ⟨hu.2.2.2.1.imp ne_of_lt, fun p hp => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  obtain ⟨-, -, h5, e⟩ := hu.entry hρ (i := i) (hu.2.2.1 ▸ hi)
  have : (u.at.val[i]!).val < 2 ^ 8 := (u.at.val[i]!).hBounds
  rw [getElem!_pos I i hi] at e
  generalize i / ρ.m = k at *
  omega
/-- The test of bit a of n. -/
theorem bit_spec (n : U16) (a : Usize) (ha : a.val < 16) :
    (n >>> a : Result U16) ⦃ i => (i &&& 1#u16 = 1#u16) ↔ n.val.testBit a.val ⦄ := by
  step as ⟨i, hi⟩
  have e : (i &&& 1#u16).val = i.val % 2 ^ 1 := Scalar.and_low (by simp)
  rw [UScalar.eq_equiv, e, hi, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  simp
theorem nats_are {ty} {n} {l : List (UScalar ty)} {f} (h : NatsAre n l f) : l.length = n ∧ ∀ j < n, (l[j]!).val = f j := by
  unfold NatsAre nats at h
  have hl : l.length = n := by simpa using congrArg List.length h
  refine ⟨hl, fun j hj => ?_⟩
  have := congrArg (·[j]?) h
  simpa [List.getElem?_eq_getElem (hl ▸ hj : j < l.length), List.getElem?_range hj, getElem!_pos l j (hl ▸ hj)] using this
end Choice
end Refine.RimeEarned
