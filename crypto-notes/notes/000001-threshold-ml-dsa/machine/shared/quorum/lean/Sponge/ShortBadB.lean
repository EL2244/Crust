import Sponge.ShortBadA
import Sponge.ShortGraphB
import Sponge.Blocks
/-! The potential, and one new value of the oracle on blocks. -/
namespace Threshold.Sponge
open Skel Skel.Dist Skel.Prog Classical
open E2E (Y bytesOf unifT)

attribute [local irreducible] front mid wide inner
abbrev Tab := Table XQ St
/-- What a new value of the oracle may cost. -/
def newCost (N : Nat) : Rat := (N + 2) * (e32 * e32) + 2 * N * e168
theorem bit_nonneg (p : Prop) [Decidable p] : (0 : Rat) ≤ if p then 1 else 0 := by split <;> decide
theorem bit_nonneg' (p : Prop) [Decidable p] : (0 : Rat) ≤ if p then 0 else 1 := by split <;> decide
theorem newCost_nonneg (N : Nat) : 0 ≤ newCost N := by
  have a := Rat.mul_nonneg e32_nonneg e32_nonneg
  have n : (0 : Rat) ≤ N := Rat.natCast_nonneg
  exact Rat.add_nonneg (Rat.mul_nonneg (by grind) a) (Rat.mul_nonneg (by grind) e168_nonneg)
theorem cast_le {a b : Nat} (h : a ≤ b) : (a : Rat) ≤ b := Rat.natCast_le_natCast.2 h
theorem two_cast (N : Nat) : ((2 * N : Nat) : Rat) = 2 * N := Rat.natCast_mul ..
/-- Keys and first 168 bytes differ. -/
structure Apart (τ : Tab) : Prop where
  keys : (τ.map (·.1)).Nodup
  vals : (τ.map (front 168 ·.2)).Nodup
/-- τ' is τ after a query at x with the value v. -/
structure Grown (τ : Tab) (x : XQ) (v : St) (τ' : Tab) : Prop where
  apart : Apart τ'
  has : (x, v) ∈ τ'
  old : ∀ e ∈ τ, e ∈ τ'
  new : ∀ e ∈ τ', e ∈ τ ∨ e.1 = x
theorem look_mem {τ : Tab} {x : XQ} {v : St} (h : look τ x = some v) : (x, v) ∈ τ := by
  induction τ with
  | nil => cases h
  | cons e τ ih =>
    obtain ⟨y, w⟩ := e
    simp only [look] at h
    split at h
    · cases h; rename_i k; rw [k]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)
theorem look_none {τ : Tab} {x : XQ} (h : look τ x = none) : x ∉ τ.map (·.1) := by
  induction τ with
  | nil => exact nofun
  | cons e τ ih =>
    obtain ⟨y, w⟩ := e
    simp only [look] at h
    split at h
    · cases h
    · rename_i k; exact List.not_mem_cons_of_ne_of_not_mem (fun z => k z.symm) (ih h)
theorem num_new {a b w w' t f c e g p k N : Rat} (he : 0 ≤ e) (hw : w' ≤ w + t) (ht : t ≤ (N + 2) * e) (hf : f ≤ 2 * N * g)
    (hc : c = (N + 2) * (e * e) + 2 * N * g) : f + ((a + w') * e + b + (p - (k + 1)) * c) ≤ (a + w) * e + b + (p - k) * c := by
  have h1 := Rat.mul_le_mul_of_nonneg_right hw he
  have h2 := Rat.mul_le_mul_of_nonneg_right ht he
  grind
end Threshold.Sponge
