import Refine.Frazil.Proof.Joined.Depth.Defs
import Refine.Frazil.Proof.Tables.Laws
import Refine.Frazil.Statement.Profile
/-! # The tables of the digits of the coin give no empty form -/
namespace Refine.Frazil.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil frazil.tables.data Refine.Frazil.Tables
open Refine.Frazil.Tables.Proof
open frazil.tables (Table)

/-- The functions that give the w binary digits. -/
abbrev digitsOf (w : ℕ) : List (ℕ → Bool) := (List.range w).map fun i x => x < 2 ^ w ∧ x.testBit i
def LivelyAt (T : ℕ × List (U64 × U8)) (w : ℕ) : Prop :=
  (∃ b < T.1, ∃ a < 2 ^ w, coeff (fun j => (T.2[j]!).1.val.testBit b) a = true) ∧
  ∀ i < w, ∃ a < 2 ^ w, coeff (fun j => decide (j < 2 ^ w ∧ j.testBit i) ^^ decide ((T.2[j]!).2.val < 2 ^ w ∧ (T.2[j]!).2.val.testBit i)) a = true
instance (T w) : Decidable (LivelyAt T w) := by unfold LivelyAt; infer_instance
theorem lively_of {T : Table} {w : ℕ} (h : LivelyAt (read T) w) : Lively T w (digitsOf w) :=
  ⟨h.1, fun φ hφ => by obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hφ; exact h.2 i (List.mem_range.1 hi)⟩
theorem all_lively {l : List Table} {v : List (ℕ × List (U64 × U8))} {ws : List ℕ} (e : l.map read = v) (h : ∀ x ∈ v.zip ws, LivelyAt x.1 x.2) :
    ∀ x ∈ l.zip ws, Lively x.1 x.2 (digitsOf x.2) := fun x hx => lively_of (h (read x.1, x.2) (by
  rw [← e, List.zip_map_left]; exact List.mem_map.2 ⟨x, hx, rfl⟩))
theorem digits_lively (row : profile.Row) : tables.constants row ⦃ k =>
    ∀ x ∈ k.digits.val.zip ((model row).digits.map (·.1)), Lively x.1 x.2 (digitsOf x.2) ⦄ := by
  cases row
  · exact spec_mono three_spec fun _ h => all_lively h.2.2.1 (by decide +kernel)
  · exact spec_mono two_spec fun _ h => all_lively h.2.2.1 (by decide +kernel)
  · exact spec_mono small_spec fun _ h => all_lively h.2.2.1 (by decide +kernel)
theorem lively {p : profile.Profile} {k} (hk : tables.constants p.row = ok k) :
    ∀ x ∈ k.digits.val.zip ((rowOf p).digits.map (·.1)), Lively x.1 x.2 (digitsOf x.2) := by
  have h := digits_lively p.row
  rw [hk] at h
  have e : rowOf p = model p.row := by unfold rowOf model; cases p.row <;> rfl
  rw [e]; simpa using h

end Refine.Frazil.Joined
