import Refine.RimeSeeded.Statement.Bound
import Refine.RimeSeeded.Abs
import Refine.Rime.Witness.Stock
/-! # The laws on outside calls, and the premises of the bounds, can be met -/
noncomputable section
namespace Rime.Tie.Seeded.Witness
attribute [local instance] flagsForm
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime
open Common hiding fixed
open Rime.Estimates.Repair.Model (Counts)

/-- The instance X with a test of the length before the check of an ML-KEM key. -/
abbrev strict (X : rime.Ext) : rime.Ext := { X with ext_kem_valid := fun ek => if ek.length = 1568 then X.ext_kem_valid ek else ok false }
theorem strict_lengths (X : rime.Ext) : @Lengths (strict X) := fun _ h => by
  show (if _ then _ else _ : Result Bool) ⦃ _ ⦄
  rw [if_neg h]; exact (spec_ok _).2 rfl
theorem strict_computes {X : rime.Ext} {φ : Fns} {ρ : Row} {κ : Tie.Caps ρ.n} {O : Oracles φ κ} (h : Computes (X := X) φ O) :
    Computes (X := strict X) φ O :=
  @Computes.mk (strict X) _ _ _ _ h.shake256 h.shake128 h.f h.identity h.sign h.verify h.stock h.ek
    (fun ek l => by show (if _ then _ else _ : Result Bool) ⦃ _ ⦄; rw [if_pos l]; exact h.valid ek l) h.enc h.dec
/-- Each choice of functions and streams is computed by some instance of the outside calls. -/
def Met : Prop := ∀ (φ : Fns) {ρ : Row} (κ : Tie.Caps ρ.n) (O : Oracles φ κ), ∃ X : rime.Ext, Computes (X := X) φ O ∧ @Lengths X
theorem met : Met := fun φ _ _ O => ⟨_, strict_computes (Tie.Witness.outside_computes φ O), strict_lengths _⟩
set_option maxRecDepth 20000 in
theorem premises (φ : Fns) {ρ : Estimates.Row} (κ : Tie.Caps ρ.n) (U i) (k : Counts) (h1 : κ.h ∉ κ.C) (h2 : κ.C ⊆ U.1) (h3 : dealer U = some i)
    (h4 : Sound φ) (h5 : k.qRun ≤ κ.qRun ∧ k.qG ≤ κ.qG ∧ 2 * k.qOff + 1 ≤ κ.qOff ∧ k.qC ≤ κ.qC ∧ k.qS ≤ κ.qS) (h6 : κ.qRun ≤ 2 ^ 256) :
    Estimates.Premises (W := world φ κ) U i (wire φ κ) k :=
  have i {n : ℕ} : Function.Injective (B.bytes (n := n)) := fun _ _ => inj_B.1
  ⟨h1, h2, h3, h4, ⟨⟨i (n := 2592), i (n := 1568), i (n := 1568), length_B (n := 2592), length_B (n := 1568)⟩, length_B (n := 1568), rfl⟩, h5, h6⟩
/-- At each row, with T - 1 corrupt parties, 2^64 sessions and 2^64 new devices, the premises on the game hold with the
translated bodies of KMACXOF256 and ML-DSA-87. -/
def Stocked : Prop := ∀ φ : Fns, ∀ ρ ∈ Estimates.rows, ∃ (κ : Tie.Caps ρ.n) (X : Tables φ.stock κ → rime.Ext), ∃ U i k,
  κ.C.card = ρ.t - 1 ∧ k.qS = 2 ^ 64 ∧ k.devices = 2 ^ 64 ∧ (∀ g, Computes (X := keyed (X g)) φ.stock g.oracles ∧ @Lengths (keyed (X g))) ∧
    Estimates.Premises (W := world φ.stock κ) U i (wire φ.stock κ) k ∧ Estimates.Capped (world φ.stock κ) k
theorem stocked (hB : Bodies) : Stocked := fun φ ρ hρ => by
  have : ∀ ρ ∈ Estimates.rows, ρ.t - 1 < ρ.n ∧ ρ.n ≤ 10 := by decide +kernel
  obtain ⟨lt, n⟩ := this ρ hρ
  obtain ⟨C, -, hC⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin ρ.n))) (n := ρ.t - 1) (by simpa using lt.le)
  obtain ⟨h, -, hh⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := C) (t := Finset.univ) (by simpa [hC] using lt)
  let κ : Tie.Caps ρ.n := ⟨C, h, 1, ρ.n, 2 ^ 70, 2 ^ 68, 2 ^ 64⟩
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨h, List.mem_finRange h, decide_eq_true hh⟩ :
    (dealer (G := G φ.stock κ) ⟨C, hC⟩).isSome)
  have at' (O : Oracles (ρ := ρ.toRow) φ.stock κ) : ∃ X, Computes (X := keyed X) φ.stock O ∧ @Lengths (keyed X) := by
    obtain ⟨a, b⟩ := O
    exact ⟨_, (hB _ φ κ ⟨a, b⟩ (strict_computes (Tie.Witness.outside_computes φ ⟨a, b⟩))).1, strict_lengths _⟩
  choose X hX using fun g : Tables φ.stock κ => at' g.oracles
  let k : Counts := ⟨ρ.n, 1, 2 ^ 69 - 1, 2 ^ 68, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64, ρ.n, 2 ^ 64⟩
  have p := premises φ.stock κ ⟨C, hC⟩ i k hh (Finset.Subset.refl _) hi (Tie.Witness.stock_sound φ)
    (show ρ.n ≤ ρ.n ∧ 1 ≤ 1 ∧ 2 * (2 ^ 69 - 1) + 1 ≤ 2 ^ 70 ∧ 2 ^ 68 ≤ 2 ^ 68 ∧ 2 ^ 64 ≤ 2 ^ 64 by omega) (show ρ.n ≤ 2 ^ 256 by omega)
  have c : Estimates.Capped (world φ.stock κ) k := by constructor <;> simp [κ, k] <;> omega
  exact ⟨κ, X, _, i, k, hC, rfl, rfl, hX, p, c⟩
end Rime.Tie.Seeded.Witness
