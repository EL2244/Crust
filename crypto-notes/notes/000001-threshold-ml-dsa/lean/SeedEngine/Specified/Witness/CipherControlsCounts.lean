import SeedEngine.Specified.Statement.Cipher
/-! # The price of a cipher by the blocks that are read: controls on the figures and on the counts -/
noncomputable section
namespace SeedEngine.Specified.Witness.Cipher
open Finset Function Classical Common Streaming
open SeedEngine.Setting (Few)

/-! ## Figures -/

set_option exponentiation.threshold 500 in
/-- **Control: each use needs its own length.** With all three streams at the length of the masks the price of a name passes `2⁻⁹³`. -/
theorem needs_own_length : 1 / 2 ^ 93 < namePrice [149000, 149000, 149000] := by
  norm_num [namePrice]

set_option exponentiation.threshold 500 in
/-- **Control: spare blocks must stay out of the count.** Eight spare blocks for each of four strings make a stream 33 times as long, and the price of a name then passes `2⁻⁸⁴`. -/
theorem needs_spares_apart : 1 / 2 ^ 84 < namePrice [33 * 70000, 33 * 149000, 33 * 1000] := by
  norm_num [namePrice]

/-- The claim `Refusals` with `c` in place of 256 and the bound `ρ` on the chance of a refusal. -/
def RefusalsWith (c ρ : ℝ) : Prop := ∀ (ι : Type) [Fintype ι] (M b n : ι → ℕ), (∀ i, M i ≤ 2 ^ b i ∧ 1 - (M i : ℝ) / 2 ^ b i ≤ ρ) →
  (#{x : (i : ι) → Fin (n i) → Fin (2 ^ b i) | 2 * ∑ i, (1 - (M i : ℝ) / 2 ^ b i) + c < ∑ i, (lead (M i) (x i) : ℝ)} : ℝ) ≤
    1 / 2 ^ 400 * Fintype.card ((i : ι) → Fin (n i) → Fin (2 ^ b i))

/-- With its own numbers this is the claim. -/
theorem refusalsWith_iff : RefusalsWith 256 (1 / 64) ↔ Refusals := Iff.rfl

theorem lead_const {M b n : ℕ} {v : Fin (2 ^ b)} (h : M ≤ v.val) : lead M (fun _ : Fin n => v) = n := by
  rw [lead, List.ofFn_const, List.takeWhile_replicate, if_pos (by simpa using h), List.length_replicate]

theorem refusals_fail {c ρ : ℝ} (M b n : ℕ) (v : Fin (2 ^ b)) (h : M ≤ v.val) (hρ : 1 - (M : ℝ) / 2 ^ b ≤ ρ)
    (hc : 2 * (1 - (M : ℝ) / 2 ^ b) + c < n) (few : b * n < 400) : ¬ RefusalsWith c ρ := fun k => by
  have a := k Unit (fun _ => M) (fun _ => b) (fun _ => n) fun _ => ⟨h.trans v.2.le, hρ⟩
  have one : (1 : ℝ) ≤ _ := le_trans (Nat.one_le_cast.2 (card_pos.2 ⟨fun _ _ => v, by simpa [lead_const h] using hc⟩)) a
  simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_unit, Fintype.card_fin, pow_one, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat] at one
  rw [one_div, ← div_eq_inv_mul, one_le_div (by positivity)] at one
  exact absurd (pow_lt_pow_right₀ one_lt_two few) (not_lt.2 one)

/-- **Control: the claim fails with no margin.** One string of six bits is refused with the chance `1/64`. -/
theorem needs_margin : ¬ RefusalsWith 0 (1 / 64) := refusals_fail 63 6 1 ⟨63, by decide⟩ le_rfl (by norm_num) (by norm_num) (by decide)

/-- **Control: refusals must be rare.** At the chance `1/2` all of 300 strings are refused with the chance `2⁻³⁰⁰`. -/
theorem needs_rare_refusals : ¬ RefusalsWith 256 (1 / 2) := refusals_fail 1 1 300 ⟨1, by decide⟩ le_rfl (by norm_num) (by norm_num) (by decide)

/-! ## Counts -/
section Counts
variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} {B : Type} {RB : B → Type}

/-- Parties `i` and `j` start on one input. -/
def bothStart (i j : E.H) (x : E.Name) (priv : E.Priv) : Joint S P B RB Unit :=
  .ask (.inr (.run (.start i x priv))) fun _ => .ask (.inr (.run (.start j x priv))) fun _ => .ret ()

/-- Parties `i` and `j` read one stream of another step under the seed of `U`. -/
def bothRead (i j : E.H) (U : E.Sets) (x : S.Other) : Joint S P B RB Unit :=
  .ask (.inr (.stream i (.inl U) x)) fun _ => .ask (.inr (.stream j (.inl U) x)) fun _ => .ret ()

/-- **Names count once.** Two starts on one input take one name, and the count of `ByUse` is two. -/
theorem names_once (i j : E.H) (x : E.Name) (priv : E.Priv) : let A : Joint S P B RB Unit := bothStart i j x priv
    Few Top.taken 1 A ∅ ∧ ¬ Few Top.taken 0 A ∅ ∧ A.Calls (Top.mark Act.brings) 2 ∧ ¬ A.Calls (Top.mark Act.brings) 1 := by
  refine ⟨fun a b => ?_, fun h => ?_, ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun h => absurd (h.2 none).1 (by decide : ¬ 1 ≤ 0)⟩
  · cases a <;> cases b <;> simp [Few, Top.taken, Setting.Call.taken]
  · have := h (some (Classical.arbitrary _, 0)) none
    simp [Few, Top.taken, Setting.Call.taken] at this

/-- **Labels of other steps count once,** with their own bound. -/
theorem labels_once (i j : E.H) (U : E.Sets) (x : S.Other) (γ : S.Other → ℝ) (h : 0 ≤ γ x) : let A : Joint S P B RB Unit := bothRead i j U x
    Few (Top.under U) 1 A ∅ ∧ Sums (Top.under U) γ (γ x) A ∅ ∧ ¬ Few (Top.under U) 0 A ∅ ∧ Few Top.taken 0 A ∅ ∧
      ¬ A.Calls (Top.mark Act.brings) 1 := by
  refine ⟨fun a b => ?_, fun a b => ?_, fun k => ?_, fun a b => ?_, fun k => absurd (k.2 none).1 (by decide : ¬ 1 ≤ 0)⟩
  · cases a <;> cases b <;> simp [Few, Top.under]
  · cases a <;> cases b <;> simp [Sums, Top.under, h]
  · have := k (some (S.long.out' x).some) none
    simp [Few, Top.under] at this
  · simp [Few, Top.taken]

/-- **The counts of `ByBlocks` can be met:** by two starts on one input with one name, and by two reads of one stream with one label. -/
theorem brings_met (L : Form S P) (N : Probes L.counter) (C : Finset E.Sets) (γ : S.Other → ℝ) (i j : E.H) :
    (∀ x priv, L.Brings (RB := RB) C N γ (bothStart i j x priv) 1 0 0) ∧
    ∀ U x, 0 ≤ γ x → L.Brings (RB := RB) C N γ (bothRead i j U x) 0 1 (γ x) := by
  refine ⟨fun x priv => ⟨(names_once i j x priv).1, fun U _ => ⟨fun a b => ?_, fun a b => ?_⟩, fun _ _ _ => rfl, fun _ => ⟨fun _ _ _ => rfl, fun _ => trivial⟩⟩,
    fun U x h => ⟨(labels_once i j U x γ h).2.2.2.1, fun V _ => ⟨fun a b => ?_, fun a b => ?_⟩, fun _ _ _ => rfl,
      fun _ => ⟨fun _ _ _ => rfl, fun _ => trivial⟩⟩⟩
  · simp [Few, Top.under]
  · simp [Sums, Top.under]
  · by_cases e : U = V <;> cases a <;> cases b <;> simp [Few, Top.under, e]
  · by_cases e : U = V <;> cases a <;> cases b <;> simp [Sums, Top.under, e, h]
end Counts

end SeedEngine.Specified.Witness.Cipher
