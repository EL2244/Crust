import LowerBounds.CoinStores.Main
import Moulin.Statement.Field

/-! # The game of verdicts at 31 columns of 11 bits, and controls -/

noncomputable section

namespace LowerBounds.CoinStores.Witness

open Finset Moulin
open scoped Classical

/-- Digits of 11 bits differ modulo each number over `2^11`, so the premise of the claims on columns holds there. -/
theorem digits_differ (Q : ℕ) (hQ : 2 ^ 11 ≤ Q) : Function.Injective fun x : Fin (2 ^ 11) => ((x : ℕ) : ZMod Q) :=
  fun x y h => Fin.ext (by
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
    rwa [Nat.mod_eq_of_lt (x.2.trans_le hQ), Nat.mod_eq_of_lt (y.2.trans_le hQ)] at this)

/-- On 31 columns of 11 bits with a stop at the first refusal, the guesser passes on its nine columns with chance
`2^-99`, and no prover does better. -/
theorem stop_real (col : Fin 9 ↪ Fin 31) :
    chance (fun Δ => PassesAtOnce (guesser (2 ^ 11) col) Δ 9 1) = 2 ^ (-99 : ℝ) ∧
    ∀ σ : Prover (Fin 31) (2 ^ 11), chance (fun Δ => PassesInAll σ Δ 9 1) ≤ 2 ^ (-99 : ℝ) := by
  have h := stopClaim (Fin 31) (2 ^ 11) 9 1 (by norm_num) le_rfl
  rw [markFigures.2.1] at h
  exact ⟨by convert h.2.2 (by norm_num) col, fun σ => by convert h.2.1 σ⟩

/-- With no stop the guesser passes on its nine columns whatever the digits are. -/
theorem no_stop_real (col : Fin 9 ↪ Fin 31) (Δ : Fin 31 → Fin (2 ^ 11)) :
    ∃ F, PassesAtOnce (guesser (2 ^ 11) col) Δ 9 F :=
  ⟨_, (atOnce_iff col Δ _).2 (Nat.lt_succ_self _)⟩

/-- A prover that alters nothing never wins. -/
theorem idle_loses {Col : Type} {K d F : ℕ} (hd : 1 ≤ d) (Δ : Col → Fin K) :
    ¬ PassesInAll (fun _ => ⟨∅, fun _ => none⟩) Δ d F := by
  rintro ⟨n, -, h⟩
  have : passed (fun _ => (⟨∅, fun _ => none⟩ : Session Col K)) Δ n = ∅ := by
    clear h
    induction n with
    | zero => rfl
    | succ n ih => simp [passed, ih]
  rw [this, card_empty] at h
  omega

theorem chance_eq {α : Type} [Fintype α] (E : α → Prop) [DecidablePred E] :
    chance E = (univ.filter E).card / Fintype.card α := by
  unfold chance; congr

/-- Control: a verifier that adds up the equations of two columns of one bit. All residues are 0, both values are false
(they are 1), and the tags are 1 and 0. This passes with chance `1/2`, over the bound `1/4`. -/
theorem summed_test :
    let ι (x : Fin 2) : ZMod P := (x : ℕ)
    let r (_ _ : Fin 2) : ZMod P := 0
    let t : Fin 2 → ZMod P := ![1, 0]
    best 2 2 1 < chance fun Δ : Fin 2 → Fin 2 =>
      ∑ c, (ι (Δ c) * 1 - t c) = ∑ c, ∑ x ∈ univ.erase (Δ c), (ι (Δ c) - ι x) * r c x := by
  intro ι r t
  rw [chance_eq, show (univ.filter fun Δ : Fin 2 → Fin 2 =>
    ∑ c, (ι (Δ c) * 1 - t c) = ∑ c, ∑ x ∈ univ.erase (Δ c), (ι (Δ c) - ι x) * r c x).card = 2 from by decide +kernel]
  norm_num [best]

/-- Control: if two digits coincide in the field, a false value agrees at both. -/
theorem equal_digits : Agrees (fun _ : Fin 2 => (1 : ZMod P)) 0 1 1 0 ∧ Agrees (fun _ : Fin 2 => (1 : ZMod P)) 0 1 1 1 := by
  simp [Agrees]

/-- Control: past `F = K` the count is no chance. At `K = 2`, `d = 1` and `F = 3` it is `3/2`. -/
theorem late_stop : 1 < best 2 1 3 := by norm_num [best]

end LowerBounds.CoinStores.Witness

end
