import MoulinTables.Proof.Honest.Rate
import MoulinTables.Witness.Rows
import MoulinTables.Witness.Shares

/-! # The rate at two rows of proofs/frazil.md -/
noncomputable section
namespace MoulinTables.Witness
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (bits)

theorem rows_priced {r : ℕ} (hr : 11 ≤ r) : large.Priced r ∧ small.Priced r := by
  have d (T : ℕ) (h : T ≤ 17) : digitError r T ≤ 36000 := by
    have : q * T / 2 ^ (r + 1) ≤ q * 17 / 2 ^ 12 :=
      (Nat.div_le_div_left (Nat.pow_le_pow_right two_pos (by omega : 12 ≤ r + 1)) (by positivity)).trans (Nat.div_le_div_right (Nat.mul_le_mul_left _ h))
    have e : q * 17 / 2 ^ 12 = 34782 := by decide
    rw [digitError]; omega
  have s1 : 0 ≤ Row.three.smooth₁ := by unfold Row.smooth₁; positivity
  have s2 : 0 ≤ Row.three.smooth₂ := by unfold Row.smooth₂; positivity
  refine ⟨⟨?_, ?_, d _ le_rfl⟩, ?_, ?_, d 3 (by norm_num)⟩ <;> simp only [large, small, row] <;> rw [Real.sq_sqrt (by positivity)] <;>
    norm_num [Row.smooth₁, Row.smooth₂, Row.step₁, Row.step₂, Row.k₁, Row.k₂, Row.n, q]
theorem shares_ge : 0.66 ≤ keyShare ∧ 0.135 ≤ challengeShare := by
  refine ⟨(ENNReal.ofReal_le_iff_le_toReal (mean_ind Stock.key KeyTest ▸ mean_ind_ne_top _ _)).1 keysPass,
    (ENNReal.ofReal_le_iff_le_toReal (mean_ind ballLaw Admitted ▸ mean_ind_ne_top _ _)).1 (challengesPass.trans ?_)⟩
  rw [← mean_ind, ← mean_ind, ballLaw, mean_map']
  exact mean_ind_mono _ fun _ _ h => h.2
/-- **The rate on both rows.** For each corrupt set, each two signer sets and 11 or more digits, with some choices whose points are a true sharing,
one attempt passes the verdict and Verify, but for the count of hints, with a chance of at least 0.047. The proof meets the premises of the rate, which the claim does not restate. -/
theorem rate_rows : ∀ p ∈ [large, small], ∀ (C C' S S' : Finset p.Party) (r : ℕ), C ⊆ C' → #C' ≤ p.f → #S = p.T → #S' = p.T → 11 ≤ r →
    ∃ v : Choices p, v.signers = S ∧ v.signers' = S' ∧ v.digits = r ∧ (∃ h₁ h₂, ∀ a, v.points a = shared h₁ h₂ C' 0 0 a) ∧
      ∀ msg msg', 0.047 ≤ Pr (passes C C' 1 v msg msg') := by
  intro p hp C C' S S' r hC hf hS hS' hr
  obtain ⟨v, s, -, k, d, a, b, runs, -, -, -, -, h₁, h₂, pts⟩ := (runs_met p hp).2.2.2 C C' S S' 1 r 0 hC hf hS hS' le_rfl (by norm_num)
  refine ⟨v, a, b, d, ⟨h₁, h₂, pts⟩, fun msg msg' => le_trans ?_ (rate p C C' 1 v msg msg' (fun key test => ?_) k ?_ ?_)⟩
  · have e := Honest.bits_nat 20
    have := mul_le_mul shares_ge.1 shares_ge.2 (by norm_num) (by linarith [shares_ge.1])
    push_cast at e
    rw [e, mul_assoc]; norm_num at this ⊢; linarith
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, -⟩ := runs
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, test⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    exacts [d ▸ (rows_priced hr).1, d ▸ (rows_priced hr).2]
  · obtain ⟨-, u, -, b1, b2⟩ := true_sharing h₁ h₂ C' 0 0 0 runs.1 hC hf
    rw [pts]
    exact ⟨fun j hj => u j (hC hj), b1, b2, rfl, rfl⟩

end MoulinTables.Witness
