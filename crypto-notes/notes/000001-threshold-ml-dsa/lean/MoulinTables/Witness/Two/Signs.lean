import MoulinTables.Witness.Two.Rows
import MoulinTables.Witness.Rate
import MoulinTables.Proof.Two.Honest.May
import MoulinTables.Proof.Two.Honest.Pass
import MoulinTables.Proof.Two.Honest.Rate
import MoulinTables.Proof.Two.Verdict
import MoulinTables.Proof.Two.Errors

/-! # Both rows in two rounds sign, on a first list and on reclaimed attempts, and the rate there -/
noncomputable section
namespace MoulinTables.Two.Witness
open Common Common.KeyOnly Finset Classical
open MoulinCores (bits)

/-- **Both rows sign.** For each corrupt set inside a set of at most `f` holders, each two signer sets, matrix, pair of messages and position before the last,
some key that passes its test, some points and a constant hash let an end of the run meet all tests on both lists. The proof takes a short key and true points. -/
theorem rows_sign : ∀ p ∈ [large, middle], ∀ (C C' S S' : Finset p.Party) (k r i : ℕ) (A : Rho × Mat) (msg msg' : Bytes), C ⊆ C' → #C' ≤ p.f →
    #S = p.T → #S' = p.T → i + 1 < k → k ≤ 16 → 11 ≤ r → ∃ (v : Choices p) (s : Pair) (o : Out), v.stock = k ∧ v.digits = r ∧ v.signers = S ∧
      v.signers' = S' ∧ Runs C k v (A, s) ∧ ∃ e ∈ (honestRun C C' k v (fun _ => o) (A, s) msg msg').support,
        ∃ x ∈ e.1.1.first, ∃ x' ∈ e.1.1.second, x.position = i ∧
          Met (fun _ => o) (A, s) e.2 (v.from A.2 e.1.1.sums v.signers msg 0 0) (digitError r p.T₂) e.1.1.sums x ∧
          Met (fun _ => o) (A, s) e.2 (v.from A.2 e.1.1.sums v.signers' msg' 1 (i + 1)) (digitError r p.T₂) e.1.1.sums x' := by
  intro p hp C C' S S' k r i A msg msg' hC hf hS hS' hi hk hr
  obtain ⟨rank, hT, -, met⟩ := runs_met p hp
  obtain ⟨v, s, o, rfl, rfl, a, b, runs, s1, s2, -, adm, -⟩ := met C C' S S' k r A hC hf hS hS' (by omega) hk
  exact ⟨v, s, o, rfl, rfl, a, b, runs, maySign (verdict coinTail) knownErrors shifts p C C' _ v _ _ msg msg' i runs rank hr hT s1.le s2.le
    (fun _ _ => adm) hi⟩

theorem rows_priced {r : ℕ} (hr : 11 ≤ r) : large.Priced r ∧ middle.Priced r := by
  have d (T : ℕ) (h : T ≤ 17) : digitError r T ≤ 36000 := by
    have : q * T / 2 ^ (r + 1) ≤ q * 17 / 2 ^ 12 :=
      (Nat.div_le_div_left (Nat.pow_le_pow_right two_pos (by omega : 12 ≤ r + 1)) (by positivity)).trans (Nat.div_le_div_right (Nat.mul_le_mul_left _ h))
    have e : q * 17 / 2 ^ 12 = 34782 := by decide
    rw [digitError]; omega
  have s1 (x : Row) : 0 ≤ x.smooth₁ := by unfold Row.smooth₁; cases x <;> positivity
  have s2 (x : Row) : 0 ≤ x.smooth₂ := by unfold Row.smooth₂; cases x <;> positivity
  have := s1 .two; have := s2 .two; have := s1 .twoSmall; have := s2 .twoSmall
  refine ⟨⟨?_, ?_, d _ le_rfl⟩, ?_, ?_, d 7 (by norm_num)⟩ <;> simp only [large, middle, row] <;> rw [Real.sq_sqrt (by positivity)] <;>
    norm_num [Row.smooth₁, Row.smooth₂, Row.step₁, Row.step₂, Row.k₁, Row.k₂, Row.n, Row.v₁, Row.v₂, q]
/-- **The rate on both rows.** For each corrupt set, each two signer sets and 11 or more digits, with some choices whose points are a true sharing,
one attempt passes the verdict and Verify, but for the count of hints, with a chance of at least 0.027. The proof meets the premises of the rate, which the claim does not restate. -/
theorem rate_rows : ∀ p ∈ [large, middle], ∀ (C C' S S' : Finset p.Party) (r : ℕ), C ⊆ C' → #C' ≤ p.f → #S = p.T → #S' = p.T → 11 ≤ r →
    ∃ v : Choices p, v.signers = S ∧ v.signers' = S' ∧ v.digits = r ∧ (∃ h₁ h₂, ∀ a, v.points a = shared h₁ h₂ C' 0 0 a) ∧
      ∀ msg msg', 0.027 ≤ Pr (passes C C' 1 v msg msg') := by
  intro p hp C C' S S' r hC hf hS hS' hr
  obtain ⟨v, s, -, k, d, a, b, runs, -, -, -, -, h₁, h₂, pts⟩ := (runs_met p hp).2.2.2 C C' S S' 1 r 0 hC hf hS hS' le_rfl (by norm_num)
  refine ⟨v, a, b, d, ⟨h₁, h₂, pts⟩, fun msg msg' => ?_⟩
  obtain ⟨lo, h⟩ := rate_of (passRate (verdict coinTail) knownErrors shifts tableBounds) p C C' 1 v msg msg' (fun key test => by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, -⟩ := runs
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, test⟩) k (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      exacts [d ▸ (rows_priced hr).1, d ▸ (rows_priced hr).2]) (by
      obtain ⟨-, u, -, b1, b2⟩ := true_sharing h₁ h₂ C' 0 0 0 runs.1 hC hf
      rw [pts]
      exact ⟨fun j hj => u j (hC hj), b1, b2, rfl, rfl⟩)
  refine le_trans ?_ h
  obtain ⟨x, y⟩ := MoulinTables.Witness.shares_ge
  have e := MoulinTables.Honest.bits_nat 20
  have := mul_le_mul (mul_le_mul lo x (by norm_num) (by linarith)) y (by norm_num) (mul_nonneg (by linarith) (by linarith))
  push_cast at e
  rw [e]; norm_num at this ⊢; linarith

end MoulinTables.Two.Witness
