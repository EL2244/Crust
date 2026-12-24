import MoulinTables.Witness.Rows
import MoulinTables.Proof.Honest.May
import MoulinTables.Proof.Coin.Tail
import MoulinTables.Proof.Known
import MoulinTables.Proof.Verdict

/-! # Both rows sign, on a first list and on reclaimed items -/
noncomputable section
namespace MoulinTables.Witness
open Common Common.KeyOnly Finset Classical

/-- **Both rows sign.** For each corrupt set inside a set of at most `f` holders, each two signer sets, matrix, pair of messages and position before the last,
some key that passes its test, some points and a constant hash let an end of the run meet all tests on both lists. The proof takes a short key and true points. -/
theorem rows_sign : ∀ p ∈ [large, small], ∀ (C C' S S' : Finset p.Party) (k r i : ℕ) (A : Rho × Mat) (msg msg' : Bytes), C ⊆ C' → #C' ≤ p.f →
    #S = p.T → #S' = p.T → i + 1 < k → k ≤ 16 → 11 ≤ r → ∃ (v : Choices p) (s : Pair) (o : Out), v.stock = k ∧ v.digits = r ∧ v.signers = S ∧
      v.signers' = S' ∧ Runs C k v (A, s) ∧ ∃ e ∈ (honestRun C C' k v (fun _ => o) (A, s) msg msg').support,
        ∃ x ∈ e.1.1.first, ∃ x' ∈ e.1.1.second, x.position = i ∧
          Met (fun _ => o) (A, s) e.2 (v.first A.2 e.1.1.sums msg) (digitError r p.T₂) e.1.1.sums x ∧
          Met (fun _ => o) (A, s) e.2 (v.second A.2 e.1.1.sums x msg') (digitError r p.T₂) e.1.1.sums x' := by
  intro p hp C C' S S' k r i A msg msg' hC hf hS hS' hi hk hr
  obtain ⟨rank, hT, -, met⟩ := runs_met p hp
  obtain ⟨v, s, o, rfl, rfl, a, b, runs, s1, s2, -, adm, -⟩ := met C C' S S' k r A hC hf hS hS' (by omega) hk
  exact ⟨v, s, o, rfl, rfl, a, b, runs, maySign (verdict coinTail knownErrors) knownErrors shifts p C C' _ v _ _ msg msg' i runs rank hr hT s1.le s2.le
    (fun _ _ => adm) hi⟩

end MoulinTables.Witness
