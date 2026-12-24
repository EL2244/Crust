import Shared.Games.Base.Mean
import MoulinHelped.Witness.HelpersOnBytes.Spec
import MoulinHelped.Witness.PackedOnBytes.Spec
noncomputable section
namespace MoulinHelped.Fast.Witb
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.ByteMove.Wit MoulinHelped.ByteMove.PkWit MoulinHelped.Fast.RealW
open Common (Layer Game Nothing)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {k : Kit G}

theorem deposit : RealW.Deposit := by
  intro G l S key K b e hk hK h0 hs hj
  obtain ⟨K, k, w, T⟩ := K
  simp only at hk hK
  subst hk
  have hold : l.party ∈ l.task.partyList := by rw [e, Task.partyList, Task.parties, Finset.mem_sort]; exact hj
  refine ⟨fun c => ?_, fun h19 => ?_⟩
  · suffices h : closes l ↔ l.n = 19 by
      rw [show decide (l.n ≠ 19) = !closes l by rw [decide_not, Bool.not_inj_iff]; exact (Bool.eq_iff_iff.2 (h.trans decide_eq_true_iff.symm)).symm]; rfl
    rw [closes, Link.fields, if_pos h0, hs]
    simp only [Bool.false_eq_true, if_false]
    rw [e] at hold ⊢
    generalize l.n = n
    rcases lt_or_ge n 20 with lt | ge
    · interval_cases n <;> simp [Task.rounds, checkRounds, Task.receivers, Task.attempts, hK, hold, h0]
    · rw [List.getD_eq_default _ _ (by simpa [Task.rounds, checkRounds] using ge)]
      simp; omega
  · have hf : l.fields = [.sum (l.task.partyList.filter (· ∉ l.task.signers)) [(false, 512 + 2788 * K), (true, (8 + 8 * #l.task.signers) * K)]] := by
      rw [Link.fields, if_pos h0, h19, e]
      simp [Task.rounds, checkRounds]
    have hdf : depositForm l.task = [(false, 512 + 2788 * K), (true, (8 + 8 * #l.task.signers) * K)] := by
      rw [depositForm, e]; rfl
    have hent : ∀ (by' : List (Party G)) (f : Form), l.entry b (Field.sum by' f) = pure (pack f b.sum) := by
      intro by' f
      simp [Link.entry, e, Task.receivers]
    unfold Link.message
    rw [hf, hdf]
    by_cases hkp : l.party ∈ l.task.signers
    · simp [hkp, Field.senders]
    · have hsel : ([Field.sum (l.task.partyList.filter (· ∉ l.task.signers)) [(false, 512 + 2788 * K), (true, (8 + 8 * #l.task.signers) * K)]] : List (Field G)).filter
          (fun f => decide (l.party ∈ f.senders l.task)) = [Field.sum (l.task.partyList.filter (· ∉ l.task.signers)) [(false, 512 + 2788 * K), (true, (8 + 8 * #l.task.signers) * K)]] := by
        simp [Field.senders, List.mem_filter, hold, hkp]
      rw [hsel]
      simp only [if_neg hkp, List.mapM_cons, List.mapM_nil, hent, pure_bind, map_pure, List.flatten_cons, List.flatten_nil, List.append_nil]
end MoulinHelped.Fast.Witb
