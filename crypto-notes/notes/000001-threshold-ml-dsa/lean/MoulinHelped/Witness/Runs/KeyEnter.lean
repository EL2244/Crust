import MoulinHelped.Witness.Runs.Enter
import MoulinHelped.Witness.Runs.LateLock
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles) (t : Task G)

def keyQ (D₀ : Transcript G) (j : Party G) : PostCommit G (Option ReadyBatch) := (fun _ => none) <$> keygenFinish t j (D₀.reply 1).sid 0 0

theorem keyQ_fly (D₀ : Transcript G) (j : Party G) : ∃ f k, keyQ t D₀ j = .send f k ∧ f.echo = ∅ ∧ f.lists = false := ⟨_, _, rfl, rfl, rfl⟩

def keyRun0 (D₀ : Transcript G) (o : OutputShares) (j : Party G) : OnlineRun G := settleRun ⟨j, D₀, (0, o), [], none, none⟩ (keyQ t D₀ j)

theorem enter_key (e : Entry G) (ρ : ℕ) (he : e.transcript.task = .keygen ρ) (hno : e.runNo = 0) (hof : e.keyNo = 0) (s : State G) (wd : MoulinMajority.Vals)
    (hwd : wd ∈ (fixed g drawWideMask).support) :
    ∃ said, (said, { s with runs := s.runs ++ [keyRun0 (.keygen ρ) e.transcript (e.out + Pi.single .wideMask wd) e.party] }) ∈
      (fixed g (State.enter realHooks e s)).support := by
  obtain ⟨f, k, hf, hecho, -⟩ := keyQ_fly (.keygen ρ) e.transcript e.party
  have hq : ((fun _ => none) <$> keygenFinish (.keygen ρ) e.party (e.transcript.reply 1).sid e.runNo e.keyNo : PostCommit G (Option ReadyBatch)) = .send f k := by
    rw [hno, hof]; exact hf
  have hc : ({ s with runs := s.runs ++ [⟨e.party, e.transcript, (e.runNo, e.out + Pi.single .wideMask wd), [], none, none⟩] } : State G).runs[s.runs.length]? =
      some ⟨e.party, e.transcript, (e.runNo, e.out + Pi.single .wideMask wd), [], none, none⟩ := by simp
  refine ⟨.sent (f.body (e.out + Pi.single .wideMask wd)), enter_make g e ρ he s wd hwd _ ?_⟩
  rw [hq, late_fly g _ _ _ hc f k]
  refine (PMF.mem_support_pure_iff _ _).2 ?_
  simp only [Run.send, hecho, notMem_empty, if_false, List.set_append_right _ _ (le_refl _), Nat.sub_self]
  simp [keyRun0, hf, settleRun, hno]
end MoulinHelped.Witness
