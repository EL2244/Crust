import Quantum.Proof.BaseServe
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import MoulinHelped.Witness.Runs.LateLock
import MoulinHelped.Witness.Runs.PassRound
open MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles)

def handKeep (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) (e : Entry G) (s : State G) : OutputShares :=
  fun x => match x, decide (e.party ∈ S) with
    | .key, true => (s.share (.reshare S key ρ) e.party).getD 0 | .pad, true => cut (5912, 2608) (e.out .pad - e.out .part)
    | .keyMask, false => cut (5912, 2608) (e.out .keyMask) | .tagTest, false => skip (5912, 2608) (e.out .keyMask) | .pad, false => e.out .pad
    | _, _ => 0
def handQ (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) (j : Party G) (no : ℕ) : PostCommit G (Option ReadyBatch) :=
  (fun _ => none) <$> resharing (.reshare S key ρ) j key ρ no

theorem handQ_fly (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) (j : Party G) (no : ℕ) :
    ∃ f k, handQ S key ρ j no = .send f k ∧ f.echo = ∅ := ⟨_, _, rfl, rfl⟩

theorem enter_hand (e : Entry G) (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) (he : e.transcript.task = .reshare S key ρ) (s : State G) :
    ∃ said, (said, { s with runs := s.runs ++ [settleRun ⟨e.party, e.transcript, (e.runNo, handKeep S key ρ e s), [], none, none⟩
      (handQ S key ρ e.party e.runNo)] }) ∈ (fixed g (State.enter realHooks e s)).support := by
  obtain ⟨f, k, hf, hecho⟩ := handQ_fly S key ρ e.party e.runNo
  refine ⟨.sent (f.body (handKeep S key ρ e s)), ?_⟩
  obtain ⟨seat, ⟨t, past⟩, no, of, told, out⟩ := e
  simp only at he; subst he
  simp only [State.enter, pure_bind]
  have hq : ((fun _ => none) <$> resharing (Task.reshare S key ρ : Task G) seat key ρ no : PostCommit G (Option ReadyBatch)) = .send f k := hf
  rw [hq, late_fly g _ _ ⟨seat, ⟨Task.reshare S key ρ, past⟩, (no, handKeep S key ρ ⟨seat, ⟨Task.reshare S key ρ, past⟩, no, of, told, out⟩ s),
    [], none, none⟩ (by simp; rfl) f k]
  refine (PMF.mem_support_pure_iff _ _).2 ?_
  simp only [Run.send, hecho, notMem_empty, if_false, List.set_append_right _ _ (le_refl _), Nat.sub_self]
  simp [hf, settleRun]

theorem share_recs {s s' : State G} (h : s.stored = s'.stored) (t : Task G) (j : Party G) : s.share t j = s'.share t j := by
  cases t <;> simp [State.share, h]

theorem handKeep_recs (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) (e : Entry G) {s s' : State G} (h : s.stored = s'.stored) :
    handKeep S key ρ e s = handKeep S key ρ e s' := by
  unfold handKeep; rw [share_recs h]

variable (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G) (Sh : Finset (Party G)) (key : KeyInfo) (ρ : ℕ)

def handRun0 (P : List (SessionId G × (Party G → OutputShares))) (n : ℕ) (κ : Party G → PrepResult G) (s₀ : State G) (j : Party G) : OnlineRun G :=
  settleRun ⟨j, D (.reshare Sh key ρ) T δ r (n + 1), ((entryAt (.reshare Sh key ρ) T δ r P n j (κ j)).runNo,
    handKeep Sh key ρ (entryAt (.reshare Sh key ρ) T δ r P n j (κ j)) s₀), [], none, none⟩
    (handQ Sh key ρ j (entryAt (.reshare Sh key ρ) T δ r P n j (κ j)).runNo)

theorem enters_hand (P : List (SessionId G × (Party G → OutputShares))) (n : ℕ) (κ : Party G → PrepResult G) (s₀ : State G) :
    ∀ (l : List (Party G)) (s : State G), s.stored = s₀.stored →
    Enters g (.reshare Sh key ρ) T δ r P n κ l s { s with runs := s.runs ++ l.map (handRun0 T δ r Sh key ρ P n κ s₀) }
  | [], s, _ => by simp [Enters]
  | j :: l, s, h => by
    have he : (entryAt (.reshare Sh key ρ) T δ r P n j (κ j)).transcript.task = .reshare Sh key ρ := rfl
    obtain ⟨said, hy⟩ := enter_hand g (entryAt (.reshare Sh key ρ) T δ r P n j (κ j)) Sh key ρ he s
    refine ⟨_, hy, ?_⟩
    have := enters_hand P n κ s₀ l { s with runs := s.runs ++ [settleRun ⟨(entryAt (.reshare Sh key ρ) T δ r P n j (κ j)).party,
      (entryAt (.reshare Sh key ρ) T δ r P n j (κ j)).transcript, ((entryAt (.reshare Sh key ρ) T δ r P n j (κ j)).runNo,
      handKeep Sh key ρ (entryAt (.reshare Sh key ρ) T δ r P n j (κ j)) s), [], none, none⟩
      (handQ Sh key ρ (entryAt (.reshare Sh key ρ) T δ r P n j (κ j)).party (entryAt (.reshare Sh key ρ) T δ r P n j (κ j)).runNo)] } h
    rw [handKeep_recs Sh key ρ _ h] at this ⊢
    have hA : ∀ m, (D (.reshare Sh key ρ) T δ r m).afterCommit = D (.reshare Sh key ρ) T δ r m := fun m => Transcript.after_plain rfl
    simpa [handRun0, entryAt, hA] using this
end MoulinHelped.Witness
