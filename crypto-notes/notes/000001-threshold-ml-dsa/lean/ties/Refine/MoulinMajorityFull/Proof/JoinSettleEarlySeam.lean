import Refine.MoulinMajorityFull.Proof.JoinSettleCore
import Refine.MoulinMajorityFull.Proof.JoinSettleEarlyBase
import Refine.MoulinMajorityFull.Proof.StartPass
open Moulin.Proof.Box MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} (X : Tables) (ch : Pick)

abbrev modeV (v : Vals) : Mode G (StateT (State G) Box.X) := mode { realHooks with wideMask := fun _ => pure v } fun _ _ _ => pure 0

def flowOf (en : Entry G) : PostCommit G (Option ReadyBatch) := match en.transcript.task with
  | .keygen _ => (fun _ => none) <$> keygenFinish en.transcript.task en.party (en.transcript.reply 1).sid en.runNo en.keyNo
  | .batch _ key _ => some <$> openMaskedKey en.transcript.task en.party key (en.transcript.reply 4).word en.revealed
  | .reshare _ key ρ => (fun _ => none) <$> resharing en.transcript.task en.party key ρ en.runNo

theorem modeV_first (v : Vals) : ∀ (w : World G) a κ, (modeV v).firstCommit w a κ = pure 0 := fun _ _ _ => rfl

theorem pass_run_eq (v : Vals) (w : World G) (a : PrepRun G) (κ : PrepResult G) (I : SessionId G) (hI : a.transcript.sid = some I)
    (hz : ∀ x ∈ w.committed, x.2 = 0) (s : State G) :
    (World.commit w (modeV v) a κ).run s =
      (let w' := if (w.committed.lookup I).isSome then w else { w with committed := w.committed ++ [(I, 0)] }
       let no := (w'.committed.map (·.1)).idxOf I
       let en : Entry G := ⟨a.party, a.transcript.afterCommit, no, (w'.committed.take no).countP (·.1.1 matches .keygen _), κ.revealed,
         passOut κ a.party a.transcript.task (w'.own a)⟩
       (fun y => ((y.1, w'), y.2)) <$> State.settle realHooks s.runs.length (flowOf en)
         { s with runs := s.runs ++ [⟨en.party, en.transcript, (en.runNo, enterKeep en.transcript.task en.party en.out v ((s.share en.transcript.task en.party).getD 0)),
           [], none, none⟩] }) := by
  rw [pass_eq w (modeV v) a κ I hI (modeV_first v) hz]
  dsimp only
  simp only [StateT.run_map]
  show (fun y => ((y.1, _), y.2)) <$> State.enter _ _ s = _
  rw [enter_eq _ _ s v (fun _ => rfl), settle_wide]
  rfl

theorem runC_pass (v : Vals) (w1 : World G) (a' : PrepRun G) (κ : PrepResult G) (I : SessionId G) (hI : a'.transcript.sid = some I)
    (hz : ∀ x ∈ w1.committed, x.2 = 0) (s : State G) (f : Feed) :
    runC ch (fun (q : Ora) (_ : Unit) (f : Feed) => (X.ora q, (), f))
      ((fun r => (r.1.1, r.1.2, r.2)) <$> (World.commit w1 (modeV v) a' κ).run s) () f =
      (let w' := if (w1.committed.lookup I).isSome then w1 else { w1 with committed := w1.committed ++ [(I, 0)] }
       let no := (w'.committed.map (·.1)).idxOf I
       let en : Entry G := ⟨a'.party, a'.transcript.afterCommit, no, (w'.committed.take no).countP (·.1.1 matches .keygen _), κ.revealed,
         passOut κ a'.party a'.transcript.task (w'.own a')⟩
       let q := Tables.ev X.ora (State.settle realHooks s.runs.length (flowOf en)
         { s with runs := s.runs ++ [⟨en.party, en.transcript, (en.runNo, enterKeep en.transcript.task en.party en.out v
           ((s.share en.transcript.task en.party).getD 0)), [], none, none⟩] })
       ((q.1, w', q.2), (), f)) := by
  rw [pass_run_eq v w1 a' κ I hI hz s]
  dsimp only
  rw [runC_ev ch X.ora (NoDraw.map _ (NoDraw.map _ (settle_noDraw _ _ _)))]
  simp only [ev_map']

theorem coreAt_reply_done (e : ℕ) (r : Broadcast G) (p : Private G) (d : ℕ → Pair) (v : Vals) (z : GameState G) (f : Feed)
    (a : PrepRun G) (κ : PrepResult G) (I : SessionId G) (ha : z.1.runs[e]? = some a) (hs : a.heard r p = some (.inr (.done κ)))
    (hI : (runAfter a r p d).transcript.sid = some I) (hz : ∀ x ∈ z.1.committed, x.2 = 0) :
    coreAt X ch (.reply e r p d v) z f =
      (let a' : PrepRun G := { runAfter a r p d with result := κ }
       let w1 := { z.1 with runs := z.1.runs.set e a' }
       let w' := if (w1.committed.lookup I).isSome then w1 else { w1 with committed := w1.committed ++ [(I, 0)] }
       let no := (w'.committed.map (·.1)).idxOf I
       let en : Entry G := ⟨a'.party, a'.transcript.afterCommit, no, (w'.committed.take no).countP (·.1.1 matches .keygen _), κ.revealed,
         passOut κ a'.party a'.transcript.task (w'.own a')⟩
       let q := Tables.ev X.ora (State.settle realHooks z.2.runs.length (flowOf en)
         { z.2 with runs := z.2.runs ++ [⟨en.party, en.transcript, (en.runNo, enterKeep en.transcript.task en.party en.out v
           ((z.2.share en.transcript.task en.party).getD 0)), [], none, none⟩] })
       (q.1, (w', q.2), f)) := by
  obtain ⟨w, s⟩ := z
  simp only at ha hz
  simp only [coreAt, StepCall.answer, ha, hs, World.settle]
  rw [runC_pass X ch v _ _ κ I ?hI ?hz s f]
  · rfl
  · exact hI
  · exact hz

end Refine.MoulinMajorityFull
