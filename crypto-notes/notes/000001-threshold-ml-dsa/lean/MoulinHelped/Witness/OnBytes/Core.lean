import MoulinHelped.Witness.OnBytes.Low
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.ByteMove.Wit
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped
open Common (Layer Game Nothing)
variable {G : Setup}

theorem core_handler_count (k : Kit G) (m : (Mid G).σ) (lo : (Lows k).σ) :
    handler k .count (m, lo) = .ret (m.2.1.runs.length, m, lo) := rfl
def coreRun (t : Task G) (j : Party G) : PrepRun G := ⟨j, ⟨t, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [], none, none⟩
def coreAdded (w : World G) (t : Task G) (j : Party G) : World G := { w with runs := w.runs ++ [coreRun t j] }
def coreBody (w : World G) (t : Task G) (j : Party G) : Message G :=
  ({} : Outgoing G (PartyState G)).body ({ coreAdded w t j with runs := (coreAdded w t j).runs.set w.runs.length (coreRun t j) }.own (coreRun t j))
def coreSent (w : World G) (t : Task G) (j : Party G) (K : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) : World G :=
  let y := (coreRun t j).send {} (coreBody w t j) K (coreAdded w t j).tags
  { coreAdded w t j with runs := (coreAdded w t j).runs.set w.runs.length y.1, tags := y.2 }

theorem core_answer_start (t : Task G) (j : Party G) (w : World G) (st : State G)
    (K : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) (hK : t.plan.party t j = .send {} K) (ht : t.Ok)
    (hj : j ∈ (t.parties ∪ t.receivers) \ G.corrupt) (hn : w.runs.length < G.maxRuns) (hs : (st.share t j).isSome = true)
    (hc : t.IsLeader j → w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2) :
    (answer Task.plan (mode realHooks fun _ _ _ => pure 0) (.start j t) w).run st =
      pure ((.sent (coreBody w t j), coreSent w t j K), st) := by
  simp only [answer, mode, StateT.run_bind]
  rw [show (StateT.run (fun s => pure ((s.share t j).isSome, s) : StateT (State G) Box.X Bool) st) = pure ((st.share t j).isSome, st)
    from rfl, pure_bind]
  dsimp only
  rw [if_pos ⟨ht, hj, hn, hs, hc⟩, hK]
  rfl
section
variable (t : Task G) (j : Party G) (K : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) (hK : t.plan.party t j = .send {} K)
  (ht : t.Ok) (hj : j ∈ (t.parties ∪ t.receivers) \ G.corrupt)
include hK ht hj

theorem core_bare_start (z : GameState G) (hn : z.1.runs.length < G.maxRuns) (hs : (z.2.share t j).isSome = true)
    (hc : t.IsLeader j → z.1.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2) :
    StepCall.answer (.move (.start j t)) z = .ret (.sent (coreBody z.1 t j), coreSent z.1 t j K, z.2) := by
  show (fun r => (r.1.1, r.1.2, r.2)) <$> (answer Task.plan (mode realHooks fun _ _ _ => pure 0) (.start j t) z.1).run z.2 = _
  rw [core_answer_start t j z.1 z.2 K hK ht hj hn hs hc]
  rfl

theorem core_mid_start (z : GameState G) (hn : z.1.runs.length < G.maxRuns) (hs : (z.2.share t j).isSome = true)
    (hc : t.IsLeader j → z.1.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2) :
    (Mid G).host (.start j t) ((), z) = .ret (.sent (coreBody z.1 t j), (), coreSent z.1 t j K, z.2) := by
  show (fun r : (Response G × Unit) × GameState G => (r.1.1, r.1.2, r.2)) <$>
    Prog.bind (right ((StepCall.answer (.move (.start j t)) z).via fun y => .ask (.inr y) .ret)) _ = _
  rw [core_bare_start t j K hK ht hj z hn hs hc]
  rfl

theorem core_handler_start (k : Kit G) (m : (Mid G).σ) (lo : (Lows k).σ) (hn : m.2.1.runs.length < G.maxRuns)
    (hs : (m.2.2.share t j).isSome = true)
    (hc : t.IsLeader j → m.2.1.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2) :
    handler k (.start j t) (m, lo) = .ret (.sent (coreBody m.2.1 t j), ((), coreSent m.2.1 t j K, m.2.2), lo) := by
  obtain ⟨⟨⟩, z⟩ := m
  show (fun r => (r.1.1, r.1.2, r.2)) <$> Prog.serve ((Lows k).inner (Two Nothing (Mid G).V))
    (right ((Mid G).host (.start j t) ((), z))) lo = _
  rw [core_mid_start t j K hK ht hj z hn hs hc]
  rfl

theorem core_start_point (k : Kit G) (g : Tab k) (m : (Mid G).σ) (lo : (Lows k).σ) (hn : m.2.1.runs.length < G.maxRuns)
    (hs : (m.2.2.share t j).isSome = true)
    (hc : t.IsLeader j → m.2.1.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2) :
    ((.sent (coreBody m.2.1 t j) : Response G), (((), coreSent m.2.1 t j K, m.2.2), lo)) ∈
      (fixed g (raise (handler k (.start j t) (m, lo)))).support := by
  rw [core_handler_start t j K hK ht hj k m lo hn hs hc]
  exact (PMF.mem_support_pure_iff _ _).2 rfl
end

theorem core_member (t : Task G) (j : Party G) : ∃ K, t.plan.party t j = .send {} K := ⟨_, rfl⟩

theorem core_count_point (k : Kit G) (g : Tab k) (m : (Mid G).σ) (lo : (Lows k).σ) :
    (m.2.1.runs.length, (m, lo)) ∈ (fixed g (raise (handler k .count (m, lo)))).support := by
  rw [core_handler_count]
  exact (PMF.mem_support_pure_iff _ _).2 rfl
end MoulinHelped.ByteMove.Wit
