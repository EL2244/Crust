import MoulinHelped.Witness.Controls.RunFitGame
open MoulinMajority
noncomputable section
namespace MoulinHelped.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem takes_eq (T : Table G3) (t : Task G3) (j : Party G3) : (μS.fixT 0 T).takes t j = pure true := rfl

def fresh (j : Party G3) : PrepRun G3 := ⟨j, ⟨t3, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [], none, none⟩

theorem start_eq (T : Table G3) (j : Party G3) (w : World G3) (hc : t3.Ok ∧ j ∈ (t3.parties ∪ t3.receivers) \ G3.corrupt ∧
    w.runs.length < G3.maxRuns ∧
    (t3.IsLeader j → w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t3.cap.1) < t3.cap.2))
    {s : Outgoing G3 (PartyState G3)} {k : Broadcast G3 → (Party G3 → Vals) → PreCommit G3 (PrepResult G3)} (hsk : walkFlows T 0 j = .send s k) :
    hS T (.start j t3) ((w, false) : World G3 × (U3 G3).σ) =
      PMF.pure (.sent (s.body ({ w with runs := w.runs ++ [fresh j] }.own (fresh j))),
        World.flown { w with runs := w.runs ++ [fresh j] } w.runs.length (fresh j) s k, false) := by
  simp only [hS, stepC, answerC, takes_eq, pure_bind]
  rw [if_pos ⟨hc.1, hc.2.1, hc.2.2.1, trivial, hc.2.2.2⟩]
  rw [show noFit (ρ0 t3) t3 j = walkFlows T 0 j from rfl, hsk, settle_fly]
  exact PMF.pure_map _ _

theorem echo_zero (T : Table G3) (j : Party G3) {s : Outgoing G3 (PartyState G3)} {k : Broadcast G3 → (Party G3 → Vals) → PreCommit G3 (PrepResult G3)}
    (hsk : walkFlows T 0 j = .send s k) : s.echo = ∅ := by
  simp only [walkFlows, noFit, memberC, exchange, bind, PartySteps.bind] at hsk
  cases hsk; rfl

theorem own_fresh (T : Table G3) (w : World G3) (j : Party G3) : w.own (fresh j) = ownAt T 0 j := by
  simp only [World.own, fresh, Transcript.sid, List.getLast?_nil, Option.map_none, Option.bind_none, Option.getD_none,
    ownAt, if_true]
  congr 1
def s0f (T : Table G3) (j : Party G3) : Outgoing G3 (PartyState G3) := (flows_zero T j).choose
def k0f (T : Table G3) (j : Party G3) : Broadcast G3 → (Party G3 → Vals) → PreCommit G3 (PrepResult G3) :=
  (flows_zero T j).choose_spec.choose
theorem hsk0 (T : Table G3) (j : Party G3) : walkFlows T 0 j = .send (s0f T j) (k0f T j) :=
  (flows_zero T j).choose_spec.choose_spec
def upd (T : Table G3) (j : Party G3) : PrepRun G3 :=
  { fresh j with wait := some (k0f T j), log := [(s0f T j, (s0f T j).body (ownAt T 0 j))] }

theorem flown_eq (T : Table G3) (j : Party G3) (w : World G3) :
    World.flown { w with runs := w.runs ++ [fresh j] } w.runs.length (fresh j) (s0f T j) (k0f T j) =
      { w with runs := w.runs ++ [upd T j] } := by
  have he : (s0f T j).echo = ∅ := echo_zero T j (hsk0 T j)
  simp only [World.flown, he, Finset.notMem_empty, if_false, upd, fresh]
  congr 1
  rw [List.set_append_right _ _ (le_refl _), Nat.sub_self]
  rfl

theorem start_step (T : Table G3) (j : Party G3) (w : World G3) (hl : w.runs.length < 4) :
    hS T (.start j t3) ((w, false) : World G3 × (U3 G3).σ) =
      PMF.pure (.sent (bodies T 0 j), { w with runs := w.runs ++ [upd T j] }, false) := by
  have hc : t3.Ok ∧ j ∈ (t3.parties ∪ t3.receivers) \ G3.corrupt ∧ w.runs.length < G3.maxRuns ∧
      (t3.IsLeader j → w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t3.cap.1) < t3.cap.2) :=
    ⟨t3_ok, Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ (by rw [show t3.parties = G3.members 0 from rfl, G3_on_zero]; exact mem_univ _),
      Finset.notMem_empty _⟩, hl, fun _ => lt_of_le_of_lt (List.countP_le_length) hl⟩
  rw [start_eq T j w hc (hsk0 T j), flown_eq, own_fresh T]
  show PMF.pure (Response.sent ((s0f T j).body (ownAt T 0 j)), _) = PMF.pure (Response.sent (sentBody (walkFlows T 0 j) (ownAt T 0 j)), _)
  rw [hsk0 T j]; rfl
def w4 (T : Table G3) : World G3 := ⟨[upd T s0, upd T s1, upd T s2, upd T s3], [], [], []⟩

theorem w4_runs (T : Table G3) (j : Party G3) : (w4 T).runs[j.val]? = some (upd T j) := by
  fin_cases j <;> rfl

theorem inv_w4 (T : Table G3) : Inv4 T 0 0 (w4 T) := by
  refine ⟨rfl, fun j => ?_, fun j m hm s k h he => ?_, by simp [w4], rfl⟩
  · have hs : stage 0 0 j = 0 := by simp [stage]
    rw [hs]
    exact ⟨upd T j, w4_runs T j, rfl, rfl, by simp [upd, fresh, ownRun], rfl, s0f T j, k0f T j, hsk0 T j, rfl, rfl⟩
  · have hs : stage 0 0 j = 0 := by simp [stage]
    rw [hs] at hm
    obtain rfl : m = 0 := Nat.le_zero.1 hm
    rw [echo_zero T j h] at he
    exact absurd he (Finset.notMem_empty _)

theorem starts_inv' (T : Table G3) : ∃ w, Inv4 T 0 0 w ∧
    lawWith (hS T) A3 ((World.empty, false) : World G3 × (U3 G3).σ) =
      lawWith (hS T) (rounds3 12 true (bodies T 0)) ((w, false) : World G3 × (U3 G3).σ) := by
  refine ⟨w4 T, inv_w4 T, ?_⟩
  show (hS T _ (World.empty, false)).bind _ = _
  rw [start_step T s0 World.empty (by simp [World.empty])]; refine (PMF.pure_bind _ _).trans ?_
  show (hS T _ ((⟨[upd T s0], [], [], []⟩ : World G3), false)).bind _ = _
  rw [start_step T s1 _ (by simp)]; refine (PMF.pure_bind _ _).trans ?_
  show (hS T _ ((⟨[upd T s0] ++ [upd T s1], [], [], []⟩ : World G3), false)).bind _ = _
  rw [start_step T s2 _ (by simp)]; refine (PMF.pure_bind _ _).trans ?_
  show (hS T _ ((⟨[upd T s0] ++ [upd T s1] ++ [upd T s2], [], [], []⟩ : World G3), false)).bind _ = _
  rw [start_step T s3 _ (by simp)]; refine (PMF.pure_bind _ _).trans ?_
  show lawWith (hS T) (rounds3 12 true (four _ _ _ _)) _ = _
  rw [four_bodies]
  rfl
theorem walkGame_of' : WalkGame := by
  intro T hB _ r hr
  obtain ⟨w0, h0, e⟩ := starts_inv' T
  rw [e] at hr
  exact rounds_lost T hB 9 0 rfl w0 h0 r hr
end MoulinHelped.Ablation.Game.Fit
