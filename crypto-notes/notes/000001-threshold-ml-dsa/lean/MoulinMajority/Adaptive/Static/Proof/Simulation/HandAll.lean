-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.HandAll`.
import Common.Hops.Proof.LawSim
import MoulinMajority.Adaptive.Static.Proof.Simulation.HandFirst
open Common.Hop
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
namespace Hand
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common.Hop (val)
open Common.Hop (val_ret val_draw val_ask val_le_falls)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w w' : World G} {s : State G} {ds : List (Due G)}

theorem lookup_isSome {α γ : Type} [BEq α] [LawfulBEq α] (l : List (α × γ)) (a : α) : (l.lookup a).isSome ↔ a ∈ l.map (·.1) := by
  simp only [List.lookup_isSome_iff, List.mem_map, beq_iff_eq, eq_comm (a := a)]

variable (g) in
def stepL (x : Move G) (z : World G × State G × Bool) : PMF (x.Reply × World G × State G × Bool) := step Task.plan (leftMode g) x z
def firstL (w : World G) (a : PrepRun G) (κ : PrepResult G) (z : State G × Bool) : PMF ((Party G → OutputShares) × State G × Bool) :=
  if ¬ w.Sound Task.plan a.transcript then pure (0, z.1, true) else if ∃ n ∈ w.index a.transcript, n < G.maxRuns then
    ((w.ideal a κ).bind fun aim => (unif (Table G)).bind fun π => pure (w.added a κ aim π)).map (·, z) else pure (0, z)
variable (g) in
def restL (w : World G) (z : State G × Bool) {x : Move G} : MoveOutcome x → PMF (x.Reply × World G × State G × Bool)
  | .said r w' => pure (r, w', z)
  | .late y f => (fixed g (State.answer (plainHooks fun _ => drawWideMask) y z.1)).map fun r => (f r.1, w, r.2, z.2)
  | .pass w' a κ f => a.transcript.sid.elim (pure (f .quiet, w', z)) fun I =>
    (if (w'.committed.lookup I).isSome then pure (w', z) else (firstL w' a κ z).map fun r => (w'.with I r.1, r.2)).bind fun y =>
      (fixed g (State.enter (plainHooks fun _ => drawWideMask) (y.1.entryAt I a κ) y.2.1)).map fun r => (f r.1, y.1, r.2, y.2.2)
theorem first_eq (a κ) (z : State G × Bool) : (leftMode g).firstCommit w a κ z = firstL w a κ z := by
  show (if true = true ∧ ¬ w.Sound Task.plan a.transcript then _ else if ∃ n ∈ w.index a.transcript, n < G.maxRuns then _ else _ :
    Laws (later G g) (Party G → OutputShares)) z = _
  simp only [true_and, firstL]
  split_ifs <;> rfl
theorem firstL_shift (ε a κ) (z : State G × Bool) : firstL (shiftW ε w) a κ z = firstL w a κ z := rfl
theorem stepL_eq (parts : Parts) (x : Move G) (z : State G × Bool) :
    stepL g x (w, z) = (w.ahead z.1.takes x).bind (restL g w z) := by
  refine ((parts G).1 (later G g) (leftMode g) x w z ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩).trans
    (congrArg (w.ahead z.1.takes x).bind (funext fun y => ?_))
  cases y with
  | said r w' => rfl
  | late y f => exact PMF.map_comp ..
  | pass w' a κ f =>
    refine congrArg (a.transcript.sid.elim _) (funext fun I => ?_)
    rw [first_eq]
    exact congrArg (PMF.bind _) (funext fun y => PMF.map_comp ..)
theorem lost_step (parts : Parts) (x : Move G) : ∀ r ∈ (stepL g x (w, s, true)).support, r.2.2.2 = true := by
  intro r hr
  rw [stepL_eq parts, PMF.mem_support_bind_iff] at hr
  obtain ⟨y, -, hr⟩ := hr
  cases y with
  | said _ _ => rw [(PMF.mem_support_pure_iff ..).1 hr]
  | late y f => obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; rfl
  | pass w' a κ f =>
    unfold restL at hr
    rcases e : a.transcript.sid with _ | I <;> simp only [e, Option.elim] at hr
    · rw [(PMF.mem_support_pure_iff ..).1 hr]
    obtain ⟨z, hz, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    show z.2.2 = true
    split_ifs at hz
    · rw [(PMF.mem_support_pure_iff ..).1 hz]
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
    unfold firstL at hv
    split_ifs at hv
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hv; rfl
    all_goals rw [(PMF.mem_support_pure_iff ..).1 hv]

theorem one_le_pot (h : ∃ C ∈ w.crowds ds, Rooted s C) : 1 ≤ pot w s ds := by rw [pot, if_pos h]; exact le_self_add
variable (hG : G.Ok) (parts : Parts) (fronts : Fronts) (firsts : Firsts) (enters : Enters) (truth : Truth) (kept : Kept')
include hG parts fronts firsts enters truth kept
theorem step_le (x : Move G) {F : x.Reply × World G × State G × Bool → ℝ≥0∞} (B : Bounds g F) (good : Good g w s ds) :
    avg (unif (Coins G)) (fun δ => avg (stepL g x (member w s ds δ)) F) ≤ pot w s ds := by
  by_cases un : ∃ C ∈ w.crowds ds, Rooted s C
  · exact (av_le _ fun _ _ => av_le _ fun r _ => B.one r).trans (one_le_pot un)
  have e (δ : Coins G) : avg (stepL g x (member w s ds δ)) F = avg (w.ahead s.takes x) fun y =>
      avg (restL g (shiftW (mask s ds δ) w) (shiftS (mask s ds δ) s, false) (y.put (shiftW (mask s ds δ) w).committed)) F := by
    rw [member, stepL_eq parts, av_bind]
    exact (congrArg (avg · _) ((parts G).2 w s.takes x _)).trans (av_map ..)
  simp only [e]
  rw [av_comm]
  refine av_le _ fun y hy => ?_
  have front := (fronts G w s.takes x hG good.1.sane).2 y hy
  have put {w' : World G} (h : w'.committed = w.committed) (ε) : { w' with committed := (shiftW ε w).committed } = shiftW ε w' := by
    rw [shiftW, shiftW, h]
  cases y with
  | said r w' =>
    refine le_trans (av_mono _ fun δ _ => le_of_eq ((avg_pure _ _).trans ?_)) ((B.fam r w' s ds
      ⟨((kept G g hG).2 _ _ _ good.1).1 w' front.1 front.2.1, good.2⟩).trans_eq (pot_congr front.2.1.passed))
    rw [put front.2.1.passed]; rfl
  | late y f =>
    exact le_trans (av_mono _ fun δ _ => le_of_eq (av_map ..))
      (after_le hG truth kept B good (fun _ => drawWideMask) un y f)
  | pass w' a κ f =>
    obtain ⟨I, P⟩ := front
    have same := P.grows.passed
    have R := ((kept G g hG).2 _ _ _ good.1).2.1 w' a κ I P
    have sane := P.sane
    have look (ε) : ((shiftW ε w').committed.lookup I).isSome ↔ (w.committed.lookup I).isSome := by
      rw [lookup_isSome, lookup_isSome, shiftW_rids, same]
    simp only [MoveOutcome.put, put same, restL, P.run.2.2, Option.elim, look, firstL_shift]
    split_ifs at R sane ⊢ with h
    · refine le_trans (av_mono _ fun δ _ => le_of_eq ?_)
        ((enter_le hG kept B (fun _ => drawWideMask) enters R good.2 f).trans_eq (pot_congr same))
      exact (congrArg (avg · F) (PMF.pure_bind ..)).trans (av_map ..)
    have owes : w'.Owes ds := by
      rw [World.Owes, same]; exact good.1.owes.imp fun _ _ x => ⟨x.1, P.grows.pays _ x.2⟩
    obtain ⟨-, lt, index, -⟩ := firsts G w' ds a κ I s hG sane owes P.run.1 P.run.2.1 P.run.2.2
    unfold firstL
    by_cases sound : w'.Sound Task.plan a.transcript
    · refine le_trans (av_mono _ fun δ _ => le_of_eq ?_) (first_le (κ := κ) hG kept enters B good.1 same (owes.length_eq ▸ lt) P.run.2.2
        (fun _ => drawWideMask) f fun aim π => by
          have := R sound aim π 0
          rwa [show (fun j => Pi.single .wideMask ((0 : Party G → Vals) j) : Party G → OutputShares) = 0 from funext fun _ => Pi.single_zero _,
            add_zero] at this)
      rw [if_neg (not_not.2 sound), if_pos index, av_bind, av_map, av_map, av_bind]
      refine congrArg _ (funext fun aim => (av_bind ..).trans (congrArg _ (funext fun π => (avg_pure _ _).trans ?_)))
      exact av_map ..
    · refine av_le _ fun δ _ => le_trans (le_of_eq ?_) zero_le
      rw [if_pos sound, av_bind, av_map]
      refine (avg_pure _ _).trans ((av_map ..).trans ?_)
      exact (congrArg _ (funext fun r => B.lost ..)).trans (av_const _ 0)
theorem family_le (A : Prog (Move G) Move.Reply Unit) : ∀ w s ds, Good g w s ds → avg (unif (Coins G)) (fun δ =>
    Hop.val (stepL g) (fun a z => payOn g State.Split a z.2) A (member w s ds δ)) ≤ pot w s ds := by
  have falls (A : Prog (Move G) Move.Reply Unit) (z) :
      Hop.val (stepL g) (fun a z => payOn g State.Split a z.2) A z ≤ if z.2.2 = true then 0 else 1 := by
    refine val_le_falls (fun z : World G × State G × Bool => if z.2.2 = true then 0 else 1) (fun _ z => ?_) (fun x z => ?_) A z
    · unfold payOn; split_ifs; exacts [le_rfl, le_rfl, zero_le]
    · obtain ⟨w, s, _ | _⟩ := z
      · exact av_le _ fun r _ => by rw [if_neg (show ¬ false = true from nofun)]; split_ifs; exacts [zero_le, le_rfl]
      · exact av_le _ fun r hr => by rw [if_pos (lost_step parts x r hr)]; exact zero_le
  induction A with
  | ret a =>
    intro w s ds good
    refine av_le _ fun δ _ => (val_ret ..).trans_le ?_
    show (if false = true then 0 else if s.Split then 1 else 0) ≤ _
    rw [if_neg nofun]
    split_ifs with h
    · exact one_le_pot (not_not.1 fun un => unsplit hG good.1 (fun C hC x => un ⟨C, hC, x⟩) h)
    · exact zero_le
  | draw q k ih =>
    intro w s ds good
    simp only [val_draw]
    rw [av_comm]
    exact av_le _ fun b _ => ih b w s ds good
  | ask x k ih =>
    intro w s ds good
    simp only [val_ask]
    exact step_le hG parts fronts firsts enters truth kept x ⟨fun r => (falls ..).trans (by split_ifs; exacts [zero_le, le_rfl]),
      fun r w s => le_zero_iff.1 ((falls ..).trans_eq (if_pos rfl)), fun r => ih r⟩ good
end Hand

theorem handsSplit_of (parts : Parts) (fronts : Fronts) (firsts : Firsts) (enters : Enters) (truth : Truth) (kept : Kept') :
    HandsSplit := fun G g A hG => by
  have := Hand.family_le (g := g) hG parts fronts firsts enters truth kept (A ()) _ _ [] ⟨(kept G g hG).1, Nat.zero_le _⟩
  refine ((Hand.av_const _ _).symm.trans_le this).trans_eq ?_
  simp [Hand.pot, Hand.budget, World.crowds, div_eq_mul_inv]
end MoulinMajority.Adaptive
