import MoulinMajority.Sealed.OnBytes.ChosenMoves.Gate.Keeps
import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Books
/-! # Over ideal seals no store comes too early -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Core.Wider
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
  Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {W : Wire G}
open MoulinMajority.Approvals (pubs)
open MoulinMajority.Threshold
open scoped ENNReal
open MoulinMajority.Sealed.OnBytes.Core (on_le_dead both_le avg_keys)
/-- The test of the goal, and an output that the game does not read. -/
def early (_ : Unit) (s : Seats W) : X Bool := pure (decide (¬ Gated s.log ∧ Budget s.log ∧ Capped s.log))
def nothing : Pick G Unit := fun _ _ _ _ => .key 0 0
variable [RealKem.Data]
theorem shut_gate {A M} (room : Room G M) (hM : Common.Sends Threshold.Move.isOracle A M) :
    (RealKem.shut G).chance ((worldBy W early).run A) ≤ (codedBy G fun _ _ => pure false).chance (through nothing true (booked W A)) := by
  have steps := fun (G : Setup) (W : Wire G) => all_steps (G := G) (W := W)
  have less (G : Setup) (W : Wire G) (w : Both W) (m) (h : w.Inv (m + 1)) : w.Inv m := h.less
  have lost (o : (z : Ora) → z.Ans) (f) (s : Seats W) (d : ¬ (Budget s.log ∧ Capped s.log)) : fixed o (early f s) true = 0 :=
    PMF.pure_apply_of_ne _ _ fun u => d (of_decide_eq_true u.symm).2
  have := countable_low (G := G)
  have hG := room.1
  rw [RealKem.shut, RealKem.staged, world_on', coded_on]
  refine on_le_dead _ (!Threshold.Move.isOracle ·) M (fun g m s t => Linked g m s t ∧ Gate.Marked s.1.log s.2.seen ∧ Gated s.1.log) Lost (fun g x s d r mr => ?_) (fun g f s d => ?_) (fun g F F' h => ?_)
    (fun g sd m x s t F F' J zero h => ?_) (fun g m f s t J => ?_) A hM
  · obtain ⟨S, s⟩ := s
    cases x with
    | oracle y =>
      rcases y with (y | y) | y
      · cases (PMF.mem_support_pure_iff ..).1 mr; exact d
      · rw [left_oracle (noDraw_ask true s y) rfl] at mr; cases (PMF.mem_support_pure_iff ..).1 mr; exact d
      · rw [left_oracle (noDraw_more s y) rfl] at mr; cases (PMF.mem_support_pure_iff ..).1 mr; exact d
    | corrupt i => cases (PMF.mem_support_pure_iff ..).1 mr; exact d
    | ideal c y =>
      rw [left_kem] at mr; split_ifs at mr <;> cases (PMF.mem_support_pure_iff ..).1 mr
      · exact fun u => d ⟨(apart_kem c y).1 u.1, u.2⟩
      · exact d
    | step i run y =>
      rw [left_step] at mr; split_ifs at mr <;> cases (PMF.mem_support_pure_iff ..).1 mr
      · exact fun u => d ⟨raw_runs _ _ _ u.1, budget_add u.2.1, capped_add u.2.2⟩
      · exact d
  · rw [fixed_bind, mid_aside, PMF.bind_map]
    by_cases a : s.2.Apart
    · exact le_antisymm ((both_le _ (decide (true = true → s.2.Apart))).trans_eq (lost _ f s.1 fun u => d ⟨a, u⟩)) zero_le
    · show ((fixed (ora g) (early f s.1)).bind fun b => .pure (b && decide (true = true → s.2.Apart))) true = 0
      rw [decide_eq_false fun u => a (u rfl)]; simp
  · have L (K : Keys G) : (opening' W).serve (mid true true true) { keys := K, learnt := RealKem.known G } = pure (((([], ()),
        fun i => if i ∈ G.corrupt then some ((fun j => K.1 (pairOf i j), K.2 i), {}) else none), ⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, fun _ => {}⟩), { keys := K, learnt := RealKem.known G }) := by
      refine (Law.serve_bind ..).trans ?_
      rw [mid_keys _ _ fun p m => (mem_opened.1 m).2]
      refine (Law.serve_bind ..).trans ?_
      rw [mid_hedges _ fun i => i]
      refine congrArg (fun u => Prog.ret (((_, u), _), _)) (funext fun i => ?_)
      split_ifs with c
      · simp only [lookup_keys K.1 (pair_opened c _), Option.getD_some, if_pos c]
      · rfl
    let Ψ (shown : List ((Party G × Party G) × Dig)) (hedge : Party G → Dig) : ℝ≥0∞ :=
      F' ((([], ()), fun i => if i ∈ G.corrupt then some ((fun j => (shown.lookup (pairOf i j)).getD 0, hedge i), {}) else none),
        { log := ⟨([], ()), G.corrupt.toList.map .corrupt⟩, shown := shown, learnt := RealKem.known G }, {}, GameState.init, {}, [])
    have R : avg (fixed g ((fun r => (r.1.1, r.1.2, r.2)) <$> (RealKem.atFirst W).serve deeds ({}, GameState.init, {}, []))) F' =
        avg (Sessions.keyLaw (corruptPairs G)) fun shown => avg (unif (Party G → Dig)) fun hedge => Ψ shown hedge := by
      rw [Sessions.mean_map, RealKem.atFirst, serve_map', Sessions.mean_map, fixed_deeds, atFirst, top_bind, top_keys, PMF.bind_map]
      refine (avg_bind ..).trans (congrArg (avg _) (funext fun shown => ?_))
      show avg (rights g (sample _ >>= _) _) _ = _
      rw [top_bind, top_draw, PMF.bind_map]
      exact (avg_bind ..).trans (congrArg (avg _) (funext fun hedge => (congrArg (avg · _) (top_pure ..)).trans (avg_pure ..)))
    rw [R]
    simp only [Sessions.mean_bind, Sessions.mean_map, mean_sample, L, fixed_pure, avg_pure, avg_pair, ← avg_keys (corruptPairs G) (Finset.nodup_toList _)]
    refine avg_le_avg fun K _ => avg_le_avg fun H _ => ?_
    refine (h _ _ (_, {}, GameState.init, {}, []) ⟨⟨_, _, (start_inv (K := (K, H)) room).told [] (RealKem.known G), ⟨fun _ u => absurd u List.not_mem_nil, rfl⟩, fun _ u => absurd u List.not_mem_nil,
      fun _ _ _ _ u => (by cases u), fun _ _ _ _ _ u => (by obtain ⟨_, -, e⟩ := List.mem_map.1 u; cases e)⟩,
      fun _ _ _ _ _ _ _ _ u => (by obtain ⟨_, -, e⟩ := List.mem_map.1 u; cases e), fun _ _ _ _ _ _ _ e => (by
        obtain ⟨_, -, u⟩ := List.mem_map.1 (e ▸ List.mem_append_right _ (.head _) :); cases u)⟩).trans_eq
      (congrArg F' (Prod.ext (Prod.ext rfl (funext fun i => ?_)) rfl))
    dsimp only; split_ifs with u
    · simp only [lookup_keys K (pair_opened u _), Option.getD_some]
    · rfl
  · obtain ⟨S, s⟩ := s
    obtain ⟨B, d, z, u, used⟩ := t
    obtain ⟨⟨fx, op, J, A⟩, E⟩ := J
    have same {r k} (J : Both.Inv ⟨g, S, s, B, d, z, u, used, fx, op⟩ k) (e : k = m ∨ k = m + 1) :
        avg (PMF.pure (r, S, s)) F ≤ avg (PMF.pure (r, B, d, z, u, used)) F' := by
      rw [avg_pure, avg_pure]; exact h _ _ _ ⟨⟨fx, op, e.elim (· ▸ J) fun e => less _ _ _ _ (e ▸ J), A⟩, E⟩
    have right {x : Threshold.Move (layered W)} {y B' σ'} (e : rights g (inFront x B) (d, z, u, used) = .pure ((y, B'), σ')) :
        fixed g (Law.nest inFront deeds x (B, d, z, u, used)) = .pure (y, B', σ') := by
      rw [Law.nest, fixed_map, fixed_deeds, e, PMF.pure_map]
    have lg : S.log = B.log := J.static.log
    cases x with
    | oracle y =>
      rcases y with (y | y) | y
      · rw [right (right_ora y)]; exact same J (.inl rfl)
      · rw [left_oracle (noDraw_ask true s y) rfl, right (right_ask (ask_same J A.1.1 y _))]; exact same J (.inl rfl)
      · rw [left_oracle (noDraw_more s y) rfl, right (right_more (more_same J y _))]; exact same J (.inl rfl)
    | corrupt i => rw [right (right_corrupt i)]; exact same J (.inr rfl)
    | ideal c y =>
      rw [left_kem]
      by_cases b : ∀ i ∈ c, S.log.Corrupt i
      swap; · rw [if_neg b, right ((right_kem c y).trans (if_neg (lg ▸ b)))]; exact same J (.inr rfl)
      obtain ⟨r, kn, ln, e, e'⟩ := kem_same J c y (d, z, u, used)
      rw [if_pos b, right (((right_kem c y).trans (if_pos (lg ▸ b))).trans (top_map _ e')), show eval g (s.kem c y) = _ from e, avg_pure, avg_pure]
      exact h _ _ _ ⟨⟨fx, op, (less _ _ _ _ J).told kn ln, A.told kn ln⟩, E⟩
    | step i run y =>
      rw [left_step]
      by_cases c : ¬ S.log.Corrupt i ∧ (y.isLeft → ∀ t, ¬ S.log.Started i run t)
      swap; · rw [if_neg c, right ((right_step i run y).trans (if_neg (lg ▸ c)))]; exact same J (.inr rfl)
      rw [if_pos c, avg_pure]
      let w : Both W := ⟨g, S, s, B, d, z, u, used, fx, op⟩
      by_cases k : (w.left i y).2.Apart ∧ Budget (w.seats i run y).log ∧ Capped (w.seats i run y).log
      swap; · exact (zero _ (_, _) k).trans_le zero_le
      obtain ⟨B', d', z', u', used', fx', op', e, J'⟩ := steps G W hG w m i run y (sound_of sd) J A (fun v => c.1 (lg ▸ (J.static.bad i).2 v)) k.1 k.2.1 k.2.2
      rw [right (((right_step i run y).trans (if_pos (lg ▸ c))).trans (top_map _ e)), avg_pure]
      have hi : i ∉ G.corrupt := fun v => c.1 (lg ▸ (J.static.bad i).2 v)
      exact h _ _ _ ⟨⟨fx', op', J'⟩, Gate.marked_step (w := w) J hi E.1, Gate.gated_step (w := w) J hi E.1 E.2 J'.1 J'.2⟩
  · rw [fixed_bind, mid_aside, PMF.bind_map]
    exact ((both_le _ (decide (true = true → s.2.Apart))).trans_eq (PMF.pure_apply_of_ne _ _ fun u => (of_decide_eq_true u.symm).1 J.2.2)).trans zero_le
theorem books_gate {A M} (room : Room G M) (hM : Common.Sends Threshold.Move.isOracle A M) :
    (RealKem.shut G).chance ((worldBy W early).run A) ≤ (RealKem.lazilyBy G (fun _ _ => pure false) false).chance ((RealKem.booksBy W nothing).run A) :=
  (shut_gate room hM).trans ((renumbers (fun _ _ _ _ _ _ => rfl) _).trans_eq (congrArg _ (books_through' A)))
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Core.Wider
