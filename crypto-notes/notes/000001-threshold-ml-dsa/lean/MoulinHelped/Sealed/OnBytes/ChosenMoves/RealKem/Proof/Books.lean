import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreTop
import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Data
/-! # The books over the game, for other laws and secrets known from the start -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core.Wider
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinHelped.Approvals (pubs)
open MoulinHelped.Threshold
open scoped ENNReal
open MoulinHelped.Sealed.OnBytes.Core (on_le_dead both_le avg_keys)
set_option linter.unusedSectionVars false
variable [RealKem.Data]
def codedBy (G : Setup) (ver : Win → State G → X Bool) : Game Unit (Call.Ans (G := G)) Win :=
  .on (RealKem.belowLaw G) (pure ((), GameState.init, {}, [])) codedHost fun o s => down (ver o s.1.2)
def booked (W : Wire G) (A : Threshold.Adversary (layered W) α) : Deeds G α := RealKem.atFirst W >>= fun y => Prod.fst <$> (A y.1).serve inFront y.2
theorem sound_of {g : Fix G} (h : ∀ z, g z ∈ (RealKem.belowLaw G z).support) : Sound g := fun z => by
  have u (y : Ct) : y ∈ (unif Ct).support := PMF.mem_support_uniformOfFintype y
  have e : ∀ z, RealKem.belowLaw G z = belowLaw G z ∨ ∀ y, y ∈ (belowLaw G z).support := fun z => by
    rcases z with (c | c) | z
    · exact .inl ((rfl : _ = Cell.law c).trans (rfl : Cell.law c = _))
    · have k : RealKem.Extra.law c = c.law ∨ ∀ y, y ∈ c.law.support := by
        cases c with
        | sent => exact .inr u
        | made => exact .inr u
        | _ => exact .inl (by simp only [RealKem.Extra.law, Extra.law])
      exact k.imp (fun e => ((rfl : _ = RealKem.Extra.law c).trans e).trans (rfl : c.law = _)) id
    · exact .inl ((rfl : _ = Ora.law z).trans (rfl : Ora.law z = _))
  exact (e z).elim (fun e => by rw [← e]; exact h z) fun e => e _
/-! ## The books around the adversary -/
section
variable {pick : Pick G α} {ver : Win → State G → X Bool}
theorem through_eq (same : Bool) (A) : through pick same (booked W A) () =
    Hop.play ((fun r => (r.1.1, r.1.2, r.2)) <$> (RealKem.atFirst W).serve (translate same) {}) (Law.nest inFront (translate same))
      (fun f s => lastBy pick f s.2 same) A := by
  rw [through, booked, Hop.play, Sessions.serve_bind', LawfulMonad.bind_assoc, bind_map_left]
  refine congrArg _ (funext fun r => ?_)
  rw [serve_map', serve_nest, Functor.map_map, bind_map_left]
theorem books_through' (A) : through pick false (booked W A) = (RealKem.booksBy W pick).run A := funext fun _ => by
  rw [through_eq, ← aside_alone (RealKem.booksBy W pick).ν (Hop.play ..), alone, via_play]; rfl
end
theorem coded_on {pick : Pick G α} {ver : Win → State G → X Bool} (A) : (codedBy G ver).chance (through pick true (booked W A)) =
    (Game.on (RealKem.belowLaw G) ((fun r => (r.1.1, r.1.2, r.2)) <$> (RealKem.atFirst W).serve deeds ({}, GameState.init, {}, [])) (Law.nest inFront deeds)
      fun f s => (lastBy pick f s.2.1 true).serve codedHost s.2.2 >>= fun r => down (ver r.1 r.2.1.2)).chance A := by
  rw [codedBy, chance_on, chance_on]
  refine congrArg (fun p => (lazy (RealKem.belowLaw G) p (fun _ => none) true).toReal) ?_
  rw [Hop.play, pure_bind, through, booked, Hop.play, Sessions.serve_bind', LawfulMonad.bind_assoc, serve_nest, bind_map_left,
    Sessions.serve_bind', LawfulMonad.bind_assoc, bind_map_left]
  refine congrArg _ (funext fun r => ?_)
  rw [serve_map', serve_nest, Functor.map_map, bind_map_left]
/-- The steps give the game with the numbers of the scheme. -/
theorem coded_by (steps : ∀ (G : Setup) (W : Wire G), G.Ok → ∀ (w : Both W) m i run x, Sound w.g → w.Inv (m + 1) → w.Fine → i ∉ G.corrupt → w.StepsFed i run x m)
    (less : ∀ (G : Setup) (W : Wire G) (w : Both W) m, w.Inv (m + 1) → w.Inv m) {fin : α → Seats W → X Bool} {pick : Pick G α} {ver : Win → State G → X Bool}
    (lost : ∀ o f s, ¬ (Budget s.log ∧ Capped s.log) → fixed o (fin f s) true = 0)
    (ends : ∀ o f (w : Both W) m, w.Inv m → fixed o (fin f w.S) true ≤ fixed o (ver (pick true f w.d (pubs w.z)) w.z.2) true)
    {A M} (room : Room G M) (hM : Common.Sends Threshold.Move.isOracle A M) :
    (RealKem.veiled G).chance ((worldBy W fin).run A) ≤ (codedBy G ver).chance (through pick true (booked W A)) := by
  have := countable_low (G := G)
  have hG := room.1
  rw [RealKem.veiled, RealKem.staged, world_on', coded_on]
  refine on_le_dead _ (!Threshold.Move.isOracle ·) M Linked Lost (fun g x s d r mr => ?_) (fun g f s d => ?_) (fun g F F' h => ?_)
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
    · show ((fixed (ora g) (fin f s.1)).bind fun b => .pure (b && decide (true = true → s.2.Apart))) true = 0
      rw [decide_eq_false fun u => a (u rfl)]; simp
  · have L (K : Keys G) : (opening' W).serve (mid true true true true) { keys := K, learnt := RealKem.known G } = pure (((([], ()),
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
        avg (OnBytes.Core.keyLaw (corruptPairs G)) fun shown => avg (unif (Party G → Dig)) fun hedge => Ψ shown hedge := by
      rw [Sessions.mean_map, RealKem.atFirst, serve_map', Sessions.mean_map, fixed_deeds, atFirst, top_bind, top_keys, PMF.bind_map]
      refine (avg_bind ..).trans (congrArg (avg _) (funext fun shown => ?_))
      show avg (rights g (sample _ >>= _) _) _ = _
      rw [top_bind, top_draw, PMF.bind_map]
      exact (avg_bind ..).trans (congrArg (avg _) (funext fun hedge => (congrArg (avg · _) (top_pure ..)).trans (avg_pure ..)))
    rw [R]
    simp only [Sessions.mean_bind, Sessions.mean_map, mean_sample, L, fixed_pure, avg_pure, avg_pair, ← avg_keys (corruptPairs G) (Finset.nodup_toList _)]
    refine avg_le_avg fun K _ => avg_le_avg fun H _ => ?_
    refine (h _ _ (_, {}, GameState.init, {}, []) ⟨_, _, _, _, (start_inv (K := (K, H)) room).told [] (RealKem.known G), ⟨fun _ u => absurd u List.not_mem_nil, rfl⟩, fun _ u => absurd u List.not_mem_nil,
      fun _ _ _ _ u => (by cases u), fun _ _ _ _ _ u => (by obtain ⟨_, -, e⟩ := List.mem_map.1 u; cases e)⟩).trans_eq
      (congrArg F' (Prod.ext (Prod.ext rfl (funext fun i => ?_)) rfl))
    dsimp only; split_ifs with u
    · simp only [lookup_keys K (pair_opened u _), Option.getD_some]
    · rfl
  · obtain ⟨S, s⟩ := s
    obtain ⟨B, d, z, u, used⟩ := t
    obtain ⟨fx, op, fy, tl, J, A⟩ := J
    have same {r k} (J : Both.Inv ⟨g, S, s, B, d, z, u, used, fx, op, fy, tl⟩ k) (e : k = m ∨ k = m + 1) :
        avg (PMF.pure (r, S, s)) F ≤ avg (PMF.pure (r, B, d, z, u, used)) F' := by
      rw [avg_pure, avg_pure]; exact h _ _ _ ⟨fx, op, fy, tl, e.elim (· ▸ J) fun e => less _ _ _ _ (e ▸ J), A⟩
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
      exact h _ _ _ ⟨fx, op, fy, tl, (less _ _ _ _ J).told kn ln, A.told kn ln⟩
    | step i run y =>
      rw [left_step]
      by_cases c : ¬ S.log.Corrupt i ∧ (y.isLeft → ∀ t, ¬ S.log.Started i run t)
      swap; · rw [if_neg c, right ((right_step i run y).trans (if_neg (lg ▸ c)))]; exact same J (.inr rfl)
      rw [if_pos c, avg_pure]
      let w : Both W := ⟨g, S, s, B, d, z, u, used, fx, op, fy, tl⟩
      by_cases k : (w.left i y).2.Apart ∧ Budget (w.seats i run y).log ∧ Capped (w.seats i run y).log
      swap; · exact (zero _ (_, _) k).trans_le zero_le
      have all := steps G W hG w m i run y (sound_of sd) J A (fun v => c.1 (lg ▸ (J.static.bad i).2 v)) k.1 k.2.1 k.2.2
      rw [Law.nest, fixed_map, fixed_deeds, (right_step i run y).trans (if_pos (lg ▸ c)), top_map', avg_map, avg_map]
      refine (avg_const (rights g ((stepping i y).run B) (d, z, u, used)) _).symm.trans_le (avg_le_avg fun r mr => ?_)
      obtain ⟨e, fx', op', fy', tl', J'⟩ := all r mr
      dsimp only [comp]
      rw [e]
      exact h _ _ (_, r.2) ⟨fx', op', fy', tl', J'⟩
  · obtain ⟨fx, op, fy, tl, J, A⟩ := J
    obtain ⟨B, d, z, u, used⟩ := t
    rw [fixed_bind, mid_aside, PMF.bind_map, fixed_bind, show fixed g ((lastBy pick f d true).serve codedHost (z, u, used)) = .pure (pick true f d (pubs z), z, u, used) from rfl, PMF.pure_bind, fixed_down_top]
    exact (both_le _ (decide (true = true → s.2.Apart))).trans (ends (ora g) f _ _ J)
open Numbers in
theorem renumbers {pick : Pick G α} {ver : Win → State G → X Bool} (same : ∀ d σ d' σ', Numbers.Paired d σ d' σ' → ∀ f,
    ver (pick true f d (σ.1.2.stored.map fun y => (y.1, y.2.1))) σ.1.2 = ver (pick false f d' (σ'.1.2.stored.map fun y => (y.1, y.2.1))) σ'.1.2) (C : Deeds G α) :
    (codedBy G ver).chance (through pick true C) ≤ (RealKem.lazilyBy G ver false).chance (through pick false C) := by
  have start : Numbers.Paired (G := G) {} (GameState.init, {}, []) {} (GameState.init, {}, []) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, .nil, ⟨.nil, .nil, .nil, .nil⟩, ⟨fun _ => .none, .nil, .nil, .nil, rfl, .nil, .nil, .nil⟩, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
  rw [codedBy, RealKem.lazilyBy, chance_on, chance_on]
  refine (congrArg (fun p => (lazy (RealKem.belowLaw G) p (fun _ => none) true).toReal) ?_).le
  simp only [Hop.play, through, pure_bind, Sessions.serve_bind', LawfulMonad.bind_assoc]
  exact Lock.eq ((locks_all start C).bind fun y y' e => by
    have : ((lastBy pick y'.1.1 y.1.2 true).serve codedHost y.2 >>= fun r => down (ver r.1 r.2.1.2)) =
      ((lastBy pick y'.1.1 y'.1.2 false).serve (lazyHost false) y'.2 >>= fun r => down (ver r.1 r.2.1.2)) := congrArg down (same _ _ _ _ e.2 _)
    rw [e.1, this]; exact .refl _)
theorem books_by {fin : α → Seats W → X Bool} {pick : Pick G α} {ver : Win → State G → X Bool}
    (lost : ∀ o f s, ¬ (Budget s.log ∧ Capped s.log) → fixed o (fin f s) true = 0)
    (ends : ∀ o f (w : Both W) m, w.Inv m → fixed o (fin f w.S) true ≤ fixed o (ver (pick true f w.d (Approvals.pubs w.z)) w.z.2) true)
    (same : ∀ d σ d' σ', Numbers.Paired d σ d' σ' → ∀ f,
      ver (pick true f d (σ.1.2.stored.map fun y => (y.1, y.2.1))) σ.1.2 = ver (pick false f d' (σ'.1.2.stored.map fun y => (y.1, y.2.1))) σ'.1.2)
    {A M} (room : Room G M) (hM : Common.Sends Threshold.Move.isOracle A M) :
    (RealKem.veiled G).chance ((worldBy W fin).run A) ≤ (RealKem.lazilyBy G ver false).chance ((RealKem.booksBy W pick).run A) :=
  (coded_by (fun _ _ => all_steps) (fun _ _ _ _ h => h.less) lost ends room hM).trans ((renumbers same _).trans_eq (congrArg _ (books_through' A)))
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core.Wider
