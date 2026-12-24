import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.CoreRel
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.World
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.Still
import MoulinMajority.Sealed.OnBytes.Proof.CoreTopStart
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
  Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinMajority.Approvals (pubs)
open MoulinMajority.Threshold
open scoped ENNReal
variable {g : Fix G}

/-! ## The books around the adversary -/
section
variable {pick : Pick G α} {ver : Win → State G → X Bool}
theorem through_eq (same : Bool) (A) : through pick same (booked W A) () =
    Hop.play ((fun r => (r.1.1, r.1.2, r.2)) <$> (atFirst W).serve (translate same) {}) (Law.nest inFront (translate same))
      (fun f s => lastBy pick f s.2 same) A := by
  rw [through, booked, Hop.play, Sessions.serve_bind', LawfulMonad.bind_assoc, bind_map_left]
  refine congrArg _ (funext fun r => ?_)
  rw [serve_map', serve_nest, Functor.map_map, bind_map_left]
theorem books_through' (A) : through pick false (booked W A) = (booksBy W pick).run A := funext fun _ => by
  rw [through_eq, ← aside_alone (booksBy W pick).ν (Hop.play ..), alone, via_play]; rfl
end
/-- The host of deeds. -/
abbrev deeds : (x : Deed G) → Under G → Low G (x.Ans × Under G) := Law.nest (translate true) codedHost
theorem fixed_deeds (p : Deeds G α) (σ : Under G) : fixed g (p.serve deeds σ) = rights g p σ := by
  rw [rights, serve_nest, fixed_map, PMF.map_comp]; exact (PMF.map_id _).symm
theorem coded_on {pick : Pick G α} {ver : Win → State G → X Bool} (A) : (codedBy G ver).chance (through pick true (booked W A)) =
    (Game.on (belowLaw G) ((fun r => (r.1.1, r.1.2, r.2)) <$> (atFirst W).serve deeds ({}, GameState.init, {}, [])) (Law.nest inFront deeds)
      fun f s => (lastBy pick f s.2.1 true).serve codedHost s.2.2 >>= fun r => down (ver r.1 r.2.1.2)).chance A := by
  rw [codedBy, chance_on, chance_on]
  refine congrArg (fun p => (lazy (belowLaw G) p (fun _ => none) true).toReal) ?_
  rw [Hop.play, pure_bind, through, booked, Hop.play, Sessions.serve_bind', LawfulMonad.bind_assoc, serve_nest, bind_map_left,
    Sessions.serve_bind', LawfulMonad.bind_assoc, bind_map_left]
  refine congrArg _ (funext fun r => ?_)
  rw [serve_map', serve_nest, Functor.map_map, bind_map_left]
theorem top_pure (a : α) (σ : Under G) : rights g (pure a) σ = .pure (a, σ) := PMF.pure_map ..
theorem top_bind (p : Deeds G α) (f : α → Deeds G β) (σ) : rights g (p >>= f) σ = (rights g p σ).bind fun r => rights g (f r.1) r.2 := by
  simp only [← fixed_deeds]; rw [Sessions.serve_bind', fixed_bind]
theorem top_map {p : Deeds G α} {a σ σ'} (f : α → β) (h : rights g p σ = .pure (a, σ')) : rights g (f <$> p) σ = .pure (f a, σ') :=
  (top_bind p _ σ).trans (by rw [h, PMF.pure_bind]; exact top_pure ..)
theorem top_cell (c : Cell G) (σ : Under G) : rights g (cell c) σ = .pure (cellAt g c, σ) := PMF.pure_map ..
theorem top_extra (c : Extra G) (σ : Under G) : rights g (extra c) σ = .pure (extraAt g c, σ) := PMF.pure_map ..
theorem top_ask (x : Spot G) (σ : Under G) : rights g (aid (.ask x)) σ = .pure (base g x, σ) := PMF.pure_map ..
theorem top_ora (z : Ora) (σ : Under G) : rights g (deed (.ora z)) σ = .pure (ora g z, σ) := PMF.pure_map ..
theorem top_draw (q : PMF α) (σ : Under G) : rights g (sample q) σ = q.map (·, σ) := by
  rw [← fixed_deeds]; rfl
theorem top_keys (l : List (Party G × Party G)) (σ) : rights g (l.mapM fun p => (p, ·) <$> sample (unif Dig)) σ = (Sessions.keyLaw l).map (·, σ) := by
  simp only [← fixed_deeds]
  induction l with
  | nil => rw [Sessions.keyLaw, PMF.pure_map]; rfl
  | cons p l ih =>
    rw [List.mapM_cons, Sessions.keyLaw, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun k => ?_)
    show fixed g (Prog.serve deeds (List.mapM _ l >>= _) σ) = _
    rw [Sessions.serve_bind', fixed_bind, ih, PMF.bind_map, PMF.map_comp]; rfl
theorem fixed_down_top (p : X α) : fixed g (down p) = fixed (ora g) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask x k ih => exact ih _

/-! ## The machines over ideal seals -/
theorem mid_aside (p : X α) (s : Mid G) : fixed g ((aside' p).serve (mid true true true) s) = (fixed (ora g) p).map (·, s) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, s) a).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih => exact ih _
theorem mid_keys (s : Mid G) (l : List (Party G × Party G)) (h : ∀ p ∈ l, Open p) :
    Prog.serve (mid true true true) (l.mapM fun p => (.ask (.key p) fun k => .ret (p, k) : Served G ((Party G × Party G) × Dig))) s =
      pure (l.map fun p => (p, s.keys.1 p), s) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.mapM_cons]
    show Prog.serve (mid true true true) (List.mapM _ l >>= _) s = _
    refine (Law.serve_bind ..).trans ?_
    rw [ih fun q m => h q (.tail _ m), if_neg fun u => shut_iff.1 u (h p (.head _))]; rfl
theorem mid_hedges (s : Mid G) {n : ℕ} (e : Fin n → Party G) : Prog.serve (mid true true true) (each n fun i => (.ask (.hedge (e i)) .ret : Served G Dig)) s =
    pure (fun i => if e i ∈ G.corrupt then s.keys.2 (e i) else 0, s) := by
  induction n with
  | zero => exact congrArg (fun u => Prog.ret (u, s)) (funext fun i => i.elim0)
  | succ n ih =>
    show Prog.serve (mid true true true) (each n _ >>= _) s = _
    refine (Law.serve_bind ..).trans ?_
    rw [ih fun i => e i.succ]
    exact congrArg (fun u => Prog.ret (u, s)) (funext fun i => by refine Fin.cases rfl (fun _ => rfl) i)
theorem mid_wishes (i : Party G) (p : Acts G α) (s : Mid G) :
    (p.via fun w => (.ask (.wish i w) .ret : Served G _)).serve (mid true true true) s = p.serve (fun x s => s.wish true true true i x) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih => exact congrArg (s.wish true true true i x >>= ·) (funext fun r => ih r.1 r.2)
theorem left_step (S : Seats W) (s : Mid G) (i run x) : fixed g (Law.nest moving' (mid true true true) (.step i run x) (S, s)) =
    if ¬ S.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ S.log.Started i run t) then
      let y := lefts g i ((S.desk i).step i W x) s
      .pure (some (y.1.1, []), ⟨S.log.add (.step i run x y.1.1 []), update S.desk i y.1.2⟩, y.2)
    else .pure (none, S, s) := by
  rw [Law.nest, moving']
  split_ifs
  · rw [serve_map', mid_wishes, fixed_map, fixed_map, runs_fixed (still_desk ..).1, PMF.pure_map, PMF.pure_map]
  · rfl

/-! ## What is lost stays lost -/
theorem apart_does (i : Party G) (x : Wish G) (s : Mid G) : s.seen ⊆ (does g true true true i x s).2.seen ∧
    ((does g true true true i x s).2.early = false → s.early = false) := by
  have r : s.seen ⊆ s.seen ∧ (s.early = false → s.early = false) := ⟨List.Subset.refl _, id⟩
  cases x with
  | old κ x => cases x with
    | hash | nonce => exact ⟨List.subset_cons_self .., id⟩
    | ora => exact r
    | pub => rw [does_pub]; exact r
    | tag => rw [does_tag]; exact r
    | seeds => rw [does_seeds]; split <;> exact r
    | runKey => rw [does_runKey]; split <;> exact r
    | check => rw [does_check]; exact r
    | due => rw [does_due]; exact r
    | expects => rw [does_expects]; exact r
    | close l v S last m =>
      rw [does_close]; split
      · exact r
      · unfold Mid.closed; split <;> exact r
  | cts c | cohort c _ => exact ⟨List.subset_cons_self .., id⟩
  | send u t j => exact ⟨List.Subset.refl _, fun e => (Bool.or_eq_false_iff.1 e).1⟩
  | flow j h rid out => rw [does_flow]; dsimp only; split_ifs <;> exact r
  | wide u th => rw [does_wide]; split <;> exact r
  | context => exact r
theorem apart_runs (i : Party G) (p : Acts G α) (s : Mid G) (h : (lefts g i p s).2.Good) : s.Good := by
  induction p generalizing s with
  | ret a => exact h
  | draw q k ih => exact ih _ s h
  | ask x k ih =>
    rw [lefts, runs_ask] at h
    have := ih _ _ h
    exact ⟨Seen.Apart.mono this.1 (apart_does i x s).1, (apart_does i x s).2 this.2⟩
theorem ran_add {w : Log (layered W)} {e t rid} (h : Ran w t rid) : Ran (w.add e) t rid :=
  let ⟨i, run, x, y, n, notes, m, u⟩ := h; ⟨i, run, x, y, n, notes, .tail _ m, u⟩
theorem budget_add {w : Log (layered W)} {e} (h : Budget (w.add e)) : Budget w := fun t rid r => by
  obtain ⟨j, mj, c, nd⟩ := h t rid (ran_add r)
  exact ⟨j, mj, fun u => c (.tail _ u), nd.sublist (List.Sublist.filterMap _ (List.sublist_cons_self ..))⟩
theorem caps_add {w : Log (layered W)} {e} (h : Caps (w.add e)) : Caps w :=
  ⟨(Set.ncard_le_ncard (by rintro _ ⟨ρ, r⟩; exact ⟨ρ, ran_add r⟩) (Set.toFinite _)).trans h.1,
    (Set.ncard_le_ncard (by rintro _ ⟨S, key, ρ, r⟩; exact ⟨S, key, ρ, ran_add r⟩) (Set.toFinite _)).trans h.2⟩
theorem capped_add {w : Log (layered W)} {e} (h : Capped (w.add e)) : Capped w := ⟨caps_add h.1, fun i r p x y n m => h.2.1 i r p x y n (.tail _ m),
  fun l i r x y n l' u => h.2.2 (e :: l) i r x y n l' (congrArg (e :: ·) u)⟩
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Core
