import MoulinMajority.Sealed.OnBytes.Proof.CoreRel
import MoulinMajority.Sealed.OnBytes.Proof.World
import MoulinMajority.Sealed.OnBytes.Proof.NodesStill
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
open MoulinMajority.Approvals (pubs)
open MoulinMajority.Threshold
open scoped ENNReal
variable {g : Fix G}

/-! ## The set-up on both sides -/
theorem drv_bind (p : X α) (f : α → X β) : (down (p >>= f) : Low G β) = down p >>= fun a => down (f a) := Common.via_bind ..
theorem drv_map (f : α → β) (p : X α) : (down (f <$> p) : Low G β) = f <$> down p := by
  rw [← bind_pure_comp, drv_bind, ← bind_pure_comp]; rfl
theorem drv_settle (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) :
    State.settle (lowHooks G) c p s = down (State.settle realHooks c p s) := by
  induction p generalizing s with
  | ask x k ih =>
    simp only [State.settle]
    cases s.runs[c]? with
    | none => rfl
    | some a => simp only [Option.elim, drv_bind]; exact congrArg _ (funext fun y => ih y.1 y.2)
  | send f k _ => simp only [State.settle]; cases s.runs[c]? <;> rfl
  | _ => rfl
theorem drv_enter (e : Entry G) (s : State G) : State.enter (lowHooks G) e s = down (State.enter realHooks e s) := by
  unfold State.enter
  cases e.transcript.task <;> simp only [drv_bind, drv_map, drv_settle] <;> rfl
theorem drv_online (x : OnlineMove G) (s : State G) : State.answer (lowHooks G) x s = down (State.answer realHooks x s) := by
  cases x with
  | ora z => rfl
  | look => rfl
  | next c r p =>
    simp only [State.answer]
    cases s.runs[c]? with
    | none => rfl
    | some a =>
      dsimp only
      rcases a.take s.tags (fun _ => False) r p with _ | y | y
      exacts [rfl, rfl, drv_settle ..]
  | sign c ts m =>
    simp only [State.answer]
    cases s.runs[c]? with
    | none => rfl
    | some a =>
      dsimp only
      rcases a.result with _ | _ | pool
      · rfl
      · rfl
      dsimp only
      split_ifs
      all_goals first | rfl | exact drv_settle ..
abbrev lowMode (G : Setup) : Mode G (StateT (State G) (Low G)) := mode (lowHooks G) fun _ _ _ => pure 0
abbrev highMode (G : Setup) : Mode G (StateT (State G) X) := mode realHooks fun _ _ _ => pure 0
theorem drv_world (w : World G) (c a k s) : (w.settle (lowMode G) c a k).run s = down ((w.settle (highMode G) c a k).run s) := by
  cases k with
  | done κ =>
    simp only [World.settle, World.commit]
    cases a.transcript.sid with
    | none => rfl
    | some I =>
      simp only [Option.elim]
      have e : (lowMode G).enter = fun e s => down (State.enter realHooks e s) := funext₂ drv_enter
      split_ifs
      · simp only [StateT.run, bind, StateT.bind, pure, StateT.pure, Functor.map, StateT.map, e]
        exact (drv_bind (State.enter realHooks _ s) fun x => pure ((x.1, _), x.2)).symm
      · simp only [StateT.run, bind, StateT.bind, pure, StateT.pure, Functor.map, StateT.map, e]
        exact (drv_bind (State.enter realHooks _ s) fun x => pure ((x.1, _), x.2)).symm
  | _ => rfl
theorem drv_host (x : Move G) (z) : host (lowMode G) x z = down (Sessions.core x z) := by
  unfold Sessions.core host
  rw [drv_map]
  refine congrArg _ ?_
  cases x with
  | reply c r p =>
    rcases h : z.1.hears c r p with _ | y
    · rw [answer_reply_none _ _ _ h, answer_reply_none _ _ _ h]; rfl
    obtain ⟨a, ha⟩ : ∃ a, z.1.runs[c]? = some a := by
      rcases u : z.1.runs[c]? with _ | a
      · simp [World.hears, u] at h
      · exact ⟨a, rfl⟩
    rcases y with y | k
    · rw [answer_reply_word _ _ _ ha h, answer_reply_word _ _ _ ha h]; rfl
    rw [answer_reply _ _ _ ha h, answer_reply _ _ _ ha h, StateT.run_bind, StateT.run_bind, drv_bind]
    have e : (z.1.drawn (lowMode G) ⟨a.transcript.task, r :: a.transcript.past⟩).run z.2 =
        down ((z.1.drawn (highMode G) ⟨a.transcript.task, r :: a.transcript.past⟩).run z.2) := by
      unfold World.drawn; split
      · split <;> rfl
      · rfl
    rw [e]
    refine congrArg _ (funext fun w => ?_)
    rw [StateT.run_bind, StateT.run_bind, drv_bind]
    split_ifs
    · exact congrArg _ (funext fun v => drv_world ..)
    · exact drv_world ..
  | online x =>
    show (_ <$> State.answer (lowHooks G) x : StateT _ _ _).run _ = down ((_ <$> State.answer realHooks x : StateT _ _ _).run _)
    simp only [StateT.run_map, drv_map]; exact congrArg _ (drv_online ..)
  | look => rfl
  | start j t =>
    simp only [answer]
    show (ite _ _ _ : StateT _ _ _).run _ = down ((ite _ _ _ : StateT _ _ _).run _)
    split_ifs
    exacts [drv_world .., rfl]
  | abort c => simp only [answer]; cases z.1.runs[c]? <;> rfl
theorem fixed_down_top (p : X α) : fixed g (down p) = fixed (ora g) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask x k ih => exact ih _
theorem top_bind (p : Calls G α) (f : α → Calls G β) (σ) : rights g (p >>= f) σ = (rights g p σ).bind fun r => rights g (f r.1) r.2 := by
  rw [rights, Sessions.serve_bind', fixed_bind]; rfl
theorem top_move (x : Move G) (z u) : rights g (move x) (z, u) = (fixed (ora g) (Sessions.core x z)).map fun r => (r.1, r.2, u) := by
  show fixed g ((_ <$> host (lowMode G) x z) >>= _) = _
  rw [drv_host, bind_map_left, fixed_bind, fixed_down_top]; rfl
theorem top_via (p : Sessions.Moves G α) (z u) : rights g (p.via (move ·)) (z, u) = (fixed (ora g) (p.serve Sessions.core z)).map fun r => (r.1, r.2, u) := by
  induction p generalizing z with
  | ret a => exact (PMF.pure_map (fun r : α × GameState G => (r.1, r.2, u)) (a, z)).symm
  | draw q k ih => exact (congrArg q.bind (funext fun b => ih b z)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    refine (top_bind ..).trans ?_
    rw [top_move, PMF.bind_map]
    show _ = (fixed _ (Sessions.core x z >>= _)).map _
    rw [fixed_bind, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem top_keys (l : List (Party G × Party G)) (σ) : rights g (l.mapM fun p => (p, ·) <$> sample (unif Dig)) σ = (Sessions.keyLaw l).map (·, σ) := by
  induction l with
  | nil => rw [Sessions.keyLaw, PMF.pure_map]; rfl
  | cons p l ih =>
    rw [List.mapM_cons, Sessions.keyLaw, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun k => (top_bind ..).trans ((PMF.pure_bind (a := ((p, k), σ)) ..).trans ((top_bind ..).trans ?_)))
    rw [ih, PMF.bind_map, PMF.map_comp]; rfl
theorem avg_keys (l : List (Party G × Party G)) (nd : l.Nodup) (Ψ : List ((Party G × Party G) × Dig) → ℝ≥0∞) :
    avg (unif (Party G × Party G → Dig)) (fun K => Ψ (l.map fun p => (p, K p))) = avg (Sessions.keyLaw l) Ψ := by
  induction l generalizing Ψ with
  | nil => rw [Sessions.keyLaw, avg_pure]; exact avg_const _ (Ψ [])
  | cons p l ih =>
    rw [Sessions.keyLaw, avg_bind, avg_unif_set (fun K : Party G × Party G → Dig => K p) (fun K y => update K p y) (fun _ _ => update_self ..) (fun _ _ => by simp), avg_swap]
    refine congrArg (avg (unif Dig)) (funext fun k => ?_)
    rw [avg_map, ← ih (List.nodup_cons.1 nd).2]
    refine congrArg _ (funext fun K => congrArg Ψ ?_)
    rw [List.map_cons, update_self]
    exact congrArg _ (List.map_congr_left fun q m => by rw [update_of_ne fun e : q = p => (List.nodup_cons.1 nd).1 (e ▸ m)])
theorem mid_aside (p : X α) (s : Mid G) : fixed g ((aside' p).serve (mid true true) s) = (fixed (ora g) p).map (·, s) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, s) a).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih => exact ih _
theorem mid_keys (s : Mid G) (l : List (Party G × Party G)) (h : ∀ p ∈ l, Open p) :
    Prog.serve (mid true true) (l.mapM fun p => (.ask (.key p) fun k => .ret (p, k) : Serving G ((Party G × Party G) × Dig))) s =
      pure (l.map fun p => (p, s.keys.1 p), s) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.mapM_cons]
    show Prog.serve (mid true true) (List.mapM _ l >>= _) s = _
    refine (Law.serve_bind ..).trans ?_
    rw [ih fun q m => h q (.tail _ m), if_neg fun u => shut_iff.1 u (h p (.head _))]; rfl
theorem mid_hedges (s : Mid G) {n : ℕ} (e : Fin n → Party G) : Prog.serve (mid true true) (each n fun i => (.ask (.hedge (e i)) .ret : Serving G Dig)) s =
    pure (fun i => if e i ∈ G.corrupt then s.keys.2 (e i) else 0, s) := by
  induction n with
  | zero => exact congrArg (fun u => Prog.ret (u, s)) (funext fun i => i.elim0)
  | succ n ih =>
    show Prog.serve (mid true true) (each n _ >>= _) s = _
    refine (Law.serve_bind ..).trans ?_
    rw [ih fun i => e i.succ]
    exact congrArg (fun u => Prog.ret (u, s)) (funext fun i => by refine Fin.cases rfl (fun _ => rfl) i)
theorem mid_wants (i : Party G) (p : Steps G α) (s : Mid G) :
    (p.via fun w => (.ask (.want i w) .ret : Serving G _)).serve (mid true true) s = p.serve (fun x s => s.want true true i x) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih => exact congrArg (s.want true true i x >>= ·) (funext fun r => ih r.1 r.2)
theorem books_run (pick : Pick D α β) (A) : (booksBy D pick).run A () = Hop.play (first D) front (lastBy pick) A := by
  rw [← aside_alone (booksBy D pick).ν (Hop.play ..), alone, via_play]; rfl
theorem books_on {pick : Pick D α β} {Z τ : Type} {W : Z → Type} (ν : (z : Z) → PMF (W z)) (f : Prog Z W (Unit × τ)) (h : (x : Call G) → τ → Prog Z W (x.Ans × τ))
    (l : β → τ → Prog Z W Bool) (A) : (Game.on ν f h l).chance ((booksBy D pick).run A) =
      (Game.on ν (f >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$> (first D).serve h y.2) (Law.nest front h)
        fun a s => (lastBy pick a s.1).serve h s.2 >>= fun r => l r.1 r.2).chance A := by
  rw [chance_on, chance_on]
  refine congrArg (fun p => (lazy ν p (fun _ => none) true).toReal) ?_
  simp only [Hop.play, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun y => ?_)
  rw [books_run, Hop.play, Sessions.serve_bind', LawfulMonad.bind_assoc, bind_map_left]
  refine congrArg _ (funext fun r => ?_)
  rw [Sessions.serve_bind', LawfulMonad.bind_assoc, serve_nest, bind_map_left]
/-- The log of hashes only grows. -/
theorem seen_does (i : Party G) (x : Want G) (s : Mid G) : s.seen ⊆ (does g true true i x s).2.seen := by
  cases x with
  | hash | nonce => exact List.subset_cons_self ..
  | close l v S last m =>
    rw [does_close]; split
    · exact List.Subset.refl _
    · unfold Mid.closed; split <;> exact List.Subset.refl _
  | check => rewrite [does_check]; exact List.Subset.refl _
  | due => rewrite [does_due]; exact List.Subset.refl _
  | expects => rewrite [does_expects]; exact List.Subset.refl _
  | _ => simp
theorem seen_runs (i : Party G) (p : Steps G α) (s : Mid G) : s.seen ⊆ (lefts g i p s).2.seen := by
  induction p generalizing s with
  | ret a => exact List.Subset.refl _
  | draw q k ih => exact ih _ s
  | ask x k ih => rw [lefts, runs_ask]; exact List.Subset.trans (seen_does i x s) (ih _ _)
theorem budget_add {w : Log (layered D)} {e} (h : Budget (w.add e)) : Budget w := fun i run x y t rid k notes m => by
  obtain ⟨j, mj, c, nd⟩ := h i run x y t rid k notes (.tail _ m)
  exact ⟨j, mj, fun u => c (.tail _ u), nd.sublist (List.Sublist.filterMap _ (List.sublist_cons_self ..))⟩
end MoulinMajority.Sealed.OnBytes.Core
