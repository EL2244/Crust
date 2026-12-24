import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreBase
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.World
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.NodesStill
noncomputable section
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac serve_bind' serve_nest)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
open MoulinMajority.Adaptive.Approvals (pubs)
open MoulinMajority.Threshold
open scoped ENNReal
variable {g : Fix G}

/-! ## The set-up on both sides -/
section
variable [Bad]
omit [Bad] in
theorem drv_bind (p : X α) (f : α → X β) : (down (p >>= f) : Low G β) = down p >>= fun a => down (f a) := Common.via_bind ..
omit [Bad] in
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
theorem drv_host (x : Move G) (z) : host (lowMode G) x z = down (host (highMode G) x z) := by
  unfold host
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
theorem drv_moveAt (x : Move G) (z) : moveAt (lowHooks G) (lowMode G) x z = down (moveAt realHooks (highMode G) x z) := by
  rcases x with ⟨j, t⟩ | _ | _ | _ | (_ | _ | ⟨c, ts, m⟩ | _) <;> simp only [moveAt, drv_map, drv_host]
  · refine congrArg _ ?_
    show (ite _ _ _ : StateT _ _ _).run _ = down ((ite _ _ _ : StateT _ _ _).run _)
    split_ifs
    exacts [drv_world .., rfl]
  · refine congrArg _ ?_
    simp only [State.open]
    cases z.2.runs[c]? with
    | none => rfl
    | some a =>
      dsimp only
      rcases a.result with _ | _ | pool
      · rfl
      · rfl
      dsimp only
      split_ifs
      exacts [by rw [drv_settle, drv_map], rfl]
end
theorem fixed_down_top (p : X α) : fixed g (down p) = fixed (ora g) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask x k ih => exact ih _
/-- Code of the books over the game with falls. -/
def lazies (g : Fix G) (p : Calls G α) (σ : Stand G × Shelf G) : PMF (α × Stand G × Shelf G) := fixed g (p.serve (lazyHost false) σ)
abbrev flat (z : Stand G) : GameState G := (z.w, z.s)
theorem lazies_bind (p : Calls G α) (f : α → Calls G β) (σ) : lazies g (p >>= f) σ = (lazies g p σ).bind fun r => lazies g (f r.1) r.2 := by
  rw [lazies, serve_bind', fixed_bind]; rfl
theorem lazies_move (x : Move G) (z : Stand G) (u) : lazies g (move x) (z, u) = (fixed (ora g) (z.answer (.move x))).map fun r => (r.1, r.2, u) := by
  show fixed g ((_ <$> z.move (lowHooks G) (@lowMode (Bad.of z.fallen) G) x) >>= _) = _
  rw [Stand.answer, move_at, move_at, @drv_moveAt G (Bad.of z.fallen), ← drv_map, bind_map_left, fixed_bind, fixed_down_top]; rfl
theorem lazies_fell (j : Party G) (z : Stand G) (u) : lazies g (fell j) (z, u) =
    .pure (if z.May j then (some (z.history j), z.without j, u) else (none, z, u)) := by
  show fixed g ((_ <$> down (pure _)) >>= _) = _
  split_ifs <;> rfl
theorem falls_move (x : Move G) (z : Stand G) (o : Oracles) : ∀ r ∈ (fixed o (z.answer (.move x))).support, r.2.falls = z.falls := fun r m => by
  rw [Stand.answer, move_at, fixed_map] at m
  obtain ⟨q, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; rfl
theorem bind_same {p : PMF α} {f f' : α → PMF β} (h : ∀ a ∈ p.support, f a = f' a) : p.bind f = p.bind f' := by
  ext b; simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases u : a ∈ p.support
  · rw [h a u]
  · rw [(PMF.apply_eq_zero_iff _ _).2 u, zero_mul, zero_mul]
theorem lazies_noting (p : Prog (Act G) Act.Reply α) (z : Stand G) (u) : lazies g (p.serve noting z.falls) (z, u) =
    (fixed (ora g) (p.serve Stand.answer z)).map fun r => ((r.1, r.2.falls), r.2, u) := by
  induction p generalizing z with
  | ret a => exact (PMF.pure_map (fun r : α × Stand G => ((r.1, r.2.falls), r.2, u)) (a, z)).symm
  | draw q k ih => exact (congrArg q.bind (funext fun b => ih b z)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    refine (lazies_bind ..).trans ?_
    show _ = (fixed _ (z.answer x >>= _)).map _
    rw [fixed_bind, PMF.map_bind]
    cases x with
    | move x =>
      rw [noting, ← bind_pure_comp, lazies_bind, lazies_move, PMF.bind_map, PMF.bind_bind]
      refine bind_same fun r m => (PMF.pure_bind ..).trans ?_
      have := ih r.1 r.2
      rwa [falls_move x z _ r m] at this
    | fall j =>
      rw [noting, ← bind_pure_comp, lazies_bind, lazies_fell, PMF.pure_bind]
      refine (PMF.pure_bind ..).trans (Eq.trans ?_ (PMF.pure_bind ..).symm)
      by_cases c : z.May j
      · simp only [if_pos c]; exact ih _ (z.without j)
      · simp only [if_neg c]; exact ih _ z
theorem lazies_falls (l : List (Party G)) (z : Stand G) (u : Shelf G) : lazies g (l.mapM fun j => aid (.fall j)) (z, u) =
    .pure (l.map fun _ => (), z, { u with fallen := u.fallen ++ l }) := by
  induction l generalizing u with
  | nil => rw [List.append_nil]; rfl
  | cons j l ih =>
    rw [List.mapM_cons, lazies_bind]
    rw [show lazies g (aid (.fall j)) (z, u) = .pure ((), z, { u with fallen := u.fallen ++ [j] }) from rfl, PMF.pure_bind, lazies_bind, ih, PMF.pure_bind,
      List.append_assoc]; rfl

/-! ## From the game with falls to the game at the parties that have fallen -/
theorem leaves_at {P : α → Prop} {p : Low G α} (h : Leaves P p) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => exact fun b m => (PMF.mem_support_pure_iff ..).1 m ▸ h
  | draw q k ih => exact fun a m => let ⟨b, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih b (h b) a m
  | ask x k ih => exact ih _ (h _)
theorem leaves_up {P : α → Prop} {p : Cells G α} (h : Leaves P p) : Leaves P (up p) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem under_fallen (x : Aid G) (u : Shelf G) : Leaves (fun r => u.fallen.length ≤ r.2.fallen.length) (x.under false u) := by
  cases x <;> simp only [Aid.under, Aid.serve, Bool.false_eq_true, if_false, false_or]
  case fall => exact (by simp : u.fallen.length ≤ (u.fallen ++ [_]).length)
  case dither x _ _ => cases u.sown.lookup x; exacts [le_rfl, fun _ => le_rfl]
  case showSeed x _ => cases u.sown.lookup x <;> exact le_rfl
  all_goals first | exact le_rfl | exact fun _ => le_rfl | (split <;> first | exact le_rfl | exact fun _ => le_rfl | exact fun _ _ => le_rfl | (split <;> first | exact le_rfl | exact fun _ => le_rfl))
section
variable [Bad]
theorem host_fallen (x : Call G) (σ : Under G) : ∀ r ∈ (fixed g (hostAt x σ)).support, σ.2.fallen.length ≤ r.2.2.fallen.length := fun r m => by
  rcases x with ⟨x | j, o⟩ | x
  · rw [hostAt, fixed_map] at m
    obtain ⟨q, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact le_rfl
  · cases (PMF.mem_support_pure_iff ..).1 m; simp
  · rw [hostAt, fixed_map] at m
    obtain ⟨q, mq, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact leaves_at (leaves_up (under_fallen x σ.2)) q mq
theorem rights_call (x : Call G) (k : x.Ans → Calls G α) (σ) : rights g (.ask x k) σ = (fixed g (hostAt x σ)).bind fun r => rights g (k r.1) r.2 :=
  fixed_bind ..
theorem rights_fallen (p : Calls G α) : ∀ σ, ∀ r ∈ (rights g p σ).support, σ.2.fallen.length ≤ r.2.2.fallen.length := by
  induction p with
  | ret a => exact fun σ r m => by cases (PMF.mem_support_pure_iff ..).1 m; exact le_rfl
  | draw q k ih => exact fun σ r m => let ⟨b, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih b σ r m
  | ask x k ih =>
    intro σ r m
    rw [rights_call] at m
    obtain ⟨q, mq, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact (host_fallen x σ q mq).trans (ih _ _ r m)
end
theorem bridge (p : Calls G α) : ∀ (z : Stand G) u, letI := Bad.of z.fallen; ∀ r ∈ (lazies g p (z, u)).support,
    r.2.1.falls = z.falls ∧ (r.1, flat r.2.1, r.2.2) ∈ (rights g p (flat z, u)).support ∨
      ∃ r' ∈ (rights g p (flat z, u)).support, u.fallen.length + 2 ≤ r'.2.2.fallen.length := by
  induction p with
  | ret a => exact fun z u r m => by cases (PMF.mem_support_pure_iff ..).1 m; exact .inl ⟨rfl, (PMF.mem_support_pure_iff ..).2 rfl⟩
  | draw q k ih =>
    intro z u r m
    obtain ⟨b, mb, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact (ih b z u r m).imp (And.imp_right fun v => (PMF.mem_support_bind_iff ..).2 ⟨b, mb, v⟩)
      fun ⟨r', v, l⟩ => ⟨r', (PMF.mem_support_bind_iff ..).2 ⟨b, mb, v⟩, l⟩
  | ask x k ih =>
    intro z u r m
    let _ := Bad.of z.fallen
    replace m : r ∈ ((fixed g (lazyHost false x (z, u))).bind fun q => lazies g (k q.1) q.2).support := (fixed_bind ..) ▸ m
    obtain ⟨q, mq, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    rw [rights_call]
    have go {y} {z' : Stand G} {u'} (e : z'.falls = z.falls) (m : r ∈ (lazies g (k y) (z', u')).support)
        (v : (y, flat z', u') ∈ (fixed g (hostAt x (flat z, u))).support) :
        r.2.1.falls = z.falls ∧ (r.1, flat r.2.1, r.2.2) ∈ ((fixed g (hostAt x (flat z, u))).bind fun r => rights g (k r.1) r.2).support ∨
          ∃ r' ∈ ((fixed g (hostAt x (flat z, u))).bind fun r => rights g (k r.1) r.2).support, u.fallen.length + 2 ≤ r'.2.2.fallen.length := by
      have := ih y z' u' r m
      rw [show z'.fallen = z.fallen from congrArg List.toFinset e] at this
      exact this.imp (fun w => ⟨w.1.trans e, (PMF.mem_support_bind_iff ..).2 ⟨_, v, w.2⟩⟩)
        fun ⟨r', w, l⟩ => ⟨r', (PMF.mem_support_bind_iff ..).2 ⟨_, v, w⟩, (Nat.add_le_add_right (host_fallen x _ _ v) 2).trans l⟩
    rcases x with ⟨x | j, o⟩ | x
    · rw [lazyHost, move_at, Functor.map_map, fixed_map] at mq
      obtain ⟨y, my, rfl⟩ := (PMF.mem_support_map_iff ..).1 mq
      exact go (z' := { z with w := y.2.1, s := y.2.2, opened := z.opened ++ y.1.2 }) rfl m
        (by rw [hostAt, fixed_map]; exact (PMF.mem_support_map_iff ..).2 ⟨y, my, rfl⟩)
    · obtain ⟨r', v⟩ := (rights g (k none) (flat z, { u with fallen := u.fallen ++ [j, j] })).support_nonempty
      exact .inr ⟨r', (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, v⟩, by simpa using rights_fallen _ _ r' v⟩
    · rw [lazyHost, fixed_map] at mq
      obtain ⟨y, my, rfl⟩ := (PMF.mem_support_map_iff ..).1 mq
      exact go rfl m (by rw [hostAt, fixed_map]; exact (PMF.mem_support_map_iff ..).2 ⟨y, my, rfl⟩)
/-- A run at the fallen parties that leaves no mark is a run of the game with falls. -/
theorem bridged {p : Calls G α} {z : Stand G} {u a z' u'} {c : Bad} (ec : Bad.of z.fallen = c) (h : rights g p (flat z, u) = .pure (a, z', u'))
    (l : u'.fallen.length < u.fallen.length + 2) : ∀ r ∈ (lazies g p (z, u)).support, r.1 = a ∧ r.2.1.falls = z.falls ∧ flat r.2.1 = z' ∧ r.2.2 = u' := fun r m => by
  subst ec
  rcases bridge p z u r m with ⟨e, v⟩ | ⟨r', v, l'⟩ <;> rw [h] at v
  · obtain ⟨e₁, e₂, e₃⟩ : r.1 = a ∧ flat r.2.1 = z' ∧ r.2.2 = u' := by simpa using v
    exact ⟨e₁, e, e₂, e₃⟩
  · cases (PMF.mem_support_pure_iff ..).1 v; exact (l.not_ge l').elim

/-! ## The machines over ideal seals -/
theorem mid_aside (p : X α) (s : Mid G) : fixed g ((aside' p).serve (mid true true) s) = (fixed (ora g) p).map (·, s) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, s) a).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih => exact ih _
theorem mid_falls (K : Keys G) (l l₀ : List (Party G)) (nd : (l₀ ++ l).Nodup) :
    Prog.serve (mid true true) (l.mapM fun i => (.ask (.fall i) fun k => .ret (i, k) : Serving G (Party G × (Party G → Dig) × Dig))) { vault := { keys := K, fallen := l₀ } } =
      pure (l.map fun i => (i, Vault.ring { keys := K } i), { vault := { keys := K, fallen := l₀ ++ l } }) := by
  induction l generalizing l₀ with
  | nil => rw [List.append_nil]; rfl
  | cons i l ih =>
    rw [List.mapM_cons]
    refine (Law.serve_bind ..).trans ?_
    have n : i ∉ l₀ := fun m => (List.nodup_append.1 nd).2.2 i m i (.head _) rfl
    show (mid true true (.fall i) _ >>= _) >>= _ = _
    rw [mid, if_neg n]
    show Prog.serve (mid true true) (List.mapM _ l >>= _) { vault := { keys := K, fallen := l₀ ++ [i] } } = _
    refine (Law.serve_bind ..).trans ?_
    rw [ih _ (by rwa [List.append_assoc]), List.append_assoc]; rfl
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
  rw [books_run, Hop.play, serve_bind', LawfulMonad.bind_assoc, bind_map_left]
  refine congrArg _ (funext fun r => ?_)
  rw [serve_bind', LawfulMonad.bind_assoc, serve_nest, bind_map_left]
/-- The log of hashes only grows. -/
theorem seen_does [Bad] (i : Party G) (x : Want G) (s : Mid G) : s.seen ⊆ (does g true true i x s).2.seen := by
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
theorem seen_mid (x : Svc G) (s : Mid G) : s.seen ⊆ (eval g (mid true true x s)).2.seen := by
  cases x with
  | ora | side => exact List.Subset.refl _
  | ask => rewrite [mid, eval_map]; exact List.Subset.refl _
  | fall => rw [eval_fall]; dsimp only; split <;> exact List.Subset.refl _
  | want i x =>
    rw [mid]; split
    exacts [List.Subset.refl _, @seen_does G g (Bad.of _) i x s]
theorem seen_served (p : Serving G α) (s : Mid G) : ∀ r ∈ (fixed g (p.serve (mid true true) s)).support, s.seen ⊆ r.2.seen := by
  induction p generalizing s with
  | ret a => exact fun r m => by cases (PMF.mem_support_pure_iff ..).1 m; exact List.Subset.refl _
  | draw q k ih => exact fun r m => let ⟨b, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih b s r m
  | ask x k ih =>
    intro r m
    replace m : r ∈ ((fixed g (mid true true x s)).bind fun q => fixed g ((k q.1).serve (mid true true) q.2)).support := (fixed_bind ..) ▸ m
    rw [fixed_eval g (noDraw_mid ..), PMF.pure_bind] at m
    exact List.Subset.trans (seen_mid x s) (ih _ _ r m)
theorem budget_add {w : Log (layered D)} {e} (h : Budget (w.add e)) : Budget w := ⟨h.1.mono fun j m => by
    simp only [mem_filter, mem_univ, true_and] at m ⊢; exact .tail _ m, fun i run x y t rid k notes m => by
  obtain ⟨j, mj, c, nd⟩ := h.2 i run x y t rid k notes (.tail _ m)
  exact ⟨j, mj, fun u => c (.tail _ u), nd.sublist (List.Sublist.filterMap _ (List.sublist_cons_self ..))⟩⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
