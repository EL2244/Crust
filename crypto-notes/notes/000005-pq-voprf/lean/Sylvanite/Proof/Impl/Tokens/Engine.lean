import Sylvanite.Proof.Impl.Tokens.EngineRel
import Sylvanite.Proof.Impl.Tokens.Mac
import Sylvanite.Proof.Impl.Tokens.Auth
import Sylvanite.Proof.Impl.Erase
/-! engine.rs does what the unlinkability game's glue does. -/
open Aeneas Aeneas.Std sylvanite_tokens machine
namespace Sylvanite.Impl.Tok.Engine
open Final hiding Bytes
open Final.Model Sylvanite.Tok Sylvanite.Tok.Engine Sylvanite.Comp Shape

variable {T K St Sk E : Type} {I : sylvanite_core.scheme.Scheme T K St Sk E} {code : U8}
  {Q : Type} {R : Q → Type} {Leak : Type} {S : Scheme Q R Leak} {M : Model Q R} {H : ∀ q, R q} {ρ : Runs I code S H}
  {t t' : S.Clients} {w : Site K St} {v : List Note} {g : World}

theorem stale_eq (a b : U64) : engine.stale a b = .ok (decide (Stale a b)) := by
  have : engine.stale a b ⦃ r => r = decide (Stale a b) ⦄ := by
    unfold engine.stale engine.PATIENCE
    split <;> step as ⟨i, hi⟩ <;> rw [decide_eq_decide, Stale] <;> scalar_tac
  obtain ⟨_, e, rfl⟩ := WP.spec_imp_exists this; exact e

theorem timed_eq (a d) : engine.timed a d = .ok (timed d a) := by
  cases a <;> simp [engine.timed, timed, FAILURES]
  split <;> simp_all

theorem timed_redact (d a) : timed d (redact a) = timed d a := by
  cases a <;> first | rfl | (simp only [redact]; split <;> rfl)

theorem step_eq (c : engine.Client K St) (ev) : engine.step c ev = step c.config c.memory c.at ev >>= fun x =>
    engine.enter { c with memory := x.2, «at» := .Idle } x.1.1 x.1.2 := by
  unfold engine.step; rfl

theorem resume_eq (c : engine.Client K St) (ev now) : engine.resume c ev now = engine.step c ev >>= fun x =>
    if Stale x.2.began now ∧ timed x.2.engine.drawn x.1 then engine.enter x.2 .Idle (.Fail .Network) else .ok x := by
  unfold engine.resume
  congr 1; funext ⟨a, c1⟩
  simp only [stale_eq, timed_eq, bind_tc_ok, uncurry]
  by_cases h : Stale c1.began now <;> cases timed c1.engine.drawn a <;> simp [h]

theorem abandon_eq (c m t) : start c m 1#u8 (.new _) (.new _) t = .ok ((.Idle, .Fail .Malformed), m) := by
  unfold start FORGET SHOW REFILL
  rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
  dsimp only
  rw [if_neg (by scalar_tac)]
  simp only [machine.fail, bind_tc_ok]

/-- The state after an action has been performed, with result `ev`. -/
structure Mid (ρ : Runs I code S H) (n : ℕ) (v : List Note) (z : Note) (o : Object K St) (w : Site K St)
    (e : engine.Engine K St) (ev : Event) (g : World) (y : Obj) (t : S.Clients) : Prop where
  base : Base (code := code) { o with now := { o.now with engine := e } } z.key y
  key : KeyRel ρ t e y
  room : e.states.length ≤ after y.pos
  rest : ∃ l, Rest ρ (some n) l w v g t ∧
    Post (step y.cfg y.mem y.pos ev) fun r => ends r.1.2 ∨ Sess ρ t e y ∧ ∀ j ∈ y.opened, j ∈ l

abbrev Same (ρ : Runs I code S H) {α} (u : M.σ) (a : α × Site K St) (b : (α × List Note × World × S.Clients) × M.σ) : Prop :=
  a.1 = b.1.1 ∧ Rel ρ a.2 b.1.2 ∧ u = b.2

theorem room_le (pos) : Shape.room pos ≤ after pos := by cases pos <;> simp [after, Shape.room]

variable (S) in
/-- The game's clients over the ungated OPRF. -/
noncomputable abbrev inner (k : Kind) (b : Bool) : ∀ q : UQ, World × S.Clients → M.Prog (q.Ans Leak × World × S.Clients) :=
  through (tokenClients k ⊤ b) fun q s => hon (Whole.free S q s)

/-- What the untranslated code does once the game has answered `a`. -/
noncomputable def rest (v : List Note) (n : ℕ) (began now : U64) (d : Bool) (a : List Leak × Option Action) :
    M.Adv UQ (UQ.Ans Leak) ((List Leak × Option Action) × List Note) :=
  let v := if a.2.isSome then v.modify n ({ · with drawn := d }) else v
  if Stale began now ∧ a.2.any (timed d) then
    (fun a' => (([], some (.Fail .Network)), saw (saw v n a.2) n a')) <$> call (RG := UQ.Ans Leak) (abandon n began)
  else Pure.pure (([], a.2), saw v n a.2)

theorem after_mid {n z o e ev y k b now lk u} (hz : v[n]? = some z) (bg : z.began = o.now.began)
    (lt : n < w.objs.length) (m : Mid ρ n v z o w e ev g y t) :
    let r := w.enter n o (engine.resume { o.now with engine := e } ev now)
    let a := g.enter n y (step y.cfg y.mem y.pos ev)
    ∀ x ∈ ((drive (inner S k b) (rest (M := M) v n z.began now e.drawn (lk, a.1)) (a.2, t)).run M.step u).support,
      Same ρ u ((([] : List Leak), r.1), r.2) ((x.1.1.1, x.1.1.2, x.1.2), x.2) := by
  obtain ⟨l, h, s⟩ := m.rest
  let v' := v.modify n ({ · with drawn := e.drawn })
  have one := enter_rel (h.note _) (o := o) (z := { z with drawn := e.drawn }) (v := v') m.base rfl rfl (by simp [v', hz]) m.key _
    (fun _ => ⟨bg, rfl⟩) (step_good _ _ _ _) m.room s .Idle
  have se : engine.step { o.now with engine := e } ev = step y.cfg y.mem y.pos ev >>= fun x =>
      engine.enter { o.now with engine := e, memory := x.2, «at» := .Idle } x.1.1 x.1.2 := by
    rw [step_eq, m.base.cfg, m.base.mem, m.base.pos]
  dsimp only at one
  intro r a x hx
  unfold rest at hx
  rw [bg] at hx
  rcases e1 : val (step y.cfg y.mem y.pos ev) with _ | ⟨⟨pos, a1⟩, mem⟩
  · have er : r = w.enter n o (engine.step { o.now with engine := e } ev) := by
      simp only [r, resume_eq, se, Site.enter, val_bind, e1, Option.bind_none]
    have : a.1 = none := by simp only [a, World.enter, e1]
    have one := enter_rel h (o := o) m.base rfl rfl hz m.key _ (by simp [e1]) (step_good _ _ _ _) m.room s .Idle
    simp only [this, Option.isSome_none, Bool.false_eq_true, if_false] at hx
    rw [if_neg (by simp)] at hx
    obtain rfl : x = _ := by simpa using hx
    rw [er, se]; exact ⟨congrArg _ (one.1.trans this), by have := one.2; rwa [show (g.enter ..).1 = none from ‹_›] at this, rfl⟩
  have ea : a.1 = some (redact a1) := by simp only [a, World.enter, e1]
  have e1' := val_some.1 e1
  rw [if_pos (show a.1.isSome by simp [ea])] at hx
  by_cases c : Stale o.now.began now ∧ timed e.drawn a1
  swap
  · have er : r = w.enter n o (engine.step { o.now with engine := e } ev) := by
      simp only [r, resume_eq, se, e1', bind_tc_ok, val_enter]
      rw [if_neg (by cases ends a1 <;> exact c)]
    rw [if_neg (by simpa [ea, timed_redact] using c)] at hx
    obtain rfl : x = _ := by simpa using hx
    rw [er, se]; exact ⟨congrArg _ one.1, one.2, rfl⟩
  rw [if_pos (by simpa [ea, timed_redact] using c)] at hx
  have nd : ends a1 = false := by have := c.2; cases a1 <;> first | rfl | cases this
  let c1 : engine.Client K St := { o.now with engine := e, memory := mem, «at» := pos }
  let o1 : Object K St := { o with now := c1, todo := some a1 }
  have w1 : (w.enter n o (step y.cfg y.mem y.pos ev >>= fun x =>
      engine.enter { o.now with engine := e, memory := x.2, «at» := .Idle } x.1.1 x.1.2)).2 =
      { w with objs := w.objs.set n o1 } := by
    simp only [e1', bind_tc_ok, val_enter, nd, Site.enter, val_ok]
    have := c.2; cases a1 <;> first | (simp [o1, c1]; done) | cases this
  have h2 := one.2
  erw [w1] at h2
  obtain ⟨z1, y1, hz1, hy1, r1, h3⟩ := h2.take (n := n) (o := o1) (by simp [lt])
  have er : r = (some (.Fail .Network), { w with
      objs := (w.objs.set n o1).set n { o1 with
        now := { c1 with «at» := .Idle, engine := { e with states := .new _, next := 0#usize } }, todo := none }
      headers := w.headers ++ [] }) := by
    simp only [r, resume_eq, se, e1', bind_tc_ok, val_enter, nd, Bool.false_eq_true, if_false, if_pos c,
      Site.enter, List.set_set, val_ok]; rfl
  simp only [drive_map, drive_call, through, abandon, tokenClients, show a.2.objs[n]? = some y1 from hy1, abandon_eq,
    World.enter, val_ok, pure_def, drive_pure, map_pure, run_map, run_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hx
  subst hx
  rw [er]
  refine ⟨rfl, ?_, rfl⟩
  refine id (h3.put (x := { z1 with last := some (.Fail .Malformed) }) (v' := saw (saw v' n a.1) n (some (.Fail .Malformed)))
    (o := { o1 with
      now := { c1 with «at» := .Idle, engine := { e with states := .new _, next := 0#usize } }, todo := none })
    (y := { y1 with pos := .Idle, todo := none, opened := [] })
    ⟨{ r1.base with pos := rfl }, rfl, by simp, r1.key, by simp [Sess]⟩ (by simp) (List.length_modify ..)
    (fun _ e => by
      have e : (List.modify _ n _)[n]? = _ := e
      rw [List.getElem?_modify_eq, show (saw v' n a.1)[n]? = some z1 from hz1] at e; cases e; rfl)
    (fun m ne => List.getElem?_modify_ne _ _ ne.symm) [])

theorem lift_all {α β} {Φ : α → β → Prop} {p : PMF α} {q : PMF β} (h : ∀ a, ∀ b ∈ q.support, Φ a b) : Lift Φ 0 p q := by
  rw [← PMF.bind_pure p, ← PMF.bind_pure q]
  exact Lift.bind_left fun a _ => Lift.bind_right fun b hb => Lift.pure (h a b hb)

theorem toOutputs_bytes (l : alloc.vec.Vec (Array U8 num(digestBytes)#usize)) : toOutputs (l.val.map (bytesV ·.val)) = some l := by
  have : ∀ l : List (Array U8 num(digestBytes)#usize), (l.map (bytesV ·.val)).mapM (fun b : Bytes => if h : b.length = num(digestBytes) then
      some (Array.make num(digestBytes)#usize (b.map fun x => (⟨x⟩ : U8)) (by simpa using h)) else none) = some l := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons, List.mapM_cons, ih, dif_pos (by simp [bytesV])]
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      congr 2; ext1; simp [bytesV, Function.comp_def]
  rw [toOutputs, this, Option.bind_some, dif_pos (by scalar_tac)]
  congr 1; ext1; simp

variable {𝒪 : List Byte → Block} [Hashing 𝒪]

/-- The result `r` of the code after the game's `perform` has given `x`. -/
def Led (ρ : Runs I code S H) (n : ℕ) (v : List Note) (z : Note) (o : Object K St) (w : Site K St) (now : U64) (u : M.σ)
    (r : Option Action × Site K St) (x : ((List Leak × Event × World × Obj) × S.Clients) × M.σ) : Prop :=
  x.2 = u ∧ ∃ w' e, (w'.objs = w.objs ∧ e.drawn = (o.now.engine.drawn || asks o.todo)) ∧ r = w'.enter n o (engine.resume { o.now with engine := e } x.1.1.2.1 now) ∧
    Mid ρ n v z o w' e x.1.1.2.1 x.1.1.2.2.1 x.1.1.2.2.2 x.1.2

/-- The event `ev'` that the untranslated code passes on for the action, if the adversary gave `ev`. -/
def Given (𝒪 : List Byte → Block) (I : sylvanite_core.scheme.Scheme T K St Sk E) (code : U8) (key : Tok.Bytes) (ev ev' : Event) : Action → Prop
  | .Seal m => ev' = ofBytes (some (macWith 𝒪 key (bytesV m.val)))
  | .Check m t => ev' = .Flag (macWith 𝒪 key (bytesV m.val) = bytesV t.val)
  | .Validate ref pk => ∀ k, I.validate code pk.deref ref.deref = .ok (.Ok k) →
      ∃ y, I.shorten code pk.deref = .ok y ∧ ev' = ofBytes ((okOf y).map (bytesV ·.val))
  | _ => ev' = ev

theorem performed (hM : M.Fixed H) {n z o y a} (ev ev' fault now u) (gv : Given 𝒪 I code z.key ev ev' a) (r : ObjRel ρ t o z y) (h : Rest ρ (some n) y.opened w v g t)
    (ha : o.todo = some a) :
    Lift (Led ρ n v z o w now u) 0
      (Comp.eval H (match val (engine.coins I o.now a) with
        | some (some m) => if fault.isSome ∧ draws a then Pure.pure (w.enter n o (engine.inner I o.now a none now)) else
          (fun x => { w with refs := gained I code a ++ w.refs }.enter n o
            (engine.inner I o.now a (some x) now)) <$> Comp.coin (draw m)
        | some none => let x := w.outer o.wallet ev fault a; Pure.pure (x.2.enter n o (engine.resume o.now x.1 now))
        | none => Pure.pure (w.enter n o (.fail .panic)) : Comp Q R _))
      ((drive (fun q s => hon (Whole.free S q s)) (perform (M := M) ⊤ g y ev' fault a) t).run M.step u) := by
  obtain ⟨-, -, fits, room⟩ := r.last a ha
  let e0 := { o.now.engine with drawn := o.now.engine.drawn || asks o.todo }
  have keep : ∀ {w' g' ev} x, Rest ρ (some n) y.opened w' v g' t → Mid ρ n v z o w' { e0 with error := x } ev g' y t :=
    fun x h => ⟨{ r.base with }, r.key, room.trans (room_le _), _, h, fun _ _ => .inr ⟨r.sess, fun _ h => h⟩⟩
  have inn : ∀ x ev e W, { w with refs := gained I code a ++ w.refs } = W →
      engine.perform I e0 a x = .ok (ev, e) →
      { w with refs := gained I code a ++ w.refs }.enter n o (engine.inner I o.now a (some x) now) =
        W.enter n o (engine.resume { o.now with engine := e } ev now) := fun x ev e W hw p => by
    have : engine.inner I o.now a (some x) now = engine.perform I e0 a x >>= fun y =>
        engine.resume { o.now with engine := y.2 } y.1 now := by
      cases a <;> simp [engine.inner, e0, ha, asks] <;> exact congrArg _ (funext fun _ => by simp [uncurry])
    simp [this, p, hw]
  have loaded : ∀ (k : K) c x w' g' (t' : S.Clients) ev, Shape.room y.pos = 0 → t'.keys = t.keys ++ [some c] → ρ.ck k c →
      t'.sessions = t.sessions → Rest ρ (some n) [] w' v g' t' →
      Mid ρ n v z o w' { e0 with key := some k, error := x } ev g' { y with key := some (g.loads + 1 - 1) } t' := by
    intro k c x w' g' t' ev z0 hk ck hs h'
    have st : o.now.engine.states.val = [] := List.length_eq_zero_iff.1 (by simpa [z0] using room)
    have op : y.opened = [] := by have := r.sess.1; rw [st] at this; simpa using this
    exact ⟨{ r.base with }, .some ⟨c, by simp [hk, h.loads], ck⟩, room.trans (room_le _), _, h',
      fun _ _ => .inr ⟨⟨by simp [e0, st, op], by simp [op], r.sess.2.2⟩, by simp [op]⟩⟩
  have unl : ∀ x g' (t' : S.Clients) ev, t'.keys = t.keys ++ [none] → t'.sessions = t.sessions →
      Rest ρ (some n) y.opened w v g' t' → Mid ρ n v z o w { e0 with error := x } ev g' y t' :=
    fun x g' t' ev hk hs h' => ⟨{ r.base with }, r.key.mono fun _ _ e => hk ▸ snoc_get e, room.trans (room_le _), _, h',
      fun _ _ => .inr ⟨r.sess.mono fun _ _ => by rw [hs], fun _ h => h⟩⟩
  by_cases fl : fault.isSome ∧ draws a
  · obtain ⟨m, em⟩ : ∃ m, engine.coins I o.now a = .ok (some m) := by
      have := fl.2
      cases a <;> first | exact ⟨_, rfl⟩ | cases this | skip
      have kr := r.key
      unfold KeyRel at kr
      rcases ek : o.now.engine.key with _ | k <;> rcases yk : y.key with _ | i <;> rw [ek, yk] at kr <;> cases kr
      · exact ⟨_, by simp only [engine.coins, ek]; rfl⟩
      obtain ⟨c, -, ck⟩ := ‹∃ c, _›
      obtain ⟨m, em, -⟩ := ρ.blind k c (.new _) (.new _) ck
      exact ⟨m, by simp [engine.coins, ek, em]⟩
    have pf : ∀ ev, perform (M := M) (Leak := Leak) ⊤ g y ev fault a = Pure.pure ([], failed, g, y) := fun ev => by
      have := fl.2
      cases a <;> first | exact if_pos fl.1 | cases this
    simp only [em, val_ok, if_pos fl, pf, pure_def, drive_pure, run_pure, eval_pure]
    exact Lift.pure ⟨rfl, w, { e0 with error := .Rng }, ⟨rfl, rfl⟩, (by
      have := fl.2
      cases a <;> first | (simp [engine.inner, engine.failed, failed, e0, ha, asks]; done) | cases this), keep .Rng h⟩
  simp only [if_neg fl]
  have ee : ∀ (x : V) {β : Type} (y : Result β), (let (s, _) := x.deref_mut
      sylvanite_core.erase.bytes s >>= fun _ => y) = y := fun x _ y => by
    obtain ⟨_, e, -⟩ := WP.spec_imp_exists (Api.erase_bytes_spec x.deref_mut.1)
    exact (congrArg (· >>= fun _ => y) e).trans (bind_tc_ok ..)
  have same : asks o.todo = false → { e0 with error := o.now.engine.error } = o.now.engine := fun x => by simp [e0, x]
  cases a
  case Read q =>
    obtain rfl : ev' = ev := gv
    simp only [engine.coins, val_ok, perform, pure_def, drive_pure, run_pure, eval_pure]
    have sm := same (by simp [ha, asks])
    exact Lift.pure ⟨rfl, w, o.now.engine, ⟨rfl, by simp [ha, asks]⟩, by simp only [Site.outer, h.wallets, r.base.wallet]; split <;> rfl,
      by split <;> exact sm ▸ keep _ h⟩
  case Swap q a b =>
    obtain rfl : ev' = ev := gv
    simp only [engine.coins, val_ok, perform, pure_def, drive_pure, run_pure, eval_pure, Site.outer, h.wallets,
      r.base.wallet]
    split
    · exact Lift.pure ⟨rfl, w, o.now.engine, ⟨rfl, by simp [ha, asks]⟩, rfl, same (by simp [ha, asks]) ▸ keep _ h⟩
    · refine Lift.pure ⟨rfl, _, o.now.engine, ⟨?_, by simp [ha, asks]⟩, rfl, same (by simp [ha, asks]) ▸ keep _ ?_⟩ <;> dsimp only <;>
        cases (decide (g.wallets o.wallet = bytesV a.val) && fault != some false)
      exacts [rfl, rfl, h, { h with wallets := rfl }]
  case Random m =>
    have nf : ¬ fault.isSome := fun x => fl ⟨x, rfl⟩
    simp only [if_neg nf, engine.coins, val_ok, perform, drive_map, drive_coin, run_map, run_coin, eval_map, eval_coin, draw,
      PMF.map_comp]
    refine Lift.of_map _ _ _ fun x _ => ⟨rfl, w, e0, ⟨rfl, rfl⟩, ?_, keep _ h⟩
    have : (List.ofFn x).length ≤ Usize.max := by simp; scalar_tac
    simp only [Function.comp_apply, ofBytes, Option.bind_some, toVec, dif_pos this, Option.getD_some, Option.map_some]
    exact inn _ _ _ _ rfl rfl
  case Seal m =>
    obtain rfl : ev' = _ := gv
    obtain ⟨x, ex, hx⟩ := WP.spec_imp_exists (mac_spec o.now.engine.secret m.deref)
    rw [r.base.secret, show bytesV _ = _ from bv_deref m] at hx
    obtain ⟨x', ex', e⟩ := WP.spec_imp_exists (to_vec_spec x.to_slice)
    simp only [engine.coins, val_ok, perform, pure_def, drive_pure, run_pure, eval_map, eval_coin]
    refine Lift.map_left (lift_all fun c b hb => ?_)
    obtain rfl : b = _ := by simpa using hb
    refine ⟨rfl, w, e0, ⟨rfl, rfl⟩, ?_, keep _ h⟩
    have : bytesV x.val = bytesV x'.val := by rw [e]; simp
    exact inn _ _ _ _ rfl (by simp [e0, engine.perform, ← hx, ex, lift, ex', ofBytes, this, toVec_bytes])
  case Check m tg =>
    obtain rfl : ev' = _ := gv
    obtain ⟨x, ex, hx⟩ := WP.spec_imp_exists (check_spec o.now.engine.secret m.deref tg.deref)
    rw [r.base.secret, show bytesV _ = _ from bv_deref m, show bytesV _ = _ from bv_deref tg] at hx
    simp only [engine.coins, val_ok, perform, pure_def, drive_pure, run_pure, eval_map, eval_coin]
    refine Lift.map_left (lift_all fun c b hb => ?_)
    obtain rfl : b = _ := by simpa using hb
    refine ⟨rfl, w, e0, ⟨rfl, rfl⟩, ?_, keep _ h⟩
    exact inn _ _ _ _ rfl (by simp [e0, engine.perform, hx, ex])
  case Validate ref pk =>
    obtain ⟨x, ex, rel⟩ := ρ.validate pk.deref ref.deref
    simp only [engine.coins, val_ok, perform, pure_def, drive_bind, drive_call, drive_pure, run_bind, run_pure, eval_map,
      eval_coin, Whole.free, Scheme.clients, hM.hon, eval_bind, eval_pure, bind_pure_map, PMF.map_comp]
    refine Lift.map_iff (lift_all fun c b hb => ?_)
    have := rel b (by simpa [bv_deref] using hb)
    obtain ⟨lk, b⟩ := b
    rcases x with k | x <;> cases this
    · obtain ⟨s, es, rfl⟩ := gv k ex
      refine ⟨rfl, { w with refs := bytesV ref.val :: w.refs }, { e0 with
        key := some k, error := match s with | .Ok _ => o.now.engine.error | .Err x => x }, ⟨rfl, rfl⟩, ?_,
        loaded k _ _ _ _ _ _ fits rfl ‹_› rfl (h.move rfl rfl h.wallets h.headers (congrArg _ h.refs)
          (by simp [h.loads]) h.starts (fun _ _ => snoc_get) (fun _ _ _ => rfl) (by simp))⟩
      exact inn _ _ _ _ (by simp [gained, ex, val_ok, okOf]) (by
        cases s <;> simp [e0, engine.perform, engine.validate, engine.failed, r.base.suite, ex, es, val_ok, okOf, failed, ofBytes, toVec_bytes])
    · refine ⟨rfl, w, { e0 with error := x }, ⟨rfl, rfl⟩, ?_, unl x _ _ _ rfl rfl (h.move rfl rfl h.wallets h.headers h.refs
          (by simp [h.loads]) h.starts (fun _ _ => snoc_get) (fun _ _ _ => rfl) fun _ => .inl)⟩
      exact inn _ _ _ _ (by simp [gained, ex, val_ok, okOf]) (by simp [e0, engine.perform, engine.validate, engine.failed, r.base.suite, ex, failed, ex, val_ok, okOf])
  case Load ref pk =>
    obtain ⟨x, ex, rel⟩ := ρ.stored pk.deref ref.deref
    simp only [engine.coins, val_ok, perform, pure_def, drive_bind, drive_call, drive_pure, run_bind, run_pure, eval_map,
      eval_coin, Whole.free, hM.hon, eval_bind, eval_pure, bind_pure_map, PMF.map_comp]
    refine Lift.map_iff (lift_all fun c b hb => ?_)
    have := rel b (by simpa [bv_deref] using hb)
    obtain ⟨lk, b⟩ := b
    rcases x with k | x <;> cases this
    · refine ⟨rfl, { w with refs := bytesV ref.val :: w.refs }, { e0 with
        key := some k, error := o.now.engine.error }, ⟨rfl, rfl⟩, ?_,
        loaded k _ _ _ _ _ _ fits rfl ‹_› rfl (h.move rfl rfl h.wallets h.headers (congrArg _ h.refs)
          (by simp [h.loads]) h.starts (fun _ _ => snoc_get) (fun _ _ _ => rfl) (by simp))⟩
      exact inn _ _ _ _ (by simp [gained, ex, val_ok, okOf]) (by simp [e0, engine.perform, engine.load, r.base.suite, ex, ex, val_ok, okOf])
    · refine ⟨rfl, w, { e0 with error := x }, ⟨rfl, rfl⟩, ?_, unl x _ _ _ rfl rfl (h.move rfl rfl h.wallets h.headers h.refs
          (by simp [h.loads]) h.starts (fun _ _ => snoc_get) (fun _ _ _ => rfl) fun _ => .inl)⟩
      exact inn _ _ _ _ (by simp [gained, ex, val_ok, okOf]) (by simp [e0, engine.perform, engine.load, engine.failed, r.base.suite, ex, failed, ex, val_ok, okOf])
  case Blind xs tag =>
    have nf : ¬ fault.isSome := fun x => fl ⟨x, rfl⟩
    have kr := r.key
    unfold KeyRel at kr
    obtain ⟨p, en, ns, rq, hp, lt⟩ := fits
    rcases ek : o.now.engine.key with _ | k <;> rcases yk : y.key with _ | i <;> rw [ek, yk] at kr <;> cases kr
    · simp only [if_neg nf, engine.coins, ek, val_ok, perform, yk, pure_def, drive_pure, run_pure, eval_map, eval_coin]
      refine Lift.map_left (lift_all fun c b hb => ?_)
      obtain rfl : b = _ := by simpa using hb
      refine ⟨rfl, w, { e0 with error := .InvalidKey }, ⟨rfl, rfl⟩, ?_, keep .InvalidKey h⟩
      exact inn _ _ _ _ (by simp [gained, ek]) (by simp [e0, engine.perform, engine.blind, lift, engine.failed, ek, failed, ek]; exact ee _ _)
    obtain ⟨c, tk, ck⟩ := ‹∃ c, _›
    obtain ⟨m, em, cp⟩ := ρ.blind k c xs tag.deref ck
    rw [bv_deref] at cp
    simp only [if_neg nf, engine.coins, ek, em, bind_tc_ok, val_ok, perform, yk, pure_def, drive_bind, drive_call, drive_pure, run_bind,
      run_pure, eval_map, eval_coin, Whole.free, Scheme.clients, tk, hM.hon, eval_bind, eval_pure, bind_pure_map,
      PMF.map_comp]
    refine Lift.map_iff (cp.lift.mono ?_ le_rfl)
    rintro cs ⟨lk, b⟩ ⟨x, ex, rel⟩
    have mv := fun s => h.move (t' := { t with sessions := t.sessions ++ [s] }) (l' := y.opened ++ [g.starts])
      (w' := w) (g' := { g with starts := g.starts + 1 }) rfl rfl h.wallets h.headers h.refs h.loads (by simp [h.starts])
      (fun _ _ e => e) (fun j hj _ => List.getElem?_append_left hj) (by
        simp only [List.mem_append, List.mem_singleton]; rintro j (a | rfl); exacts [.inl a, .inr h.starts.ge])
    rw [hp] at room
    have kr : Option.Rel (fun k i => ∃ c, t.keys[i]? = some (some c) ∧ ρ.ck k c) o.now.engine.key (some i) :=
      ek ▸ .some ⟨c, tk, ck⟩
    rcases x with ⟨q, s⟩ | x <;> cases rel
    · rename_i b hb
      obtain ⟨s', es, vs⟩ := WP.spec_imp_exists (alloc.vec.Vec.push_spec o.now.engine.states s (by
        simp only [Shape.room] at room; scalar_tac))
      refine ⟨rfl, w, { e0 with states := s' }, ⟨rfl, rfl⟩, ?_, { r.base with }, kr, ?_, _, mv _, fun _ _ => .inr ⟨⟨?_, ?_, ?_⟩, fun _ h => h⟩⟩
      · exact inn _ _ _ _ (by simp [gained, ek, ofBytes, ← hb.1, toVec_bytes]) (by simp [e0, engine.perform, engine.blind, lift, ek, ex, es, ek, ofBytes, ← hb.1, toVec_bytes]; exact ee _ _)
      · simp only [hp, after, Shape.room] at room ⊢; simp [vs] at room ⊢; omega
      · show List.Forall₂ _ (s'.val.drop _) (y.opened ++ [g.starts])
        rw [vs, List.drop_append_of_le_length r.sess.2.2]
        exact List.rel_append (r.sess.mono (t' := { t with sessions := t.sessions ++ [_] })
          fun j hj => List.getElem?_append_left (r.sess.lt j hj)).1
          (.cons ⟨k, ek, _, _, by simp [h.starts]; rfl, hb.2⟩ .nil)
      · exact List.nodup_append.2 ⟨r.sess.2.1, by simp, fun j hj _ e => by
          rw [List.mem_singleton.1 e, h.starts]; exact (r.sess.lt j hj).ne⟩
      · have := r.sess.2.2; simp [e0, vs] at this ⊢; omega
    · refine ⟨rfl, w, { e0 with error := x }, ⟨rfl, rfl⟩, ?_, { r.base with }, kr, ?_, _, mv _, ?_⟩
      · exact inn _ _ _ _ (by simp [gained, ek, ofBytes]) (by simp [e0, engine.perform, engine.blind, lift, engine.failed, ek, ex, failed, ek, ofBytes]; exact ee _ _)
      · exact (hp ▸ room).trans (room_le _)
      · show Post (step y.cfg y.mem y.pos failed) _
        rw [hp]; exact (blind_failed _ _ _ _ _ _ _).mono fun _ => .inl
  case Finalize resp =>
    obtain ⟨fa, nd, nx⟩ := r.sess
    rcases op : y.opened with _ | ⟨j, tl⟩ <;> rw [op] at fa nd
    · have : o.now.engine.states.length ≤ o.now.engine.next.val := by simpa using fa
      simp only [engine.coins, val_ok, perform, op, pure_def, drive_pure, run_pure, eval_map, eval_coin]
      refine Lift.map_left (lift_all fun c b hb => ?_)
      obtain rfl : b = _ := by simpa using hb
      refine ⟨rfl, w, { e0 with error := .Verify }, ⟨rfl, rfl⟩, inn _ _ _ _ rfl ?_, keep .Verify h⟩
      simp only [e0, engine.perform, engine.finalize]
      rw [if_pos (by scalar_tac)]; rfl
    have lt : o.now.engine.next.val < o.now.engine.states.length := by
      have := fa.length_eq; simp at this ⊢; omega
    rw [List.drop_eq_getElem_cons lt] at fa
    obtain ⟨⟨k, ek, ac, st, tj, rs⟩, fa⟩ := List.forall₂_cons.1 fa
    obtain ⟨x, s', ex, rel⟩ := ρ.finalize k _ st resp.deref rs
    obtain ⟨i, ei, hi⟩ := WP.spec_imp_exists (Usize.add_spec (x := o.now.engine.next) (y := 1#usize) (by scalar_tac))
    obtain ⟨⟨s0, back⟩, em, rfl, rfl⟩ := WP.spec_imp_exists
      (alloc.vec.Vec.index_mut_usize_spec o.now.engine.states o.now.engine.next lt)
    simp only [engine.coins, val_ok, perform, op, pure_def, drive_bind, drive_call, drive_pure, run_bind, run_pure, eval_map,
      eval_coin, Whole.free, Scheme.clients, tj, top_le_iff, ENat.natCast_ne_top, if_false, hM.hon, eval_bind, eval_pure,
      bind_pure_map, PMF.map_comp]
    refine Lift.map_iff (lift_all fun c b hb => ?_)
    have eo := rel b (by simpa [bv_deref] using hb)
    have mem := Option.mem_def.1 ek
    refine ⟨rfl, w, { e0 with
        states := o.now.engine.states.set o.now.engine.next s', next := i,
        error := match x with | .Ok _ => o.now.engine.error | .Err x => x }, ⟨rfl, rfl⟩, inn _ _ _ _ rfl ?_,
      { r.base with }, r.key, by simpa using room.trans (room_le _), y.opened, h.move rfl rfl h.wallets h.headers h.refs h.loads
        (by simp [h.starts]) (fun _ _ e => e) (fun j' _ nj => List.getElem?_set_ne fun e => nj (by simp [op, e]))
        fun _ => .inl, fun _ _ => .inr ⟨⟨?_, nd.of_cons, by simp [e0] at lt hi ⊢; omega⟩, fun _ h => by simp [op, show _ ∈ tl from h]⟩⟩
    · simp only [e0, engine.perform, engine.finalize]
      rw [if_neg (by scalar_tac)]
      cases x <;> simp [ei, mem, em, ex, ← eo, okOf, toOutputs_bytes, engine.failed, failed]
    · have : (o.now.engine.states.set o.now.engine.next s').val.drop i.val =
          o.now.engine.states.val.drop i.val := by
        simp [hi, List.drop_set_of_lt]
      show List.Forall₂ _ (List.drop _ _) tl
      rw [this]
      exact (Sess.mono (ρ := ρ) (t := t) (e := { e0 with next := i }) (y := { y with opened := tl })
        (t' := { t with sessions := t.sessions.set j _ }) ⟨by simpa [hi] using fa, nd.of_cons, by simp [e0] at lt hi ⊢; omega⟩
        fun j' m => List.getElem?_set_ne fun e => (List.nodup_cons.1 nd).1 (by rw [e]; exact m)).1
  all_goals
    obtain rfl : ev' = ev := gv
    simp only [engine.coins, val_ok, perform, pure_def, drive_pure, run_pure, eval_pure]
    exact Lift.pure ⟨rfl, w, o.now.engine, ⟨rfl, by simp [ha, asks]⟩, rfl, same (by simp [ha, asks]) ▸ keep _ h⟩

omit [Hashing 𝒪] in
theorem made_eq (k cfg key) : ∃ m, memory = .ok m ∧ made I code k cfg key =
    (admitted code k cfg).map fun c => ⟨c, m, .Idle, 0#u64, ⟨code, key, none, .new _, 0#usize, false, .Fault⟩⟩ := by
  refine ⟨_, rfl, ?_⟩
  simp only [made, admitted, engine.new, lift, bind_tc_ok, val_bind, memory]
  rcases val (kind.kind cfg.kind.value) with _ | _ | x
  · rfl
  · simp [val_ok]
  simp only [Option.bind_some, Option.join_some, val_bind, val_ok]
  by_cases e : UScalar.cast .U8 cfg.kind.value = code
  · subst e
    rcases val (accept.config_ok _) with _ | _ | _ <;> simp [val_ok, val_bind]
  · rcases val (accept.config_ok _) with _ | _ | _ <;> simp [val_ok, val_bind, e]

omit [Hashing 𝒪] in
theorem admitted_some {k cfg c} (h : admitted code k cfg = some c) :
    val (accept.config_ok c) = some true ∧ kindV c.kind = k ∧ c.sealed = cfg.sealed ∧ c.failures = cfg.failures := by
  obtain ⟨x, -, h⟩ := Option.bind_eq_some_iff.1 h
  split at h <;> cases h
  exact ⟨by simp_all, by simp_all, rfl, rfl⟩

variable {mac : Tok.Bytes → Tok.Bytes → Comp Q R Tok.Bytes} {short : Tok.Bytes → Comp Q R (Option Tok.Bytes)}

omit [Hashing 𝒪] in
theorem given (hs : Shortens I code short H) (hm : ∀ k m, (mac k m).eval H = PMF.pure (macWith 𝒪 k m)) (key ev a) :
    ∀ ev' ∈ ((supply mac short key ev (some (redact a))).eval H).support, Given 𝒪 I code key ev ev' a := by
  intro ev' h
  cases a
  case Swap => simp only [redact] at h; split at h <;> simpa [supply, Given] using h
  case Validate ref pk =>
    intro k e
    obtain ⟨y, a, b⟩ := hs _ _ k e
    rw [bv_deref] at b
    exact ⟨y, a, by simpa [supply, redact, b, PMF.pure_map] using h⟩
  all_goals simpa [supply, redact, Given, hm, PMF.pure_map] using h

theorem query (hM : M.Fixed H) (hs : Shortens I code short H)
    (hm : ∀ k m, (mac k m).eval H = PMF.pure (macWith 𝒪 k m)) (secret k b) (q : Timed) (w s u) (h : Rel ρ w s) :
    Lift (fun o o' => o.1.1 = o'.1.1 ∧ Rel ρ o.1.2 o'.1.2 ∧ o.2 = o'.2) 0
      ((hon (shipped I code secret k b q w) : M.Prog (q.Ans Leak × _)).run M.step u)
      ((through (shim code secret mac short k) (inner S k b) q s).run M.step u) := by
  obtain ⟨v, g, t⟩ := s
  rw [hM.hon]
  have miss : ∀ {n : ℕ}, w.objs[n]? = none → g.objs[n]? = none := fun e => by
    have := h.len; simp at e this ⊢; omega
  obtain ⟨⟨cfg, j⟩ | ⟨n, op, field, origin, now⟩ | ⟨n, ev, fault⟩ | j | ⟨j, j'⟩, clock⟩ := q
  · simp only [shipped, shim, through]
    obtain ⟨mem, m, e⟩ := made_eq (code := code) k cfg (secret cfg j)
    rw [e]
    rcases e : admitted code k cfg with _ | c
    · simp only [Option.map_none, Option.elim, pure_def, drive_pure, map_pure, run_map, run_pure, eval_pure, PMF.pure_map]
      exact Lift.pure ⟨rfl, h, rfl⟩
    obtain ⟨a, kd, -⟩ := admitted_some e
    simp only [Option.map_some, Option.elim, drive_map, drive_call, through, tokenClients, a, m, val_ok, kd, if_true, pure_def, drive_pure, map_pure,
      run_map, run_pure, eval_pure, PMF.pure_map]
    refine Lift.pure ⟨rfl, { h with len := by simp [h.len], obj := ?_, apart := ?_ }, rfl⟩
    · intro m o x' y _ a b c'
      refine ⟨?_, by simp⟩
      have l := h.len
      dsimp only at l a b c'
      by_cases lt : m < v.length
      · rw [List.getElem?_append_left (by omega)] at a b c'
        exact (h.obj m o x' y (by simp) a b c').1
      · have lo := (List.getElem?_eq_some_iff.1 a).1
        obtain rfl : m = v.length := by simp at lo; omega
        rw [List.getElem?_append_right (by omega)] at a b c'
        simp only [l.1, l.2, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at a b c'
        subst a b c'
        exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, _, rfl⟩, rfl, by simp, .none, by simp [Sess]⟩
    · intro m m' y y' i _ _ a b d c'
      have old : ∀ (m : ℕ) (y : Obj), (g.objs ++ [(⟨c, mem, mem, .Idle, none, j, none, []⟩ : Obj)])[m]? = some y → i ∈ y.opened →
          g.objs[m]? = some y := fun m y a c => by
        by_cases lt : m < g.objs.length
        · rwa [List.getElem?_append_left lt] at a
        · rw [List.getElem?_append_right (by omega)] at a
          obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? a); cases c
      exact h.apart m m' y y' i (by simp) (by simp) (old _ _ a d) (old _ _ b c') d c'
  · simp only [shipped, shim, drive_map, drive_call, through, tokenClients, pure_def, drive_pure, map_pure, run_map, run_pure,
      eval_pure, PMF.pure_map]
    refine Lift.pure ?_
    rcases e : w.objs[n]? with _ | o
    · simp only [miss e]; exact ⟨trivial, h, trivial⟩
    obtain ⟨z, y, hz, hy, r, h'⟩ := h.take e
    simp only [show g.objs[n]? = some y from hy]
    let o' : Object K St := { o with now := { o.now with
      began := now, engine := { o.now.engine with states := .new _, next := 0#usize, drawn := false } } }
    have go := fun v z h' hz bg bs => enter_rel (ρ := ρ) (t := t) (w := w) (v := v) (g := g) (n := n) (l := y.opened) h' (o := o)
      (o' := o') (z := z) (y := { y with opened := [] }) bs rfl rfl hz r.key (start y.cfg y.mem op field origin now) bg (start_good _ _ _ _ _ _)
      (by simp [o']) (fun _ _ => .inr ⟨by simp [Sess, o'], by simp⟩) o.now.at
    have be : engine.begin o.now op field origin now = start y.cfg y.mem op field origin now >>= fun x =>
        engine.enter { o'.now with memory := x.2, «at» := o.now.at } x.1.1 x.1.2 := by
      rw [r.base.cfg, r.base.mem]; simp only [engine.begin, engine.clear, bind_tc_ok]; rfl
    have one := go (v.modify n ({ · with began := now, drawn := false })) { z with began := now, drawn := false } (h'.note _)
      (by simp [show v[n]? = some z from hz]) (fun _ => ⟨rfl, rfl⟩) { r.base with }
    rw [be]
    refine ⟨one.1, ?_, trivial⟩
    split
    · exact one.2
    · rename_i c
      have c := Option.not_isSome_iff_eq_none.1 c
      have e1 : val (start y.cfg y.mem op field origin now) = none := by
        revert c; simp only [World.enter]; split <;> simp_all
      exact (go v z h' hz (by simp [e1]) { r.base with }).2
  · simp only [shipped]
    rcases e : w.objs[n]? with _ | o
    · have : v[n]? = none := by have := h.len; simp at e this ⊢; omega
      simp only [shim, through, this]
      simp [PMF.pure_map]
      exact Lift.pure ⟨rfl, h, rfl⟩
    obtain ⟨z, y, hz, hy, r, h'⟩ := h.take e
    have sh : shim (M := M) (Leak := Leak) code secret mac short k (.step n ev fault, clock) v =
        alone (hon (supply mac short z.key ev z.last)) >>= fun ev' =>
          call (RG := UQ.Ans Leak) (.step n ev' fault) >>= rest v n z.began clock (z.drawn || asks z.last) := by
      simp only [shim, show v[n]? = some z from hz]; rfl
    simp only [through, sh, drive_bind, drive_alone, run_map, run_bind, hM.hon, PMF.map_bind, PMF.bind_map, PMF.map_comp]
    refine Lift.bind_right fun ev' hev => ?_
    rcases ha : o.todo with _ | a
    · simp only [Function.comp_apply, drive_call, through, tokenClients, show g.objs[n]? = some y from hy, r.todo, ha]
      simp [saw, rest, PMF.pure_map]
      exact Lift.pure ⟨rfl, h, rfl⟩
    rw [(r.last a ha).1] at hev
    simp only [Function.comp_apply, drive_call, through, tokenClients, show g.objs[n]? = some y from hy, r.todo, ha,
      drive_map, run_map, eval_map, PMF.map_comp, PMF.bind_map, PMF.map_bind]
    rw [← bind_pure_map]
    refine Lift.bind0 (performed hM ev ev' fault clock u (given hs hm _ _ _ _ hev) r h' ha) ?_
    rintro _ - ⟨⟨⟨lk, ev', g', y'⟩, t'⟩, _⟩ ⟨rfl, w', e', ow, rfl, m⟩
    refine Lift.map_right ?_
    simp only [Function.comp_apply]
    rw [← PMF.bind_pure (Comp.run ..)]
    refine Lift.bind_right fun x hx => Lift.pure ?_
    have ed : (z.drawn || asks z.last) = e'.drawn := by
      rw [ow.2, (r.last a ha).1, (r.last a ha).2.1.2, ha]
      cases a <;> first | rfl | (simp only [redact]; split <;> rfl)
    rw [ed] at hx
    have := after_mid hz (r.last a ha).2.1.1 (ow.1 ▸ (List.getElem?_eq_some_iff.1 e).1) m x hx
    exact this
  · simp only [shipped, shim, drive_map, drive_call, through, tokenClients, pure_def, drive_pure, map_pure, run_map, run_pure,
      eval_pure, PMF.pure_map]
    exact Lift.pure ⟨by rw [h.headers], { h with headers := by simp [h.headers] }, rfl⟩
  · simp only [shipped, shim, drive_map, drive_call, through, tokenClients, pure_def, drive_pure, map_pure, run_map, run_pure,
      eval_pure, PMF.pure_map, h.headers, h.refs]
    refine Lift.pure ?_
    rcases g.headers[j]?.join with _ | a <;> rcases g.headers[j']?.join with _ | a' <;> try exact ⟨rfl, h, rfl⟩
    by_cases c : j ≠ j' ∧ Alike g.refs a a' <;> dsimp only
    · rw [if_pos (h.refs ▸ c :), if_pos c]; exact ⟨rfl, { h with headers := rfl, refs := rfl }, rfl⟩
    · rw [if_neg (h.refs ▸ c :), if_neg c]; exact ⟨rfl, h, rfl⟩

theorem drives (hM : M.Fixed H) (secret) : Drives I code S secret mac short 𝒪 H M := by
  rintro ⟨ρ⟩ hs hm k b A
  simp only [serve_eq_drive, drive_map, drive_wrap, run_map', PMF.map_comp]
  exact Lift.eq_of (run_lift_of (Ψ := fun o o' => o.1 = o'.1) fun u => (drive_lift (Rel ρ) (query hM hs hm secret k b) A (s := {}) (s' := ([], {}, {}))
    ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, by simp, by simp⟩ u).mono (fun _ _ x => x.1) le_rfl) fun _ _ x => x

end Sylvanite.Impl.Tok.Engine
