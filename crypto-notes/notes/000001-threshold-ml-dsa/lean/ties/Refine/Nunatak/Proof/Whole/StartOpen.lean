import Refine.Nunatak.Proof.Whole.StartBase
/-! # Round 0: begin and join -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (Plan Request Sid B32 PairKey RState)
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch
open Refine.Nunatak.Code (Honest after Alive said Sim)
open nunatak (Abort)

variable {Y : Scene} {p : Party} {x : nunatak.party.Party} {B : Books} {n : ℕ} {s : Code.State} {u : U}
/-- The laws of a call under the plan of rq. -/
theorem Scene.laws (Y : Scene) {rq : Request} (ok : rq.plan.Ok) (κ) (k : PairKey) : letI := Y.C.batch Y.tr Y.T rq.plan κ
    Seeded (b32Bytes k) (fun s => (Y.C.Fw k s).1) ∧ CoinWords ∧ Engine.Answers Y.tr rq.plan Y.T.1 := by
  letI := Y.C.batch Y.tr Y.T rq.plan κ
  have h := (Y.C.serves Y.tr Y.T κ ⟨0, rq, 0, 0, _, _, 0⟩ k k ok rfl rfl).1
  exact ⟨h.seeds.1, h.seeds.2.2, h.oracles⟩
theorem ok_eq {α : Type} {f : Result α} {a} {P : α → Prop} (e : f = ok a) (h : f ⦃ r => P r ⦄) : P a := by
  rw [e] at h; exact (WP.spec_ok _).1 h
/-- The name of a request and a signer's tag on it. -/
theorem tag_eq (P : Parts) {rq : Request} (ok' : rq.plan.Ok) {m} (e : m = rq.plan) {κ} {y : Slice U8} {sid key tag} (i : Signer) {k : PairKey}
    (hy : bytes y.val = requestBytes Y.tr rq) (hk : bytes key.val = b32Bytes k)
    (a : @nunatak.hash.sid (Y.C.batch Y.tr Y.T m κ) y = ok sid)
    (b : @nunatak.engine.request_tag (Y.C.batch Y.tr Y.T m κ) key sid (decide (i = 0)) = ok tag) :
    bytes tag.val = b32Bytes ((Y.C.Fw k (Y.name' rq)).1.requestTag i) := by
  subst e
  letI := Y.C.batch Y.tr Y.T rq.plan κ
  obtain ⟨seeded, -, ans⟩ := Y.laws ok' κ k
  exact (ok_eq b (P.dealt.2.1.tag key sid _ _ i (ok_eq a (ans.sid y _ _ hy) :) (hk ▸ seeded)) :)

/-! ## A move that draws fresh bytes -/

abbrev Rel (Y : Scene) (k : ℕ) {α : Type} (r : α × Code.State) (r' : (α × Books) × U) : Prop := r.1 = r'.1.1 ∧ Joint Y k r.2 r'.1.2 r'.2
abbrev Gone {α : Type} (r' : (α × Books) × U) : Prop := Lost r'.1.2 r'.2
abbrev drawing (Y : Scene) (p len B) (prog : Act Bytes) (u : U) :=
  (shown <$> play Y.c (Y.K.a, image Y.K.a.2 Y.K.s) p len B prog >>= spare B).serve Y.host u
theorem drawing_eq {len} (prog) : drawing Y p len B prog u = (play Y.c (Y.K.a, image Y.K.a.2 Y.K.s) p len B prog).serve Y.host u >>=
    fun r => (spare B (shown r.1)).serve Y.host r.2 := by
  unfold drawing; rw [bind_map_left, serve_seq]
theorem spare_same (r) (u : U) : (spare B (r, B) : Above (Code.Said Bytes × Books)).serve Y.host u =
    sample (unif B32) >>= fun _ => pure ((r, B), u) := by
  unfold spare; rw [if_pos rfl]; rfl
theorem sim_idle {len k} {prog} {f : B32 → Code.Said Bytes × Code.State} (h : ¬ (len < 2 ^ 30 ∧ Alive Y.K ∧ Honest Y.c p))
    (e : ∀ a, f a = (none, s)) (J : Joint Y k s B u) :
    Sim (Rel Y k) Gone (sample (unif B32) >>= fun a => pure (f a)) (drawing Y p len B prog u) := by
  rw [drawing_eq, serve_play, if_neg h, pure_bind]
  show Sim _ _ _ ((spare B (none, B)).serve Y.host u)
  rw [spare_same]
  exact .draw _ fun a => .ret (by rw [e]; exact ⟨rfl, J⟩)
theorem sim_refused {len k} {prog} {f : B32 → Code.Said Bytes × Code.State} {e s'} (h : len < 2 ^ 30 ∧ Alive Y.K ∧ Honest Y.c p)
    (run : semA Y prog B u = pure ((.error (some e), B), u)) (hf : ∀ a, f a = (some (.error e), s')) (J : Joint Y k s' B u) :
    Sim (Rel Y k) Gone (sample (unif B32) >>= fun a => pure (f a)) (drawing Y p len B prog u) := by
  rw [drawing_eq, serve_play, if_pos h, run, map_pure, pure_bind]
  show Sim _ _ _ ((spare B (some (Except.error e), B)).serve Y.host u)
  rw [spare_same]
  exact .draw _ fun a => .ret (by rw [hf]; exact ⟨rfl, J⟩)
theorem sim_drawn {len k} {prog} {f : B32 → Code.Said Bytes × Code.State} {v : B32 → Bytes} {B' : B32 → Books} {G : B32 → U}
    (h : len < 2 ^ 30 ∧ Alive Y.K ∧ Honest Y.c p)
    (run : semA Y prog B u = sample (unif B32) >>= fun a => pure ((.ok (v a), B' a), G a)) (more : ∀ a, (B' a).runs ≠ B.runs)
    (J : ∀ a, ¬ Off (G a) → (f a).1 = some (.ok (v a)) ∧ Joint Y k (f a).2 (B' a) (G a)) :
    Sim (Rel Y k) Gone (sample (unif B32) >>= fun a => pure (f a)) (drawing Y p len B prog u) := by
  rw [drawing_eq, serve_play, if_pos h, run]
  refine .draw _ fun a => ?_
  show Sim _ _ _ ((spare B (some (Except.ok (v a)), B' a)).serve Y.host (G a))
  unfold spare; rw [if_neg (more a)]
  exact sim_pure (a := f a) (b := ((some (.ok (v a)), B' a), G a)) (J a)
theorem number_iff (T : Tracks Y.C.O Y.K p x B.notes u.1.2.proto) {a : Usize} : a = x.number ↔ a.val = p :=
  ⟨fun e => e ▸ T.1.number, fun e => UScalar.eq_of_val_eq (e.trans T.1.number.symm)⟩
theorem waits_new {q me m a o sd g} : Waits (⟨q, me, m, a, o, sd, g, fresh, false, none⟩ : ERun) := ⟨rfl, rfl, rfl⟩
theorem last_run {α : Type} {l : List α} {a : α} {k : ℕ} (e : k = l.length) : (l ++ [a])[k]? = some a := by simp [e]
theorem isPlan_left {r r' : nunatak.engine.Plan} {p} (h : IsPlan r p) (h' : IsPlan r' p) : r = r' := by
  have v {a b : Usize} (e : a.val = b.val) : a = b := UScalar.eq_of_val_eq e
  have i : Function.Injective fun o : nunatak.engine.OldNonce => (bytes o.sid.val, o.number.val) := fun ⟨a, b⟩ ⟨c, d⟩ e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    rw [show a = c from Std.Array.ext _ _ (bytes_injective e₁), show b = d from UScalar.eq_of_val_eq e₂]
  obtain ⟨⟨a, b, c⟩, d, e, f⟩ := r
  obtain ⟨⟨a', b', c'⟩, d', e', f'⟩ := r'
  rw [show a = a' from v (h.roles.1.trans h'.roles.1.symm), show b = b' from v (h.roles.2.1.trans h'.roles.2.1.symm),
    show c = c' from v (h.roles.2.2.trans h'.roles.2.2.symm), show d = d' from v (h.fresh.trans h'.fresh.symm),
    show e = e' from alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 i (h.old.trans h'.old.symm)),
    show f = f' from alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 (fun _ _ => v) (h.attempts.trans h'.attempts.symm))]
theorem readBegin_eq {r m a y} (i : IsPlan r m) (ok' : m.Ok) (e : y = planBytes m ++ b32Bytes a) : readBegin y = some (r, m, a) :=
  the_eq ⟨i, ok', e⟩ fun ⟨r', m', a'⟩ ⟨i', o', e'⟩ => by
    rw [e, Engine.planBytes_eq, Engine.planBytes_eq] at e'
    obtain ⟨b, c⟩ := Raw.enc_inj (rawOf_fits ok') (rawOf_fits o') e'
    obtain rfl : m = m' := rawOf_inj b
    rw [isPlan_left i i', b32Bytes_inj c]

variable (P : Parts) (W : Words64) (F : Y.Fair)
include P W F
theorem matched_begin (p plan) : Matched Y (.begin p plan) := by
  intro n s B u small J
  have small : n < 2 ^ 20 := by rcases small with h | h; exacts [by omega, nomatch h]
  show Sim (Rel Y (n + 1)) Gone (sample (unif B32) >>= fun a => pure _) (drawing Y p _ B (begin p plan) u)
  rcases J.played p plan.old.val.length with ⟨c, x, hx⟩ | ⟨c, e⟩
  swap
  · exact sim_idle c (fun _ => e ..) J.mono
  have hp := c.2.2
  have T := J.tracks hp hx
  set m := (the (IsPlan plan)).getD noPlan with hm
  letI X := Y.C.batch Y.tr Y.T m (Y.K.pair (m.roles (lacking 0)))
  have call (a : B32) := WP.spec_imp_exists ((J.total hp hx P W small m _).begin plan (seedOf a) default)
  have no {e} (o : ∀ a r x', Opening x plan (seedOf a) default r x' → r = .Err e ∧ x' = x)
      (run : semA Y (begin p plan) B u = pure ((.error (some e), B), u)) := sim_refused (k := n + 1) c run (f := fun a =>
        calls Y.c p plan.old.val.length s (bytes ·.val) fun x => nunatak.party.Party.begin x plan (seedOf a) default) (fun a => by
      obtain ⟨⟨r, x'⟩, run, O⟩ := call a
      obtain ⟨rfl, rfl⟩ := o a r x' O
      exact J.calls_eq (g := fun x => nunatak.party.Party.begin x plan (seedOf a) default) hp hx c.1 run) (J.still hp hx)
  by_cases w : InWork x
  · exact no (fun _ _ _ O => by simpa only [Opening, if_pos w] using O) (semA_bind_error _ _ _ _ (J.idle_work hp hx w))
  have go : semA Y (begin p plan) B u = semA Y (do
    let some m := the fun m => IsPlan plan m ∧ m.Ok | refuse .Malformed
    if plan.roles.first.val ≠ p then refuse .Order
    holdsOld p plan
    let n₁ ← given (← asks (.pass (.start m) rfl))
    enter p (some (.begun (← newRun) plan m n₁))
    pure (planBytes m ++ b32Bytes n₁) : Act Bytes) B u := semA_bind_ok _ _ _ _ (J.idle_free hp hx w)
  by_cases v : PlanOk plan
  swap
  · refine no (fun _ _ _ O => by simpa only [Opening, if_neg w, if_pos v] using O) (go.trans ?_)
    rw [the_none fun a y => v ⟨a, y⟩]; rfl
  obtain ⟨m', i, ok'⟩ := id v
  obtain rfl : m' = m := by rw [hm, the_plan i]; rfl
  rw [the_eq (a := m) ⟨i, ok'⟩ fun _ y => isPlan_inj y.1 i] at go
  by_cases role : plan.roles.first = x.number
  swap
  · refine no (fun _ _ _ O => by simpa only [Opening, if_neg w, if_neg (not_not.2 v), if_pos role] using O) (go.trans ?_)
    dsimp only; rw [if_pos fun y => role ((number_iff T).2 y)]; rfl
  have me : m.roles 1 = p := Fin.ext (i.roles.2.1.symm.trans ((number_iff T).1 role))
  dsimp only at go
  rw [if_neg (not_not.2 ((number_iff T).1 role))] at go
  cases old : olds x plan with
  | error e =>
    refine no (fun _ _ _ O => by simpa only [Opening, if_neg w, if_neg (not_not.2 v), if_neg (not_not.2 role), old] using O)
      (go.trans ?_)
    exact semA_bind_error _ _ _ _ (J.holdsOld_error hp hx old)
  | ok l =>
  have tk := J.takes hp hx old i ok'
  obtain ⟨G, run, post⟩ := host_start Y u (m := m) (honest_at.1 (me ▸ hp)) (me ▸ tk)
  refine sim_drawn c (v := fun a => planBytes m ++ b32Bytes a) (G := G)
    (B' := fun a => Books.enter { B with runs := B.runs + 1 } p (some (.begun B.runs plan m a))) (go.trans ?_)
    (fun _ => Nat.succ_ne_self _) fun a live => ?_
  · erw [semA_bind_ok _ _ _ _ (J.holdsOld_ok hp hx old), semA_bind, semA_asks, run]; rfl
  obtain ⟨⟨r, x'⟩, run, O⟩ := call a
  simp only [Opening, if_neg w, if_neg (not_not.2 v), if_neg (not_not.2 role), old] at O
  obtain ⟨n1, y, h₁, rfl, ⟨m', i', -, h₂⟩, rfl⟩ := O
  obtain rfl := isPlan_inj i' i
  have d : m.roles 2 ≠ p := fun e => absurd (m.roles.injective (e.trans me.symm)) (by decide)
  have h₃ : bytes n1.val = b32Bytes a := by
    have := ok_eq h₁ (Y.C.fresh ..)
    rw [i.roles.2.2] at this
    exact this.trans ((if_pos ((J.pair hp hx F d).trans (F.1 _).symm)).trans (bytes_seedOf a))
  erw [J.calls_eq (g := fun x => nunatak.party.Party.begin x plan (seedOf a) default) hp hx c.1 run]
  obtain ⟨-, see, new⟩ := post a
  refine ⟨by simp only [said, h₂, h₃], ?_⟩
  have Z := push_runs (l := []) J.ground J.runs.1 (r := ⟨m.roles 1, 0, m, a, none, none, u.1.1.gOf (m.roles 1) m, fresh, false, none⟩)
    waits_new ⟨rfl, me ▸ hp⟩ (me ▸ tk) rfl (new live) nofun (by rw [List.append_nil]; exact J.runs.1.names)
  have o := opens_push (z := u.1.1) (p := p) (r := ⟨m.roles 1, 0, m, a, none, none, u.1.1.gOf (m.roles 1) m, fresh, false, none⟩)
    me waits_new []
  simp only [List.append_nil] at Z o
  exact J.enters hp hx o Z see rfl (by simp [J.runs.2])
    ⟨rfl, i, h₃, _, last_run J.runs.2, me, rfl, rfl, rfl, rfl, rfl, waits_new⟩ (.begin (Y.signs ..) (J.reached p x hx) run)
theorem matched_join (p roles y) : Matched Y (.join p roles y) := by
  intro n s B u small J
  have small : n < 2 ^ 20 := by rcases small with h | h; exacts [by omega, nomatch h]
  show Sim (Rel Y (n + 1)) Gone (sample (unif B32) >>= fun a => pure _) (drawing Y p _ B (join p roles (bytes y.val)) u)
  rcases J.played p y.val.length with ⟨c, x, hx⟩ | ⟨c, e⟩
  swap
  · exact sim_idle c (fun _ => e ..) J.mono
  have hp := c.2.2
  have T := J.tracks hp hx
  set m := (readBegin (bytes y.val)).elim noPlan (·.2.1) with hm
  letI X := Y.C.batch Y.tr Y.T m (Y.K.pair (m.roles (lacking 1)))
  have call (a : B32) := WP.spec_imp_exists ((J.total hp hx P W small m _).join roles y (seedOf a) default c.1)
  have no {e} (o : ∀ a r x', Joining x roles y (seedOf a) default r x' → r = .Err e ∧ x' = x)
      (run : semA Y (join p roles (bytes y.val)) B u = pure ((.error (some e), B), u)) := sim_refused (k := n + 1) c run (f := fun a =>
        calls Y.c p y.val.length s (bytes ·.val) fun x => nunatak.party.Party.join x roles y (seedOf a) default) (fun a => by
      obtain ⟨⟨r, x'⟩, run, O⟩ := call a
      obtain ⟨rfl, rfl⟩ := o a r x' O
      exact J.calls_eq (g := fun x => nunatak.party.Party.join x roles y (seedOf a) default) hp hx c.1 run) (J.still hp hx)
  by_cases w : InWork x
  · exact no (fun _ _ _ O => by simpa only [Joining, if_pos w] using O) (semA_bind_error _ _ _ _ (J.idle_work hp hx w))
  have go : semA Y (join p roles (bytes y.val)) B u = semA Y (do
    let some (plan, m, n₁) := readBegin (bytes y.val) | refuse .Malformed
    if plan.roles ≠ roles ∨ plan.roles.second.val ≠ p then refuse .Order
    holdsOld p plan
    let (n₂, tag) ← given (← asks (.pass (.join m n₁) rfl))
    enter p (some (.joined (← newRun) plan ⟨m, n₁, n₂⟩))
    pure (b32Bytes n₂ ++ b32Bytes tag) : Act Bytes) B u := semA_bind_ok _ _ _ _ (J.idle_free hp hx w)
  by_cases v : ∃ z : nunatak.engine.Plan × Std.Array U8 32#usize, IsBegin z.1 (bytes z.2.val) (bytes y.val)
  swap
  · refine no (fun _ _ _ O => by simpa only [Joining, if_neg w, dif_neg v] using O) (go.trans ?_)
    rw [show readBegin (bytes y.val) = none from the_none fun a ⟨b, c, d⟩ =>
      v ⟨(a.1, seedOf a.2.2), _, b, c, by rw [bytes_seedOf]; exact d⟩]; rfl
  obtain ⟨m', i, ok', msg⟩ := v.choose_spec
  generalize hv : v.choose = z at i msg
  obtain ⟨plan, n1⟩ := z
  have one : bytes n1.val = b32Bytes (toB32 (bytes n1.val)) := (b32Bytes_toB32 (by simp)).symm
  generalize toB32 (bytes n1.val) = n₁ at one
  have read := readBegin_eq i ok' (one ▸ msg)
  obtain rfl : m' = m := by rw [hm, read]; rfl
  rw [read] at go
  by_cases role : plan.roles ≠ roles ∨ plan.roles.second ≠ x.number
  · refine no (fun _ _ _ O => by simpa only [Joining, if_neg w, dif_pos v, hv, if_pos role] using O) (go.trans ?_)
    dsimp only; rw [if_pos (role.imp_right fun a b => a ((number_iff T).2 b))]; rfl
  have second := (number_iff T).1 (not_not.1 (not_or.1 role).2)
  have me : m.roles 2 = p := Fin.ext (i.roles.2.2.symm.trans second)
  dsimp only at go
  rw [if_neg (not_or.2 ⟨(not_or.1 role).1, not_not.2 second⟩)] at go
  cases old : olds x plan with
  | error e =>
    refine no (fun _ _ _ O => by simpa only [Joining, if_neg w, dif_pos v, hv, if_neg role, old] using O) (go.trans ?_)
    exact semA_bind_error _ _ _ _ (J.holdsOld_error hp hx old)
  | ok l =>
  have tk := J.takes hp hx old i ok'
  obtain ⟨G, run, post⟩ := host_join Y u (m := m) n₁ (honest_at.1 (me ▸ hp)) (me ▸ tk)
  refine sim_drawn c (v := fun a => b32Bytes a ++ b32Bytes ((Y.seed m.roles 1 (Y.name' ⟨m, n₁, a⟩)).requestTag 1)) (G := G)
    (B' := fun a => Books.enter { B with runs := B.runs + 1 } p (some (.joined B.runs plan ⟨m, n₁, a⟩))) (go.trans ?_)
    (fun _ => Nat.succ_ne_self _) fun a live => ?_
  · erw [semA_bind_ok _ _ _ _ (J.holdsOld_ok hp hx old), semA_bind, semA_asks, run]; rfl
  obtain ⟨⟨r, x'⟩, run, O⟩ := call a
  simp only [Joining, if_neg w, dif_pos v, hv, if_neg role, old] at O
  obtain ⟨n2, sid, tag, out, rq, h₁, ⟨rq', i', -, e₁, e₂, e₃⟩, h₂, h₃, rfl, h₄, rfl⟩ := O
  have d : m.roles 1 ≠ p := fun e => absurd (m.roles.injective (e.trans me.symm)) (by decide)
  have key := J.pair hp hx F d
  rw [← i.roles.2.1] at key
  have two : bytes n2.val = b32Bytes a := by
    have := ok_eq h₁ (Y.C.fresh ..)
    exact this.trans ((if_pos (key.trans (F.1 _).symm)).trans (bytes_seedOf a))
  obtain rfl : rq' = ⟨m, n₁, a⟩ := by
    cases rq'
    exact congr (congr (congrArg _ (isPlan_inj i' i)) (b32Bytes_inj (e₁.symm.trans one))) (b32Bytes_inj (e₂.symm.trans two))
  rw [J.tr hp hx] at e₃
  have tg := tag_eq P (rq := ⟨m, n₁, a⟩) ok' rfl 1 e₃ key h₂ h₃
  erw [J.calls_eq (g := fun x => nunatak.party.Party.join x roles y (seedOf a) default) hp hx c.1 run]
  obtain ⟨-, see, new⟩ := post a
  refine ⟨by simp only [said, h₄, bytes_append, two, tg]; rfl, ?_⟩
  have Z := push_runs (l := [(⟨m, n₁, a⟩, Y.name' ⟨m, n₁, a⟩)]) J.ground J.runs.1
    (r := ⟨m.roles 2, 1, m, a, some n₁, some (Y.name' ⟨m, n₁, a⟩), u.1.1.gOf (m.roles 2) m, fresh, false, none⟩)
    waits_new ⟨rfl, me ▸ hp⟩ (me ▸ tk) rfl (new live).1
    (fun _ e => ⟨⟨m, n₁, a⟩, rfl, List.mem_append_right _ (by cases e; exact List.mem_singleton_self _)⟩)
    (names_grow J.runs.1 (new live).2)
  exact J.enters hp hx (opens_push me waits_new _) Z see rfl (by simp [J.runs.2])
    ⟨rfl, i, one, two, _, last_run J.runs.2, me, rfl, rfl, rfl, waits_new⟩ (.join (Y.signs ..) (J.reached p x hx) c.1 run)

end Refine.Nunatak.Whole
