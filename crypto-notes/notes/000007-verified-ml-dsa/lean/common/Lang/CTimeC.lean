import Lang.CTimeB
/-! Two runs of the printed tree: calls. -/
namespace MlDsa.Lang.C
variable {O : Oracle} {f : Ev → Ev} {h g : Head} {l top : Bool} {ix sc sc' : List Nat} {ρ : Places} {t t' m m' : St} {Δ : Levels}

theorem Two.args (w : Two h l ix sc ρ t t' m m') : ∀ {es : List Expr} {vs vs' : List Nat} (vars : List Var) (j : Nat),
    Each (fun e v => e.eval (ρ.view m) = some v) es vs → Each (fun e v => e.eval (ρ.view m') = some v) es vs' → es.length ≤ vars.length →
    argsIn (h.env l) Δ j es = true → (∀ z ∈ es.zip vars, z.1.wf h sc = .ok () ∧ narrower h z.1 z.2.w = .ok ()) →
    E.showsAll (ρ.view t) ((es.zip vars).map fun (e, v) => into h v.w e) = E.showsAll (ρ.view t') ((es.zip vars).map fun (e, v) => into h v.w e) ∧
      SameLow Δ.var j vs vs'
  | _, _, _, _, _, .nil, .nil, _, _, _ => ⟨rfl, SameLow.nil _ _⟩
  | _, _, _, [], _, .cons .., _, hl, _, _ => nomatch hl
  | _, _, _, v :: vars, j, .cons p q, .cons p' q', hl, ok, hz => by
    simp only [argsIn, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ok
    have ih := w.args vars (j + 1) q q' (Nat.le_of_succ_le_succ hl) ok.2 fun z k => hz z (List.mem_cons_of_mem _ k)
    refine ⟨?_, SameLow.cons (fun k => Option.some.inj (p.symm.trans ((w.lo.eval _ (ok.1.2.resolve_right (by simp [k]))).trans p'))) ih.2⟩
    simp only [List.zip_cons_cons, List.map_cons, E.showsAll, ih.1,
      into_shows w.p.ty w.p'.ty w.lo (view_scope w.p.eq) (view_scope w.p'.eq) (hz _ List.mem_cons_self).1 ok.1.1 p p']
theorem Two.regions (w : Two h l ix sc ρ t t' m m') : ∀ {ys : List Slice} {rs rs' : List Region}, Each (At (ρ.view m)) ys rs →
    Each (At (ρ.view m')) ys rs' → ys.all (·.ok (h.env l)) = true → rs = rs' ∧ rs.map (·.a) = ys.map (·.a)
  | _, _, _, .nil, .nil, _ => ⟨rfl, rfl⟩
  | _, _, _, .cons p q, .cons p' q', ok => by
    rw [List.all_cons, Bool.and_eq_true] at ok
    have ih := w.regions q q' ok.2
    exact ⟨by rw [w.region ok.1 p p', ih.1], by rw [List.map_cons, List.map_cons, p.1, ih.2]⟩
theorem Two.spans (w : Two h l ix sc ρ t t' m m') : ∀ {ys : List Slice} {rs : List Region} (ps : List Arr), Each (At (ρ.view m)) ys rs →
    Each (At (ρ.view m')) ys rs → ys.all (·.ok (h.env l)) = true → ys.length = ps.length → (∀ z ∈ ys.zip ps, z.1.wf h sc z.2.w z.2.out = .ok ()) →
    (∀ z ∈ ps.zip (rs.map (·.len)), z.1.size.all (· == z.2) = true) →
    Each (fun y r => Same f (Span.place keepAll ρ t y) (Span.place keepAll ρ t' y) fun a a' => a = r ∧ a' = r)
      ((ys.zip ps).map fun (y, p) => arg h y p) (rs.map ρ.ptr)
  | _, _, _, .nil, _, _, _, _, _ => .nil
  | _, _, [], .cons .., _, _, hl, _, _ => nomatch hl
  | _, _, a :: ps, .cons (a := y) (b := r) q k, .cons q' k', ok, hl, hz, hf => by
    rw [List.all_cons, Bool.and_eq_true] at ok
    have s := slice_ok (hz _ List.mem_cons_self)
    refine .cons ?_ (w.spans ps k k' ok.2 (Nat.succ.inj hl) (fun z m => hz z (List.mem_cons_of_mem _ m)) fun z m => hf z (List.mem_cons_of_mem _ m))
    have e := hf _ List.mem_cons_self
    show Same f (Span.place keepAll ρ t (arg h y a)) (Span.place keepAll ρ t' (arg h y a)) _
    unfold arg; split
    · rename_i n hn
      obtain rfl : n = r.len := by simpa [hn] using e
      have := w.p.ty.len r.a; have := q.2.2.2
      have e := Same.place (f := f) (n := name (h.arr y.a).name) (b := false) (len := .lit r.len)
        (w.open s.1 (Bool.and_eq_true_iff.1 ok.1).1 q.2.1 q'.2.1)
        (.open rfl (U.lit (s := ρ.view t) (v := r.len) (by omega)).ev (U.lit (s := ρ.view t') (v := r.len) (by omega)).ev) (w.p.ap.size r.a ▸ q.2.2.2)
      rwa [q.1] at e
    · exact w.span ⟨s.1, s.2.1⟩ ok.1 q q'

theorem asked (p : Pre h ix sc ρ t m) {ys : List Slice} {rs : List Region} (e : Each (At (ρ.view m)) ys rs)
    (hz : ∀ y ∈ ys, y.wf h sc .u8 false = .ok ()) :
    (ys.map (C.span h true)).mapM (Span.place (silent keepAll) ρ t) = (pure (rs.map ρ.ptr) : Comp _) := by
  refine (congrArg (List.mapM · _) place_quiet).trans (mapM_pure ?_)
  induction e with
  | nil => exact .nil
  | cons q _ ih =>
    have w := slice_ok (hz _ List.mem_cons_self)
    exact .cons (p.span ⟨w.1, w.2.1⟩ q) (ih fun a k => hz a (List.mem_cons_of_mem _ k))
theorem answered (p : Pre h ix sc ρ t m) {y : Slice} {r : Region} (e : At (ρ.view m) y r) (hy : y.wf h sc .u8 true = .ok ()) :
    (C.span h true y).place (silent keepAll) ρ t = (pure (ρ.ptr r) : Comp _) :=
  (congrFun place_quiet _).trans (p.span ⟨(slice_ok hy).1, (slice_ok hy).2.1⟩ e)

/-- What one run needs to enter the callee. -/
theorem enter {body : Stmt} {res : Expr} {args : List Expr} {arrs : List Slice} {x : Option Nat} {vs : List Nat} {rs : List Region}
    (hc : (Stmt.call g body res x args arrs).wf h top ix sc = .ok sc') (p : Pre h ix sc ρ t m)
    (e1 : Each (fun e v => e.eval (ρ.view m) = some v) args vs) (e2 : Each (At (ρ.view m)) arrs rs) (hf : g.fits vs.length (rs.map (·.len)) = true) :
    E.pass (ρ.view t) (sig g body).ps ((args.zip g.vars).map fun (e, v) => into h v.w e) = some vs ∧
    decide ((rs.map ρ.ptr).length = (sig g body).only.length ∧ (((rs.map ρ.ptr).zipIdx.zip (sig g body).only).all fun ((r, j), only) =>
      !only || (rs.map ρ.ptr).zipIdx.all fun (q, k) => j == k || apart r q) = true) = true ∧
    Pre g [] (List.range g.nargs) (inner ρ m g rs) ⟨(vs ++ List.replicate (g.vars.length - vs.length) junk).toArray, (pushed m g vs).arrs⟩
      (pushed m g vs) ∧ (inner ρ m g rs).view (pushed m g vs) = g.frame vs (rs.map (ρ.view m).read) := by
  simp only [Stmt.wf, bind_ok, need_ok, exists_unit, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨hg, sg, h1, h2, h3, h4, h5, h6⟩ := hc
  have h4 := forIn_ok (P := fun z : Expr × Var => z.1.wf h sc = .ok () ∧ narrower h z.1 z.2.w = .ok ()) (fun z r e => by
    simp only [bind_ok, pure_ok, exists_unit] at e; exact ⟨e.2.2.symm, e.1, e.2.1⟩) h4
  have h5 := forIn_ok (P := fun z : Slice × Arr => z.1.wf h sc z.2.w z.2.out = .ok () ∧
      (z.2.out = true → h.writable z.1.a = true ∧ (arrs.filter (·.a == z.1.a)).length = 1)) (fun z r e => by
    simp only [bind_ok, pure_ok, need_ok, exists_unit] at e
    exact ⟨e.2.2.symm, e.1, fun o => ⟨written_ok e.1 o, by simpa [o] using e.2.1⟩⟩) h5
  have hn : g.nargs ≤ g.vars.length := by
    simp only [Head.wf, bind_ok, exists_unit, need_ok, Bool.and_eq_true, decide_eq_true_eq] at hg; exact hg.1.2
  obtain ⟨a1, a2⟩ := pass_ok p.ty (view_scope p.eq) g.vars e1 (by omega) h4
  have hf' := hf
  simp only [Head.fits, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hf'
  have e3 : ∀ r ∈ rs, r.off + r.len ≤ ((ρ.view m).arr r.a).size := fun r hr => by
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hr
    obtain ⟨_, _, q⟩ := e2.get.2 hj; exact q.2.2.2
  have hp : Passes (h.writable · = true) ρ m g rs := by
    refine ⟨by rw [← e2.get.1, h3.2], e3, fun j q r a b o => ?_⟩
    obtain ⟨y, y1, y2, -⟩ := e2.get.2 b
    obtain ⟨z1, z2⟩ := (h5 (y, q) (List.mem_of_getElem? (i := j) (by simp [List.getElem?_zip_eq_some, y1, a]))).2 o
    refine ⟨y2 ▸ z1, fun i r' c n => ?_⟩
    obtain ⟨y', y3, y4, -⟩ := e2.get.2 c
    exact y2 ▸ y4 ▸ once_of_filter z2 y1 y3 n
  have hF : Typed g (g.frame vs (rs.map (ρ.view m).read)) := by
    refine Typed.frame hg a2 (by
      rwa [show (rs.map (ρ.view m).read).map (·.size) = rs.map (·.len) by
        rw [List.map_map]; exact List.map_congr_left fun r hr => size_slice (e3 r hr)]) (fun j q hq => ?_) fun a ha => ?_
    · cases hr : rs[j]? with
      | none => rw [List.getD_eq_getElem?_getD, List.getElem?_map, hr]; exact Bnd.of_lt (lim_pos _) fun _ hi => absurd hi (Nat.not_lt_zero _)
      | some r =>
        obtain ⟨y, y1, y2, -⟩ := e2.get.2 hr
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, hr,
          ← (slice_ok (h5 (y, q) (List.mem_of_getElem? (i := j) (by simp [List.getElem?_zip_eq_some, y1, hq]))).1).2.2, ← y2]
        exact p.ty.read r
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
      have := e3 r hr; have := p.ty.len r.a; have : ((ρ.view m).read r).size ≤ r.len := size_slice_le; omega
  have hA := p.ap.enter (vs := vs) hp
  have nv : vs.length = g.nargs := hf'.1.1
  refine ⟨by rw [h3.1] at a1; exact a1.pass, ?_, ?_, p.ap.enter_view hp⟩
  · refine decide_eq_true ⟨by simp [sig, hp.len], List.all_eq_true.2 fun ((r, j), o) q => ?_⟩
    obtain ⟨i, hi⟩ := List.getElem?_of_mem q
    simp only [sig, List.getElem?_zip_eq_some, List.getElem?_zipIdx, List.getElem?_map, Option.map_eq_some_iff, Prod.mk.injEq, Nat.zero_add] at hi
    obtain ⟨⟨_, ⟨r0, r1, rfl⟩, rfl, rfl⟩, a, a1, rfl⟩ := hi
    cases o : a.out
    · rfl
    refine List.all_eq_true.2 fun (q, k) hq => ?_
    by_cases c : i = k
    · simp [c]
    obtain ⟨q0, q1, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map ▸ List.mem_zipIdx_iff_getElem?.1 hq)
    have at' : ∀ {j r}, rs[j]? = some r → (inner ρ m g rs).at j = ρ.ptr r := fun {j r} hr => by
      simp [Places.at, List.getElem?_append_left, (List.getElem?_eq_some_iff.1 hr).1, (List.getElem?_eq_some_iff.1 hr).2]
    refine Bool.or_eq_true_iff.2 (.inr (apart_of fun b n => ?_))
    rw [← at' r1, ← at' q1]
    exact hA.sep i k b n (by simp [Head.writable, Head.arr, List.getElem?_append_left (List.getElem?_eq_some_iff.1 a1).1, a1, o]) c
  · refine ⟨hA, p.ap.enter_view hp ▸ hF, ⟨rfl, by simp [Head.frame, nv], fun y hy => ?_⟩, by simp [Head.frame]; omega, nofun⟩
    have : y < vs.length := nv ▸ List.mem_range.1 hy
    simp [St.var, rd, Head.frame, List.getElem?_append_left this]

theorem call_same {body : Stmt} (kf : Keeps f) (ih : Times O f body) {res : Expr} {args : List Expr} {arrs : List Slice} {x : Option Nat} {k : Bool}
    (hc : (Stmt.call g body res x args arrs).wf h top ix sc = .ok sc') (ok : callOk (h.env l) (g.env k) g res x args arrs = true)
    (okb : body.ok (g.env k) = true) (w : Two h l ix sc ρ t t' m m') (hx : x.isSome → isLit 0 res = false)
    (G : Good (sem O (.call g body res x args arrs) ρ m) (sem O (.call g body res x args arrs) ρ m')) :
    Upto f (run O h sc (.call g body res x args arrs) top ρ t) (run O h sc (.call g body res x args arrs) top ρ t') fun _ _ => True := by
  have hc' := hc
  simp only [Stmt.wf, bind_ok, need_ok, exists_unit, Bool.and_eq_true, beq_iff_eq] at hc'
  obtain ⟨hg, sg, h1, h2, h3, h4, h5, h6⟩ := hc'
  have h4 := forIn_ok (P := fun z : Expr × Var => z.1.wf h sc = .ok () ∧ narrower h z.1 z.2.w = .ok ()) (fun z r e => by
    simp only [bind_ok, pure_ok, exists_unit] at e; exact ⟨e.2.2.symm, e.1, e.2.1⟩) h4
  have h5 := forIn_ok (P := fun z : Slice × Arr => z.1.wf h sc z.2.w z.2.out = .ok ()) (fun z r e => by
    simp only [bind_ok, pure_ok, need_ok, exists_unit] at e; exact ⟨e.2.2.symm, e.1⟩) h5
  have hn : g.nargs ≤ g.vars.length := by
    simp only [Head.wf, bind_ok, exists_unit, need_ok, Bool.and_eq_true, decide_eq_true_eq] at hg; exact hg.1.2
  have pre : ∀ {t m}, Pre h ix sc ρ t m → Pre h ix sc ρ ((x.map (obj h sc)).elim t (·.enter t)) m := fun p =>
    ⟨p.ap, p.ty, by cases x with | none => exact p.eq | some x => exact enter_scope p.eq (fun _ => id) x, p.nv, p.sub⟩
  replace w : Two h l ix sc ρ _ _ m m' := ⟨pre w.p, pre w.p', w.lo, w.n⟩
  have e : (toS h sc (.call g body res x args arrs)).1 = .call (sig g body) (toS g (List.range g.nargs) body).1 (result g res) (x.map (obj h sc))
      ((args.zip g.vars).map fun (e, v) => into h v.w e) ((arrs.zip g.params).map fun (y, p) => arg h y p) := by
    cases x with
    | none => rfl
    | some x => simp only [toS, hx rfl, Bool.false_eq_true, if_false, Option.map_some]
  simp only [run, e, S.exec]
  simp only [sem, hexec] at G
  generalize (x.map (obj h sc)).elim t (·.enter t) = t at w
  generalize (x.map (obj h sc)).elim t' (·.enter t') = t' at w
  simp only [callOk, Bool.and_eq_true] at ok
  obtain ⟨vs, vs', e1, e1', G⟩ := G.right (Quiet.mapM (Quiet.value _) args) (Quiet.mapM (Quiet.value _) args)
  obtain ⟨rs, rs', e2, e2', G⟩ := G.right (Quiet.mapM (Quiet.region _) arrs) (Quiet.mapM (Quiet.region _) arrs)
  obtain ⟨rfl, ra⟩ := w.regions e2 e2' (arrsIn_all 0 _ ok.1.1.2)
  obtain ⟨_, _, hf, hf', G⟩ := G.right (Quiet.check _) (Quiet.check _)
  obtain ⟨a1, a2, a3, a4⟩ := enter hc w.p e1 e2 hf
  obtain ⟨b1, b2, b3, b4⟩ := enter hc w.p' e1' e2' hf'
  obtain ⟨s1, s2⟩ := w.args g.vars 0 e1 e1' (by omega) ok.1.1.1 h4
  have fit := hf
  simp only [Head.fits, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at fit
  refine (Same.tell s1).on fun _ _ _ => .left (defined_eq a1) (defined_eq b1)
    ((Same.mapM (w.spans g.params e2 e2' (arrsIn_all 0 _ ok.1.1.2) h3.2 h5 fit.2)).on fun _ _ ⟨c, c'⟩ => ?_)
  subst c c'
  refine .left (check_eq a2) (check_eq b2) ?_
  have ρe : inner ρ m' g rs = inner ρ m g rs := by rw [inner, ← w.n]
  rw [ρe] at b3 b4
  rw [← w.n] at G
  rw [w.p.eq.arrs, w.p'.eq.arrs, ← w.n]
  have w2 : Two g k [] (List.range g.nargs) (inner ρ m g rs) _ _ (pushed m g vs) (pushed m' g vs') :=
    ⟨a3, b3, a4 ▸ b4 ▸ Low.frame g s2 (w.lo.reads 0 arrs rs ok.1.1.2 ra) (by simp [w.lo.read_size]), by simp [Head.frame, w.n]⟩
  have app : ∀ u (z : Nat → St), App (value keepAll u res >>= fun v => (pure (z v) : Comp St)) := fun u z =>
    relAppend.opt.bind (relAppend.value relAppend_all _ _) fun _ => relAppend.opt.pure _
  refine (ih.post kf h1 okb w2 (G.first (fun _ => app _ _) fun _ => app _ _)).on fun u u' ⟨n, n', w3, _, _, ran⟩ => ?_
  obtain ⟨v, v', hv, hv', -⟩ := (G.next (App.hexec _ _ _) (App.hexec _ _ _) ran).right (Quiet.value _ res) (Quiet.value _ res)
  have r := into_at w3.p.ty (view_scope w3.p.eq) h2 hv (Nat.le_refl _)
  have r' := into_at w3.p'.ty (view_scope w3.p'.eq) h2 hv' (Nat.le_refl _)
  have okr : res.ok (g.env k) = true := by cases x <;> first | exact ok.2 | exact (Bool.and_eq_true_iff.1 ok.2).1
  refine (Same.tell ?_).on fun _ _ _ => ?_
  · unfold result; split
    · rfl
    · exact into_shows w3.p.ty w3.p'.ty w3.lo (view_scope w3.p.eq) (view_scope w3.p'.eq) h2 okr hv hv'
  have val : ∀ {s v}, Rep s (into g (res.width g) res) v (res.width g) →
      ((result g res).mapM fun (r, e) => stored s r 0 none e) = some ((result g res).map fun _ => (v : Int)) := fun r => by
    unfold result; split
    · rfl
    · exact congrArg (Option.map some) r.stored
  refine .left (defined_eq (val r)) (defined_eq (val r')) ?_
  cases x with
  | none => exact .pure trivial
  | some x =>
    obtain ⟨rfl, -, -, b3⟩ := assign_grow h6
    have cv : ∀ {s v}, Rep s (into g (res.width g) res) v (res.width g) → ((result g res).map fun _ => (v : Int)) >>= (obj h sc x).t.conv = some (v : Int) :=
      fun r => by rw [result, hx rfl]; exact conv_keep (by rw [obj, top_bits (of_ne _), of_lim]; exact (r.mono b3).lt)
    exact .left (defined_eq (cv r)) (defined_eq (cv r')) (.pure trivial)

end MlDsa.Lang.C
