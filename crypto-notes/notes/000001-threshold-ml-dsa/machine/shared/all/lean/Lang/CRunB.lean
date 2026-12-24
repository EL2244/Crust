import Lang.CRunA
/-! Loops and calls of C beside those of the semantics with references. -/
namespace Threshold.Lang.C
variable {O : Oracle} {h g : Head} {ix sc sc' : List Nat} {ρ : Places} {s t m m' : St}

/-- The number of variables and the loop indices stay. -/
def Keep (ix : List Nat) (m m' : St) : Prop := m'.vars.size = m.vars.size ∧ ∀ i ∈ ix, m'.var i = m.var i
theorem Keep.refl : Keep ix m m := ⟨rfl, fun _ _ => rfl⟩
theorem Keep.trans {k : St} (a : Keep ix m m') (b : Keep ix m' k) : Keep ix m k := ⟨b.1.trans a.1, fun i hi => (b.2 i hi).trans (a.2 i hi)⟩
theorem Keep.set {x v : Nat} (hx : x ∉ ix) : Keep ix m (m.set x v) :=
  ⟨size_wr, fun i hi => rd_wr_ne (a := m.vars) (i := x) (j := i) fun e => hx (e ▸ hi)⟩
def After (ix sc : List Nat) (m t' m' : St) : Prop := InScope sc t' m' ∧ Keep ix m m'
/-- The claim on a statement. -/
def Claim (O : Oracle) (c : Stmt) : Prop := ∀ {h : Head} {top : Bool} {ix sc sc' : List Nat} {ρ : Places} {t m : St},
  c.wf h top ix sc = .ok sc' → Pre h ix sc ρ t m → Sim ((toS h sc c).1.run (askO O) keepAll top ρ t) (hexec (askO O) keepAll c ρ m) (After ix sc' m)
theorem Claim.pre {c : Stmt} (k : Claim O c) {top : Bool} (hc : c.wf h top ix sc = .ok sc') (p : Pre h ix sc ρ t m) :
    Sim ((toS h sc c).1.run (askO O) keepAll top ρ t) (hexec (askO O) keepAll c ρ m) fun t' m' => Pre h ix sc' ρ t' m' ∧ Keep ix m m' :=
  (k hc p).and (hexec_keeps hc p) fun _ _ a q => ⟨⟨q.1, q.2, a.1, a.2.1.trans p.nv, fun i hi => wf_grows c hc i (p.sub i hi)⟩, a.2⟩
theorem set_scope (k : InScope sc t m) (x v : Nat) : InScope (grow sc x) (t.set x v) (m.set x v) :=
  (k.set x v).mono fun y hy => by
    unfold grow at hy; split at hy
    · exact List.mem_cons_of_mem _ hy
    · exact hy
theorem var_set {x v : Nat} (k : x < t.vars.size) : (t.set x v).var x = v := rd_wr_same k
theorem Pre.set (p : Pre h ix sc ρ t m) {i k : Nat} (hk : k < (h.var i).w.lim) (e : InScope (i :: sc) s (m.set i k)) :
    Pre h (i :: ix) (i :: sc) ρ s (m.set i k) :=
  ⟨p.ap.kept (Kept.set (P := fun _ _ => False) ..), p.ty.set hk, e, size_wr.trans p.nv, fun j hj =>
    (List.mem_cons.1 hj).elim (· ▸ List.mem_cons_self) fun q => List.mem_cons_of_mem _ (p.sub j q)⟩

theorem again_sim {c : Stmt} (ih : Claim O c) {top : Bool} {i u : Nat} {n : String} {hi : E} (hc : c.wf h top (i :: ix) (i :: sc) = .ok sc')
    (h1 : i < h.vars.length) (h2 : i ∉ sc) (h3 : (h.var i).w = .u64) (hu : u < 2 ^ 64)
    (hhi : ∀ t m, Pre h ix sc ρ t m → ∃ ty, U (ρ.view t) hi ty u) :
    ∀ (r k : Nat) (t m' : St), r = u - k → k < 2 ^ 64 → Pre h ix sc ρ t m' → t.var i = k → Keep ix m m' →
      Sim (again keepAll i (fun s => (E.bin .lt (.var n .u64 i) hi).eval (ρ.view s))
          (fun s => do pure ((toS h (i :: sc) c).1.leave (← (toS h (i :: sc) c).1.run (askO O) keepAll top ρ s))) k t)
        (loop (fun k s => hexec (askO O) keepAll c ρ (s.set i k)) r k m') (After ix sc m) := by
  intro r
  induction r with
  | zero =>
    intro k t m' e hk p hv kp
    rw [again]
    obtain ⟨_, hU⟩ := hhi t m' p
    refine Sim.left (defined_eq ((U.var (s := ρ.view t) (t := .u64) (by decide) hv hk).cmp hU (.inl ⟨rfl, .rfl⟩)).ev) ?_
    rw [bit_neg (by omega), if_pos (by decide)]
    exact .pure ⟨junk_scope p.eq h2, kp⟩
  | succ r ihr =>
    intro k t m' e hk p hv kp
    rw [again]
    obtain ⟨_, hU⟩ := hhi t m' p
    refine Sim.left (defined_eq ((U.var (s := ρ.view t) (t := .u64) (by decide) hv hk).cmp hU (.inl ⟨rfl, .rfl⟩)).ev) ?_
    rw [bit_pos (by omega), if_neg (by decide)]
    have hm : i < m'.vars.size := p.nv ▸ h1
    have q : InScope (i :: sc) t (m'.set i k) := ⟨p.eq.arrs, p.eq.nv.trans size_wr.symm, fun y hy => by
      rcases List.mem_cons.1 hy with rfl | hy
      · rw [var_set hm, hv]
      · exact (p.eq.var y hy).trans (rd_wr_ne (a := m'.vars) (i := i) (j := y) fun e => h2 (e ▸ hy)).symm⟩
    refine Sim.bind (Sim.post (P := fun t' m'' => Pre h ix sc ρ t' m'' ∧ t'.var i = k ∧ Keep ix m m'') (ih.pre hc (p.set (h3 ▸ hk) q)) fun t' m'' a => ?_)
      fun t' m'' a => ?_
    · have l := leave_scope c (sc := i :: sc) (h := h) (a.1.eq.mono (wf_grows c hc)) fun _ => id
      have ni : i ∉ ix := fun z => h2 (p.sub i z)
      exact ⟨⟨a.1.ap, a.1.ty, l.mono fun _ => List.mem_cons_of_mem _, a.1.nv, p.sub⟩,
        (l.var i List.mem_cons_self).trans ((a.2.2 i List.mem_cons_self).trans (var_set hm)),
        kp.trans ((Keep.set ni).trans ⟨a.2.1, fun j hj => a.2.2 j (List.mem_cons_of_mem _ hj)⟩)⟩
    · rw [if_pos ⟨a.2.1, by omega⟩]
      exact ihr (k + 1) _ m'' (by omega) (by omega) ⟨a.1.ap, a.1.ty, junk_scope a.1.eq h2, a.1.nv, a.1.sub⟩
        (var_set (a.1.eq.nv ▸ a.1.nv ▸ h1)) a.2.2

theorem pass_ok (ht : Typed h s) (hs : InScope sc t s) : ∀ {es : List Expr} {vs : List Nat} (vars : List Var), Each (fun e v => e.eval s = some v) es vs →
    es.length ≤ vars.length → (∀ z ∈ es.zip vars, z.1.wf h sc = .ok () ∧ narrower h z.1 z.2.w = .ok ()) →
    Args t ((vars.take es.length).map (.of ·.w)) ((es.zip vars).map fun (e, v) => into h v.w e) vs ∧ ∀ j d, vs.getD j 0 < (vars.getD j d).w.lim
  | _, _, _, .nil, _, _ => ⟨.nil, fun _ _ => lim_pos _⟩
  | _, _, [], .cons .., hl, _ => nomatch hl
  | _, _, v :: vars, .cons p q, hl, hz => by
    have k := hz _ List.mem_cons_self
    have r := into_at ht hs k.1 p (of_decide_eq_true (need_ok.1 k.2))
    have ih := pass_ok ht hs vars q (Nat.le_of_succ_le_succ hl) fun z m => hz z (List.mem_cons_of_mem _ m)
    exact ⟨.cons (of_ne _) r.u (of_lim _ ▸ r.lt) ih.1, fun j d => by cases j with | zero => exact r.lt | succ j => exact ih.2 j d⟩
theorem spans_ok (p : Pre h ix sc ρ t m) : ∀ {ys : List Slice} {rs : List Region} (ps : List Arr), Each (At (ρ.view m)) ys rs → ys.length = ps.length →
    (∀ z ∈ ys.zip ps, z.1.wf h sc z.2.w z.2.out = .ok ()) → (∀ z ∈ ps.zip (rs.map (·.len)), z.1.size.all (· == z.2) = true) →
    Each (fun y r => Span.run keepAll ρ t y = (pure r : Comp Region)) ((ys.zip ps).map fun (y, p) => arg h y p) (rs.map ρ.ptr)
  | _, _, _, .nil, _, _, _ => .nil
  | _, _, [], .cons .., hl, _, _ => nomatch hl
  | _, _, a :: ps, .cons (a := y) (b := r) q k, hl, hz, hf => by
    have w := slice_ok (hz _ List.mem_cons_self)
    refine .cons ?_ (spans_ok p ps k (Nat.succ.inj hl) (fun z m => hz z (List.mem_cons_of_mem _ m)) fun z m => hf z (List.mem_cons_of_mem _ m))
    have f := hf _ List.mem_cons_self
    show Span.run keepAll ρ t (arg h y a) = _
    unfold arg; split
    · rename_i n hn
      obtain rfl : n = r.len := by simpa [hn] using f
      have := p.ty.len r.a; have := q.2.2.2
      have e := p.at (n := name (h.arr y.a).name) (b := false) (toC_at (pub := true) p.ty (view_scope p.eq) w.1 q.2.1).u.ev
        (U.lit (s := ρ.view t) (v := r.len) (by omega)).ev q.2.2.2
      rwa [q.1] at e
    · exact p.span ⟨w.1, w.2.1⟩ q

theorem call_sim {body : Stmt} (ih : Claim O body) {res : Expr} {args : List Expr} {arrs : List Slice} {top : Bool} {x : Option Nat}
    (hc : (Stmt.call g body res x args arrs).wf h top ix sc = .ok sc') (p : Pre h ix sc ρ t m) (hx : x.isSome → isLit 0 res = false) :
    Sim ((toS h sc (.call g body res x args arrs)).1.run (askO O) keepAll top ρ t) (hexec (askO O) keepAll (.call g body res x args arrs) ρ m)
      (After ix sc' m) := by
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
  have p' : Pre h ix sc ρ ((x.map (obj h sc)).elim t (·.enter t)) m :=
    ⟨p.ap, p.ty, by cases x with | none => exact p.eq | some x => exact enter_scope p.eq (fun _ => id) x, p.nv, p.sub⟩
  have e : (toS h sc (.call g body res x args arrs)).1 = .call (sig g body) (toS g (List.range g.nargs) body).1 (result g res) (x.map (obj h sc))
      ((args.zip g.vars).map fun (e, v) => into h v.w e) ((arrs.zip g.params).map fun (y, p) => arg h y p) := by
    cases x with
    | none => rfl
    | some x => simp only [toS, hx rfl, Bool.false_eq_true, if_false, Option.map_some]
  rw [e]
  simp only [S.run, hexec]
  generalize (x.map (obj h sc)).elim t (·.enter t) = t at p'
  refine Sim.right (Quiet.mapM (Quiet.value _) args) fun vs e1 => Sim.right (Quiet.mapM (Quiet.region _) arrs) fun rs e2 =>
    Sim.right (Quiet.check _) fun _ hf => ?_
  obtain ⟨a1, a2⟩ := pass_ok p.ty (view_scope p'.eq) g.vars e1 (by omega) h4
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
  refine Sim.left (defined_eq (h3.1 ▸ a1.pass)) (Sim.left (mapM_pure (spans_ok p' g.params e2 h3.2 (fun z q => (h5 z q).1) hf'.2)) (Sim.left (check_eq ?_) ?_))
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
  have nv : vs.length = g.nargs := hf'.1.1
  have q : Pre g [] (List.range g.nargs) (inner ρ m g rs) ⟨(vs ++ List.replicate (g.vars.length - vs.length) junk).toArray, (pushed m g vs).arrs⟩
      (pushed m g vs) := by
    refine ⟨hA, p.ap.enter_view hp ▸ hF, ⟨rfl, by simp [Head.frame, nv], fun y hy => ?_⟩, by simp [Head.frame]; omega, nofun⟩
    have : y < vs.length := nv ▸ List.mem_range.1 hy
    simp [St.var, rd, Head.frame, List.getElem?_append_left this]
  rw [p'.eq.arrs]
  refine Sim.bind (ih.pre h1 q) fun t' m' a => ?_
  refine Sim.right (Quiet.value _ res) fun v hv => ?_
  have r := into_at a.1.ty (view_scope (ρ := inner ρ m g rs) a.1.eq) h2 hv (Nat.le_refl _)
  have out : InScope sc ⟨t.vars, t'.arrs.extract 0 m.arrs.size⟩ ⟨m.vars, m'.arrs.extract 0 m.arrs.size⟩ := ⟨by rw [a.1.eq.arrs], p'.eq.nv, p'.eq.var⟩
  cases x with
  | none =>
    refine Sim.left (c := (result g res).map fun _ => (v : Int)) (defined_eq ?_) (.pure ⟨pure_ok.1 h6 ▸ out, rfl, fun _ _ => rfl⟩)
    unfold result; split
    · rfl
    · exact congrArg (Option.map some) r.stored
  | some x =>
    obtain ⟨rfl, -, b2, b3⟩ := assign_grow h6
    refine Sim.left (c := some (v : Int)) (defined_eq ?_) (Sim.left (c := (v : Int)) (defined_eq ?_) (.pure ⟨set_scope out x v, Keep.set (m := ⟨m.vars, _⟩) b2⟩))
    · rw [result, hx rfl]; exact congrArg (Option.map some) r.stored
    · exact conv_keep (by rw [obj, top_bits (of_ne _), of_lim]; exact (r.mono b3).lt)

end Threshold.Lang.C
