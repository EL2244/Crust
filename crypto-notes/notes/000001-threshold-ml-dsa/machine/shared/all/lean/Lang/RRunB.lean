import Lang.RRunA
/-! Calls of Rust beside those of the semantics with references. -/
namespace Threshold.Lang.Rust
open C (Sim Quiet At Each Pre Keep After view_scope junk_scope check_eq mapM_pure hexec_keeps var_set set_scope assign_grow copy_scope copy_self)
variable {O : Oracle} {h g : Head} {mu ix sc sc' : List Nat} {ρ : Places} {t m : St} {top : Bool}

theorem call_sim {body : Stmt} (ih : Claim O body) {res : Expr} {args : List Expr} {arrs : List Slice} {x : Option Nat}
    (hc : (Stmt.call g body res x args arrs).wf h top ix sc = .ok sc') (p : Pre h ix sc ρ t m) :
    Sim ((toS h top mu sc (.call g body res x args arrs)).1.run (askO O) keepAll top ρ t) (hexec (askO O) keepAll (.call g body res x args arrs) ρ m)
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
  have p' : Pre h ix sc ρ ((x.map (obj h mu sc)).elim t (·.enter t)) m :=
    ⟨p.ap, p.ty, by cases x with | none => exact p.eq | some x => exact enter_scope p.eq (fun _ => id) x, p.nv, p.sub⟩
  simp only [toS, S.run, hexec]
  generalize (x.map (obj h mu sc)).elim t (·.enter t) = t at p'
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
  refine Sim.left (defined_eq (h3.1 ▸ a1)) (Sim.left (mapM_pure (spans_ok p' g.params e2 h3.2 (fun z q => (h5 z q).1) hf'.2)) ?_)
  have nv : vs.length = g.nargs := hf'.1.1
  have q : Pre g [] (List.range g.nargs) (inner ρ m g rs) ⟨(vs ++ List.replicate (g.vars.length - vs.length) junk).toArray, (pushed m g vs).arrs⟩
      (pushed m g vs) := by
    refine ⟨hA, p.ap.enter_view hp ▸ hF, ⟨rfl, by simp [Head.frame, nv], fun y hy => ?_⟩, by simp [Head.frame]; omega, nofun⟩
    have : y < vs.length := nv ▸ List.mem_range.1 hy
    simp [St.var, rd, Head.frame, List.getElem?_append_left this]
  rw [p'.eq.arrs]
  refine Sim.bind (ih.pre h1 q) fun t' m' a => ?_
  refine Sim.right (Quiet.value _ res) fun v hv => ?_
  have r := val_at (b := false) a.1 h2 hv (Nat.le_refl _)
  have out : InScope sc ⟨t.vars, t'.arrs.extract 0 m.arrs.size⟩ ⟨m.vars, m'.arrs.extract 0 m.arrs.size⟩ := ⟨by rw [a.1.eq.arrs], p'.eq.nv, p'.eq.var⟩
  have z : ((result g res).map fun _ => v).getD 0 = v := by
    unfold result; split
    · rename_i k; obtain rfl := beq_iff_eq.1 k; exact Option.some.inj hv
    · rfl
  refine Sim.left (c := (result g res).map fun _ => v) (defined_eq ?_) (Sim.left (check_eq ?_) ?_)
  · unfold result; split
    · rfl
    · exact congrArg (Option.map some) r.ev
  · cases x with
    | none => rfl
    | some x =>
      unfold result; split
      · rfl
      · exact decide_eq_true (widens_of (assign_grow h6).2.2.2)
  · rw [z]
    cases x with
    | none => exact .pure ⟨pure_ok.1 h6 ▸ out, rfl, fun _ _ => rfl⟩
    | some x =>
      obtain ⟨rfl, -, b2, -⟩ := assign_grow h6
      exact .pure ⟨set_scope out x v, Keep.set (m := ⟨m.vars, _⟩) b2⟩

end Threshold.Lang.Rust
