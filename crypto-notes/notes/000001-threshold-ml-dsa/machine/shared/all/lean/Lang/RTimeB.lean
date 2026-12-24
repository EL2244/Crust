import Lang.RTimeA
/-! Two runs of the printed tree: calls. -/
namespace Threshold.Lang.Rust
open C (Sim Quiet At Each Pre Keep After view_scope junk_scope check_eq assign_grow copy_scope copy_self App Good Ran Two sem two_exec V)
variable {O : Oracle} {f : Ev Store → Ev Bytes} {h g : Head} {l top b q : Bool} {mu ix sc sc' wr : List Nat} {ρ : Places} {t t' m m' : St} {Δ : Levels}

theorem two_args (w : Two h l ix sc ρ t t' m m') : ∀ {es : List Expr} {vs vs' : List Nat} (vars : List Var) (j : Nat),
    Each (fun e v => e.eval (ρ.view m) = some v) es vs → Each (fun e v => e.eval (ρ.view m') = some v) es vs' → es.length ≤ vars.length →
    argsIn (h.env l) Δ j es = true → (∀ z ∈ es.zip vars, z.1.wf h sc = .ok () ∧ narrower h z.1 z.2.w = .ok ()) →
    E.showsAll (ρ.view t) ((es.zip vars).map fun (e, v) => toR h v.w false e) = E.showsAll (ρ.view t') ((es.zip vars).map fun (e, v) => toR h v.w false e) ∧
      SameLow Δ.var j vs vs'
  | _, _, _, _, _, .nil, .nil, _, _, _ => ⟨rfl, SameLow.nil _ _⟩
  | _, _, _, [], _, .cons .., _, hl, _, _ => nomatch hl
  | _, _, _, v :: vars, j, .cons p q, .cons p' q', hl, ok, hz => by
    simp only [argsIn, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ok
    have ih := two_args w vars (j + 1) q q' (Nat.le_of_succ_le_succ hl) ok.2 fun z k => hz z (List.mem_cons_of_mem _ k)
    refine ⟨?_, SameLow.cons (fun k => Option.some.inj (p.symm.trans ((w.lo.eval _ (ok.1.2.resolve_right (by simp [k]))).trans p'))) ih.2⟩
    simp only [List.zip_cons_cons, List.map_cons, E.showsAll, ih.1,
      two_shows w (hz _ List.mem_cons_self).1 ok.1.1 p p' (narrow_le (hz _ List.mem_cons_self).2)]
theorem two_spans (w : Two h l ix sc ρ t t' m m') : ∀ {ys : List Slice} {rs : List Region} (ps : List Arr), Each (At (ρ.view m)) ys rs →
    Each (At (ρ.view m')) ys rs → ys.all (·.ok (h.env l)) = true → ys.length = ps.length → (∀ z ∈ ys.zip ps, z.1.wf h sc z.2.w z.2.out = .ok ()) →
    (∀ z ∈ ps.zip (rs.map (·.len)), z.1.size.all (· == z.2) = true) →
    Each (fun y r => C.Same f (Span.place keepAll ρ t y) (Span.place keepAll ρ t' y) fun a a' => a = r ∧ a' = r)
      ((ys.zip ps).map fun (y, p) => span h top wr p.out p.size y) (rs.map ρ.ptr)
  | _, _, _, .nil, _, _, _, _, _ => .nil
  | _, _, [], .cons .., _, _, hl, _, _ => nomatch hl
  | _, _, a :: ps, .cons q k, .cons q' k', ok, hl, hz, hf => by
    rw [List.all_cons, Bool.and_eq_true] at ok
    have s := slice_ok (hz _ List.mem_cons_self)
    exact .cons (two_span w ⟨s.1, s.2.1⟩ ok.1 q q' (hf _ List.mem_cons_self))
      (two_spans w ps k k' ok.2 (Nat.succ.inj hl) (fun z m => hz z (List.mem_cons_of_mem _ m)) fun z m => hf z (List.mem_cons_of_mem _ m))
theorem two_parts (w : Two h l ix sc ρ t t' m m') : ∀ {ys : List Slice} {rs : List Region}, Each (At (ρ.view m)) ys rs →
    Each (At (ρ.view m')) ys rs → (∀ y ∈ ys, y.ok (h.env l) = true) → (∀ y ∈ ys, y.wf h sc .u8 false = .ok ()) →
    Each (fun y r => C.Same f (Span.place keepAll ρ t y) (Span.place keepAll ρ t' y) fun a a' => a = r ∧ a' = r) (ys.map (span h top wr false none)) (rs.map ρ.ptr)
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons q k, .cons q' k', ok, hz => by
    have s := slice_ok (hz _ List.mem_cons_self)
    refine .cons ?_ (two_parts w k k' (fun z m => ok z (List.mem_cons_of_mem _ m)) fun z m => hz z (List.mem_cons_of_mem _ m))
    exact two_span w ⟨s.1, s.2.1⟩ (ok _ List.mem_cons_self) q q' rfl

theorem call_same {body : Stmt} (kf : Keeps f) (ih : Times O f body) {res : Expr} {args : List Expr} {arrs : List Slice} {x : Option Nat} {k : Bool}
    (hc : (Stmt.call g body res x args arrs).wf h top ix sc = .ok sc') (ok : callOk (h.env l) (g.env k) g res x args arrs = true)
    (okb : body.ok (g.env k) = true) (w : Two h l ix sc ρ t t' m m')
    (G : Good f (sem O (.call g body res x args arrs) ρ m) (sem O (.call g body res x args arrs) ρ m')) :
    C.Same f (run O h mu sc (.call g body res x args arrs) top ρ t) (run O h mu sc (.call g body res x args arrs) top ρ t') fun _ _ => True := by
  have hc' := hc
  simp only [Stmt.wf, bind_ok, need_ok, exists_unit, Bool.and_eq_true, beq_iff_eq] at hc'
  obtain ⟨hg, sg, h1, h2, h3, h4, h5, h6⟩ := hc'
  have h4 := forIn_ok (P := fun z : Expr × Var => z.1.wf h sc = .ok () ∧ narrower h z.1 z.2.w = .ok ()) (fun z r e => by
    simp only [bind_ok, pure_ok, exists_unit] at e; exact ⟨e.2.2.symm, e.1, e.2.1⟩) h4
  have h5 := forIn_ok (P := fun z : Slice × Arr => z.1.wf h sc z.2.w z.2.out = .ok ()) (fun z r e => by
    simp only [bind_ok, pure_ok, need_ok, exists_unit] at e; exact ⟨e.2.2.symm, e.1⟩) h5
  have hn : g.nargs ≤ g.vars.length := by
    simp only [Head.wf, bind_ok, exists_unit, need_ok, Bool.and_eq_true, decide_eq_true_eq] at hg; exact hg.1.2
  have pre : ∀ {t m}, Pre h ix sc ρ t m → Pre h ix sc ρ ((x.map (obj h mu sc)).elim t (·.enter t)) m := fun p =>
    ⟨p.ap, p.ty, by cases x with | none => exact p.eq | some x => exact enter_scope p.eq (fun _ => id) x, p.nv, p.sub⟩
  replace w : Two h l ix sc ρ _ _ m m' := ⟨pre w.p, pre w.p', w.lo, w.n⟩
  simp only [run, toS, S.exec]
  simp only [sem, hexec] at G
  generalize (x.map (obj h mu sc)).elim t (·.enter t) = t at w
  generalize (x.map (obj h mu sc)).elim t' (·.enter t') = t' at w
  simp only [callOk, Bool.and_eq_true] at ok
  obtain ⟨vs, vs', e1, e1', G⟩ := G.right (Quiet.mapM (Quiet.value _) args) (Quiet.mapM (Quiet.value _) args)
  obtain ⟨rs, rs', e2, e2', G⟩ := G.right (Quiet.mapM (Quiet.region _) arrs) (Quiet.mapM (Quiet.region _) arrs)
  obtain ⟨rfl, ra⟩ := w.regions e2 e2' (arrsIn_all 0 _ ok.1.1.2)
  obtain ⟨_, _, hf, hf', G⟩ := G.right (Quiet.check _) (Quiet.check _)
  obtain ⟨-, -, a3, a4⟩ := C.enter hc w.p e1 e2 hf
  have a1 := h3.1 ▸ (pass_ok w.p.ty (view_scope w.p.eq) g.vars e1 (by omega) h4).1
  obtain ⟨-, -, b3, b4⟩ := C.enter hc w.p' e1' e2' hf'
  have b1 := h3.1 ▸ (pass_ok w.p'.ty (view_scope w.p'.eq) g.vars e1' (by omega) h4).1
  obtain ⟨s1, s2⟩ := two_args w g.vars 0 e1 e1' (by omega) ok.1.1.1 h4
  have fit := hf
  simp only [Head.fits, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at fit
  refine (same_tell s1).bind fun _ _ _ => .left (defined_eq a1) (defined_eq b1)
    ((C.Same.mapM (two_spans w g.params e2 e2' (arrsIn_all 0 _ ok.1.1.2) h3.2 h5 fit.2)).bind fun _ _ ⟨c, c'⟩ => ?_)
  subst c c'
  have ρe : inner ρ m' g rs = inner ρ m g rs := by rw [inner, ← w.n]
  rw [ρe] at b3 b4
  rw [← w.n] at G
  rw [w.p.eq.arrs, w.p'.eq.arrs, ← w.n]
  have w2 : Two g k [] (List.range g.nargs) (inner ρ m g rs) _ _ (pushed m g vs) (pushed m' g vs') :=
    ⟨a3, b3, a4 ▸ b4 ▸ Low.frame g s2 (w.lo.reads 0 arrs rs ok.1.1.2 ra) (by simp [w.lo.read_size]), by simp [Head.frame, w.n]⟩
  have app : ∀ u (z : Nat → St), App (value keepAll u res >>= fun v => (pure (z v) : Comp St)) := fun u z =>
    relAppend.opt.bind (relAppend.value relAppend_all _ _) fun _ => relAppend.opt.pure _
  refine (ih.post kf h1 okb w2 (G.first (fun _ => app _ _) fun _ => app _ _)).bind fun u u' ⟨n, n', w3, _, _, ran⟩ => ?_
  obtain ⟨v, v', hv, hv', -⟩ := (G.next (App.hexec _ _ _) (App.hexec _ _ _) ran).right (Quiet.value _ res) (Quiet.value _ res)
  have r := val_at (b := false) w3.p h2 hv (Nat.le_refl _)
  have r' := val_at (b := false) w3.p' h2 hv' (Nat.le_refl _)
  have okr : res.ok (g.env k) = true := by cases x <;> first | exact ok.2 | exact (Bool.and_eq_true_iff.1 ok.2).1
  refine (same_tell ?_).bind fun _ _ _ => ?_
  · unfold result; split
    · rfl
    · exact two_shows w3 h2 okr hv hv' (Nat.le_refl _)
  have val : ∀ {s v}, A s (toR g (res.width g) false res) (.of (res.width g)) v →
      ((result g res).mapM fun (r, e) => e.eval s r) = some ((result g res).map fun _ => v) := fun r => by
    unfold result; split
    · rfl
    · exact congrArg (Option.map some) r.ev
  have ck : ((x.map (obj h mu sc)).all fun x => (result g res).all fun r => widens r.1 x.t) = true := by
    cases x with
    | none => rfl
    | some x =>
      unfold result; split
      · rfl
      · exact decide_eq_true (widens_of (assign_grow h6).2.2.2)
  exact .left (defined_eq (val r)) (defined_eq (val r')) (.left (check_eq ck) (check_eq ck) (.pure trivial))

end Threshold.Lang.Rust
