import Lang.RSound
import Lang.RToStmt
import Lang.RQuiet
import Lang.CRun
/-! A run of Rust beside a run of the semantics with references: scopes, borrows, loops and calls. -/
namespace Threshold.Lang.Rust
open C (Sim Quiet At Each Pre Keep After view_scope junk_scope check_eq mapM_pure hexec_keeps var_set)
variable {α : Type} {O : Oracle} {h g : Head} {mu ix sc sc' wr : List Nat} {ρ : Places} {s t m m' : St} {top b : Bool}

theorem defined_eq {o : Option α} {v : α} (e : o = some v) : defined keepAll o = (pure v : Comp α) := by rw [e]; rfl
theorem enter_scope {sc0 : List Nat} (k : InScope sc0 t m) (hs : ∀ y ∈ sc0, y ∈ sc) (x : Nat) : InScope sc0 ((obj h mu sc x).enter t) m := by
  unfold Obj.enter; split
  · rename_i e; exact junk_scope k fun q => by simp [obj, hs x q] at e
  · exact k
theorem val_at (p : Pre h ix sc ρ t m) {e : Expr} {w : W} {v : Nat} (he : e.wf h sc = .ok ()) (hv : e.eval (ρ.view m) = some v)
    (hw : (e.width h).bits ≤ w.bits) : A (ρ.view t) (toR h w b e) (.of w) v := toR_at p.ty (view_scope p.eq) he hv hw
theorem span_at (p : Pre h ix sc ρ t m) {y : Slice} {r : Region} {n : Option Nat} (hy : y.off.wf h sc = .ok () ∧ y.len.wf h sc = .ok ())
    (hr : At (ρ.view m) y r) (hn : n.all (· == r.len) = true) : (span h top wr b n y).run keepAll ρ t = (pure (ρ.ptr r) : Comp Region) := by
  obtain ⟨a, o, l⟩ := r
  obtain ⟨rfl, h1, h2, h3⟩ := hr
  simp only [p.ap.size] at h1 h2 h3 hn
  have e1 := defined_eq (val_at (b := wr.any (reads · y.off)) p hy.1 h1 (le64 _)).ev
  have e2 := defined_eq (val_at (b := wr.any (reads · y.len)) p hy.2 h2 (le64 _)).ev
  have e3 := check_eq (decide_eq_true (show o ≤ (ρ.at y.a).len ∧ l ≤ (ρ.at y.a).len - o by omega))
  by_cases k : (isAll h y && (n.isNone || n == (h.arr y.a).size)) = true
  · simp only [span, Span.run, if_pos k]
    simp only [isAll, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.any_eq_true] at k
    obtain ⟨⟨k1, k2⟩, -⟩ := k
    rw [k1] at h1; cases h1
    have : l = (ρ.at y.a).len := by
      rcases k2 with k | ⟨n, k, k'⟩
      · rw [k] at h2; exact (Option.some.inj h2).symm.trans (p.ap.size _)
      · rw [k'] at h2; exact (Option.some.inj h2).symm.trans ((p.ty.size _ _ k).symm.trans (p.ap.size _))
    subst this; rfl
  · simp only [span, Span.run, if_neg k]
    cases n with
    | none => simp only [Option.elim, Ty.of] at e1 e2 ⊢; rw [e1, pure_bind, e2, pure_bind, e3, pure_bind]
    | some n =>
      obtain rfl : n = l := by simpa using hn
      simp only [Option.elim, Ty.of] at e1 ⊢; rw [e1, pure_bind, pure_bind, e3, pure_bind]
theorem whole_at (p : Pre h ix sc ρ t m) {a : Nat} (ha : isArr h a = .ok ()) :
    (span h top wr b none (whole a)).run keepAll ρ t = (pure (ρ.at a) : Comp Region) :=
  span_at p (y := whole a) (r := ⟨a, 0, (ρ.at a).len⟩) ⟨rfl, ha⟩
    ⟨rfl, rfl, congrArg some (p.ap.size a), by rw [p.ap.size, Nat.zero_add]; exact Nat.le_refl _⟩ rfl
theorem moved_at (p : Pre h ix sc ρ t m) {y z : Slice} {r q : Region} (hy : y.off.wf h sc = .ok () ∧ y.len.wf h sc = .ok ())
    (hz : z.off.wf h sc = .ok () ∧ z.len.wf h sc = .ok ()) (hr : At (ρ.view m) y r) (hq : At (ρ.view m) z q) (hl : r.len = q.len) (hn : y.a ≠ z.a) :
    moved keepAll ρ t (span h top wr true none y) (span h top wr false none z) = (pure (ρ.ptr r, copy (ρ.ptr r) (ρ.ptr q) t) : Comp _) := by
  unfold moved
  rw [span_at p hy hr rfl, pure_bind, span_at p hz hq rfl, pure_bind, check_eq (decide_eq_true ⟨hl, hn⟩), pure_bind]

theorem toS_grows (c : Stmt) : ∀ {sc : List Nat} {y : Nat}, y ∈ sc → y ∈ (toS h top mu sc c).2 := by
  induction c with
  | seq a b iha ihb => exact fun k => ihb (iha k)
  | set | reveal => exact C.grow_mem
  | call g b res x => cases x <;> first | exact id | exact C.grow_mem
  | _ => exact id
theorem leave_scope (c : Stmt) {sc0 : List Nat} : ∀ {sc : List Nat} {t : St}, InScope sc0 t m → (∀ y ∈ sc0, y ∈ sc) →
    InScope sc0 ((toS h top mu sc c).1.leave t) m := by
  induction c with
  | seq a b iha ihb => exact fun k hs => iha (ihb k fun y hy => toS_grows a (hs y hy)) hs
  | set | reveal => exact fun k hs => enter_scope k hs _
  | call g b res x =>
    intro sc t k hs
    cases x with
    | none => exact k
    | some x => exact enter_scope k hs _
  | commit y z => intro sc t k _; simp only [toS]; split <;> exact k
  | _ => exact fun k _ => k
theorem toS_scope (c : Stmt) : ∀ {ix sc sc' : List Nat}, c.wf h top ix sc = .ok sc' → (toS h b mu sc c).2 = sc' := by
  induction c with
  | seq a b iha ihb => intro _ _ _ hc; obtain ⟨_, h1, h2⟩ := bind_ok.1 hc; simp only [toS, iha h1, ihb h2]
  | set | reveal => intro _ _ _ hc; obtain ⟨_, _, h2⟩ := bind_ok.1 hc; exact (C.assign_grow h2).1.symm
  | call g b res x =>
    intro _ _ _ hc
    simp only [Stmt.wf, bind_ok, need_ok, exists_unit] at hc
    obtain ⟨-, _, -, -, -, -, -, h2⟩ := hc
    cases x with
    | none => exact pure_ok.1 h2
    | some x => exact (C.assign_grow h2).1.symm
  | _ => intro _ _ _ hc; simp only [Stmt.wf, bind_ok, pure_ok, need_ok, exists_unit] at hc; simp only [toS]; grind

/-- The claim on a statement. -/
def Claim (O : Oracle) (c : Stmt) : Prop := ∀ {h : Head} {top : Bool} {mu ix sc sc' : List Nat} {ρ : Places} {t m : St},
  c.wf h top ix sc = .ok sc' → Pre h ix sc ρ t m →
    Sim ((toS h top mu sc c).1.run (askO O) keepAll top ρ t) (hexec (askO O) keepAll c ρ m) (After ix sc' m)
theorem Claim.pre {c : Stmt} (k : Claim O c) (hc : c.wf h top ix sc = .ok sc') (p : Pre h ix sc ρ t m) :
    Sim ((toS h top mu sc c).1.run (askO O) keepAll top ρ t) (hexec (askO O) keepAll c ρ m) fun t' m' => Pre h ix sc' ρ t' m' ∧ Keep ix m m' :=
  (k hc p).and (hexec_keeps hc p) fun _ _ a q => ⟨⟨q.1, q.2, a.1, a.2.1.trans p.nv, fun i hi => wf_grows c hc i (p.sub i hi)⟩, a.2⟩

theorem loop_sim {c : Stmt} (ih : Claim O c) {i : Nat} (hc : c.wf h top (i :: ix) (i :: sc) = .ok sc') (h2 : i ∉ sc) (h3 : (h.var i).w = .u64) :
    ∀ (r k : Nat) (t m' : St), k + r ≤ 2 ^ 64 → Pre h ix sc ρ t m' → Keep ix m m' →
      Sim (loop (fun k s => do pure ((toS h top mu (i :: sc) c).1.leave (← (toS h top mu (i :: sc) c).1.run (askO O) keepAll top ρ (s.set i k)))) r k t)
        (loop (fun k s => hexec (askO O) keepAll c ρ (s.set i k)) r k m') (After ix sc m) := by
  intro r
  induction r with
  | zero => exact fun _ _ _ _ p kp => .pure ⟨p.eq, kp⟩
  | succ r ihr =>
    intro k t m' hk p kp
    have lt : k < (h.var i).w.lim := h3 ▸ (show k < 2 ^ 64 by omega)
    refine Sim.bind (Sim.post (P := fun t' m'' => Pre h ix sc ρ t' m'' ∧ Keep ix m m'') (ih.pre hc (p.set lt (p.eq.set i k))) fun t' m'' a => ?_)
      fun t' m'' a => ihr (k + 1) t' m'' (by omega) a.1 a.2
    have l := leave_scope c (sc := i :: sc) (h := h) (top := top) (mu := mu) (a.1.eq.mono (wf_grows c hc)) fun _ => id
    exact ⟨⟨a.1.ap, a.1.ty, l.mono fun _ => List.mem_cons_of_mem _, a.1.nv, p.sub⟩,
      kp.trans ((Keep.set fun z => h2 (p.sub i z)).trans ⟨a.2.1, fun j hj => a.2.2 j (List.mem_cons_of_mem _ hj)⟩)⟩

theorem pass_ok (ht : Typed h s) (hs : InScope sc t s) : ∀ {es : List Expr} {vs : List Nat} (vars : List Var), Each (fun e v => e.eval s = some v) es vs →
    es.length ≤ vars.length → (∀ z ∈ es.zip vars, z.1.wf h sc = .ok () ∧ narrower h z.1 z.2.w = .ok ()) →
    E.pass t (((vars.take es.length).map (Ty.of ·.w)).map (·, false)) ((es.zip vars).map fun (e, v) => toR h v.w false e) = some vs ∧
      ∀ j d, vs.getD j 0 < (vars.getD j d).w.lim
  | _, _, _, .nil, _, _ => ⟨pass_nil, fun _ _ => lim_pos _⟩
  | _, _, [], .cons .., hl, _ => nomatch hl
  | _, _, v :: vars, .cons p q, hl, hz => by
    have k := hz _ List.mem_cons_self
    have r := toR_at (q := false) ht hs k.1 p (narrow_le k.2)
    have ih := pass_ok ht hs vars q (Nat.le_of_succ_le_succ hl) fun z m => hz z (List.mem_cons_of_mem _ m)
    exact ⟨pass_cons r.ev ih.1, fun j d => by cases j with | zero => exact of_lim _ ▸ r.lt | succ j => exact ih.2 j d⟩
theorem spans_ok (p : Pre h ix sc ρ t m) : ∀ {ys : List Slice} {rs : List Region} (ps : List Arr), Each (At (ρ.view m)) ys rs → ys.length = ps.length →
    (∀ z ∈ ys.zip ps, z.1.wf h sc z.2.w z.2.out = .ok ()) → (∀ z ∈ ps.zip (rs.map (·.len)), z.1.size.all (· == z.2) = true) →
    Each (fun y r => Span.run keepAll ρ t y = (pure r : Comp Region)) ((ys.zip ps).map fun (y, p) => span h top wr p.out p.size y) (rs.map ρ.ptr)
  | _, _, _, .nil, _, _, _ => .nil
  | _, _, [], .cons .., hl, _, _ => nomatch hl
  | _, _, _ :: ps, .cons q k, hl, hz, hf =>
    have w := slice_ok (hz _ List.mem_cons_self)
    .cons (span_at p ⟨w.1, w.2.1⟩ q (hf _ List.mem_cons_self))
      (spans_ok p ps k (Nat.succ.inj hl) (fun z m => hz z (List.mem_cons_of_mem _ m)) fun z m => hf z (List.mem_cons_of_mem _ m))

end Threshold.Lang.Rust
