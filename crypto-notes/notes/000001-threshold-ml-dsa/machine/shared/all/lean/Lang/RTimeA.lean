import Lang.RRun
import Lang.RShow
import Lang.CTime
/-! Two runs of the printed tree beside two runs of the semantics: expressions, borrows, loops. -/
namespace Threshold.Lang.Rust
open C (Sim Quiet At Each Pre Keep After view_scope junk_scope check_eq assign_grow copy_scope copy_self App Good Ran Two sem two_exec V)
variable {O : Oracle} {f : Ev Store → Ev Bytes} {h g : Head} {l top b q : Bool} {mu ix sc sc' wr : List Nat} {ρ : Places}
  {t t' m m' : St}

abbrev run (O : Oracle) (h : Head) (mu sc : List Nat) (c : Stmt) (top : Bool) (ρ : Places) (t : St) : Comp St :=
  (toS h top mu sc c).1.exec (askO O) keepAll top ρ t
/-- The claim on a statement. -/
def Times (O : Oracle) (f : Ev Store → Ev Bytes) (c : Stmt) : Prop :=
  ∀ {h : Head} {l top : Bool} {mu ix sc sc' : List Nat} {ρ : Places} {t t' m m' : St}, c.wf h top ix sc = .ok sc' → c.ok (h.env l) = true →
    Two h l ix sc ρ t t' m m' → Good f (sem O c ρ m) (sem O c ρ m') → C.Same f (run O h mu sc c top ρ t) (run O h mu sc c top ρ t') fun _ _ => True

theorem run_result {c : Stmt} (hc : c.wf h top ix sc = .ok sc') (p : Pre h ix sc ρ t m) (n : .fault ∉ ((sem O c ρ m).run.run []).2) (a : Events) :
    match ((sem O c ρ m).run.run []).1, ((run O h mu sc c top ρ t).run.run a).1 with
    | some k, some u => Pre h ix sc' ρ u k ∧ Keep ix m k | none, none => True | _, _ => False := by
  have k := Claim.pre (mu := mu) (claim (O := O) c) hc p [] nofun
  have q := rel_exec relLeak relLeak_emit (fun q => relLeak.pure (O q)) (toS h top mu sc c).1 top ρ t []
  have ap : App (run O h mu sc c top ρ t) := rel_exec relAppend relAppend_all (fun q => relAppend.pure (O q)) _ top ρ t
  have e : ((run O h mu sc c top ρ t).run.run a).1 = (((toS h top mu sc c).1.run (askO O) keepAll top ρ t).run.run (noLeak [])).1 := by
    rw [ap.run, ← exec_quiet]
    exact (congrArg Prod.fst q).symm
  rw [e]
  revert k n
  rcases (hexec (askO O) keepAll c ρ m).run.run [] with ⟨_ | b, u⟩
  · intro n k; rw [show (_ : Option St) = none from congrArg Prod.fst (k.resolve_left n)]; trivial
  · intro _ ⟨_, a, k1, k2⟩; rw [show (_ : Option St) = some a from congrArg Prod.fst k1]; exact k2
theorem Times.post {c : Stmt} (hf : Keeps f) (k : Times O f c) (hc : c.wf h top ix sc = .ok sc') (ok : c.ok (h.env l) = true)
    (w : Two h l ix sc ρ t t' m m') (g : Good f (sem O c ρ m) (sem O c ρ m')) :
    C.Same f (run O h mu sc c top ρ t) (run O h mu sc c top ρ t') fun u u' => ∃ n n', Two h l ix sc' ρ u u' n n' ∧ Keep ix m n ∧ Keep ix m' n' ∧
      Ran f (sem O c ρ m) (sem O c ρ m') n n' := fun a a' e => by
  refine ⟨(k hc ok w g a a' e).1, ?_⟩
  obtain ⟨n1, n2, r, r', v⟩ := g.start (App.hexec _ _ _) (App.hexec _ _ _)
  have r1 := run_result (mu := mu) hc w.p n1 a
  have r2 := run_result (mu := mu) hc w.p' n2 a'
  have t1 := Stmt.twin (O := O) c hc w.p.ap []
  have t2 := Stmt.twin (O := O) c hc w.p'.ap []
  have two := two_exec (O := O) hf ok w.lo (r := r) (r' := r') (t1.1 ▸ n1) (t2.1 ▸ n2) (by unfold full; rw [← t1.1, ← t2.1]; exact v)
  unfold full at two
  rw [← t1.1, ← t2.1] at two
  have t1 := t1.2; have t2 := t2.2; have v := two.1; have two := two.2
  rcases e1 : ((hexec (askO O) keepAll c ρ m).run.run []).1 with _ | k1 <;> rcases e2 : ((hexec (askO O) keepAll c ρ m').run.run []).1 with _ | k2 <;>
    rw [e1] at t1 r1 <;> rw [e2] at t2 r2 <;>
    rcases e3 : ((exec (askO O) keepAll c (ρ.view m)).run.run []).1 with _ | s1 <;> rw [e3] at t1 two <;>
    rcases e4 : ((exec (askO O) keepAll c (ρ.view m')).run.run []).1 with _ | s2 <;> rw [e4] at t2 two <;>
    rcases e5 : ((run O h mu sc c top ρ t).run.run a).1 with _ | u <;> rw [e5] at r1 <;>
    rcases e6 : ((run O h mu sc c top ρ t').run.run a').1 with _ | u' <;> rw [e6] at r2 <;> first | trivial | exact r1.elim | exact r2.elim | exact t1.elim | exact t2.elim | exact two.elim | skip
  exact ⟨k1, k2, ⟨r1.1, r2.1, t1.1 ▸ t2.1 ▸ two, t1.2.n.trans (w.n.trans t2.2.n.symm)⟩, r1.2, r2.2, e1, e2, n1, n2, v⟩

theorem same_tell {k k' : List (Option Nat)} (e : k = k') : C.Same f (tell keepAll k : Comp Unit) (tell keepAll k') fun _ _ => True := e ▸ C.Same.emit rfl
theorem same_open {s s' : St} {e : E} {T : Ty} {v : Nat} (k : e.shows s = e.shows s') (h1 : e.eval s T = some v) (h2 : e.eval s' T = some v) :
    C.Same f (e.open keepAll s T) (e.open keepAll s' T) fun p p' => p = v ∧ p' = v :=
  (same_tell (by rw [k, h1, h2])).bind fun _ _ _ => by rw [defined_eq h1, defined_eq h2]; exact .pure ⟨rfl, rfl⟩
theorem two_shows (w : Two h l ix sc ρ t t' m m') {e : Expr} {u : W} {v v' : Nat} (he : e.wf h sc = .ok ()) (k : e.ok (h.env l) = true)
    (hv : e.eval (ρ.view m) = some v) (hv' : e.eval (ρ.view m') = some v') (hw : (e.width h).bits ≤ u.bits) :
    (toR h u q e).shows (ρ.view t) = (toR h u q e).shows (ρ.view t') :=
  toR_shows w.p.ty w.p'.ty w.lo (view_scope w.p.eq) (view_scope w.p'.eq) he k hv hv' hw
theorem two_open (w : Two h l ix sc ρ t t' m m') {e : Expr} {v : Nat} (he : e.wf h sc = .ok ()) (k : e.pub (h.env l) = true)
    (hv : e.eval (ρ.view m) = some v) (hv' : e.eval (ρ.view m') = some v) :
    C.Same f ((toR h .u64 q e).open keepAll (ρ.view t) .u64) ((toR h .u64 q e).open keepAll (ρ.view t') .u64) fun p p' => p = v ∧ p' = v :=
  same_open (two_shows w he (Bool.and_eq_true_iff.1 k).1 hv hv' (le64 _)) (val_at w.p he hv (le64 _)).ev (val_at w.p' he hv' (le64 _)).ev
theorem two_store (w : Two h l ix sc ρ t t' m m') {e : Expr} {u : W} {v v' x x' : Nat} {same : Expr → Expr → Bool} (he : e.wf h sc = .ok ())
    (ok : e.ok (h.env l) = true) (hv : e.eval (ρ.view m) = some v) (hv' : e.eval (ρ.view m') = some v') (hw : (e.width h).bits ≤ u.bits)
    (hx : ∀ a b, same a b = true → x < u.lim ∧ a.eval (ρ.view m) = some x) (hx' : ∀ a b, same a b = true → x' < u.lim ∧ a.eval (ρ.view m') = some x') :
    C.Same f (store keepAll (ρ.view t) (.of u) x (update h u same e).1 (update h u same e).2)
      (store keepAll (ρ.view t') (.of u) x' (update h u same e).1 (update h u same e).2) fun _ _ => True := by
  refine (same_tell ?_).bind fun _ _ _ => by
    rw [defined_eq (update_at w.p.ty (view_scope w.p.eq) he hv hw hx), defined_eq (update_at w.p'.ty (view_scope w.p'.eq) he hv' hw hx')]
    exact .pure trivial
  have plain := two_shows (q := false) w he ok hv hv' hw
  unfold update
  split
  · rename_i op v a c
    split
    · rename_i k
      simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq] at k
      obtain ⟨⟨⟨⟨k1, k2⟩, k3⟩, rfl⟩, k5⟩ := k
      simp only [Expr.wf, bind_ok, exists_unit] at he
      simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv hv'
      obtain ⟨_, -, y, hy, -⟩ := hv; obtain ⟨_, -, y', hy', -⟩ := hv'
      have n : (c.width h).bits ≤ v.bits := by simpa [k3] using narrow_le he.2.2.2
      rw [Expr.ok, Bool.and_eq_true] at ok
      obtain ⟨ok, wd⟩ := ok
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_imp] at ok
      simp only [Option.elim, two_shows w he.2.1 ok.1.1.2 hy hy' n, (val_at w.p he.2.1 hy n).ev, (val_at w.p' he.2.1 hy' n).ev]
      congr 1
      cases op <;> first | rfl | (exact absurd k1 (by decide)) | (exact absurd k3 (by decide)) | (exact absurd rfl k2) | skip
      case mul =>
        cases v <;> first | rfl | skip
        have wd := Bool.and_eq_true_iff.1 (show (_ && _) = true from wd)
        have p := w.lo.upper wd.1; have q := w.lo.upper wd.2
        rw [(hx _ _ k5).2, (hx' _ _ k5).2] at p; rw [hy, hy'] at q
        show [some (x / 2 ^ 32), some (y / 2 ^ 32)] = [some (x' / 2 ^ 32), some (y' / 2 ^ 32)]
        rw [show x / 2 ^ 32 = x' / 2 ^ 32 from p, show y / 2 ^ 32 = y' / 2 ^ 32 from q]
      all_goals rw [low_same w.lo (ok.1.2 rfl) (hx _ _ k5).2 (hx' _ _ k5).2, low_same w.lo (ok.2 rfl) hy hy']
    · exact congrArg (· ++ []) plain
  · exact congrArg (· ++ []) plain
theorem two_span (w : Two h l ix sc ρ t t' m m') {y : Slice} {r : Region} {n : Option Nat} (hy : y.off.wf h sc = .ok () ∧ y.len.wf h sc = .ok ())
    (k : y.ok (h.env l) = true) (a : At (ρ.view m) y r) (a' : At (ρ.view m') y r) (hn : n.all (· == r.len) = true) :
    C.Same f ((span h top wr b n y).place keepAll ρ t) ((span h top wr b n y).place keepAll ρ t') fun p p' => p = ρ.ptr r ∧ p' = ρ.ptr r := by
  rw [Slice.ok, Bool.and_eq_true] at k
  have e1 := two_open (f := f) (q := wr.any (reads · y.off)) w hy.1 k.1 a.2.1 a'.2.1
  have e2 := two_open (f := f) (q := wr.any (reads · y.len)) w hy.2 k.2 a.2.2.1 a'.2.2.1
  have z := span_at (top := top) (wr := wr) (b := b) w.p hy a hn
  obtain ⟨c, o, n'⟩ := r
  obtain ⟨rfl, -, -, h3⟩ := a
  have h3 : o + n' ≤ (ρ.at y.a).len := w.p.ap.size _ ▸ h3
  have e3 := check_eq (decide_eq_true (show o ≤ (ρ.at y.a).len ∧ n' ≤ (ρ.at y.a).len - o by omega))
  by_cases k : (isAll h y && (n.isNone || n == (h.arr y.a).size)) = true
  · simp only [span, Span.run, Span.place, if_pos k] at z ⊢
    have z : ρ.at y.a = _ := Option.some.inj (congrArg (fun c : Comp Region => (c.run.run []).1) z)
    exact .pure ⟨z, z⟩
  · simp only [span, Span.place, if_neg k]
    cases n with
    | none => exact e1.bind fun _ _ ⟨p, p'⟩ => e2.bind fun _ _ ⟨j, j'⟩ => by subst p p' j j'; exact .left e3 e3 (.pure ⟨rfl, rfl⟩)
    | some n =>
      obtain rfl : n = n' := by simpa using hn
      exact e1.bind fun _ _ ⟨p, p'⟩ => by subst p p'; exact .left rfl rfl (.left e3 e3 (.pure ⟨rfl, rfl⟩))
theorem whole_same {a : Nat} {u u' : St} : C.Same f ((span h top wr b none (whole a)).place keepAll ρ u) ((span h top wr b none (whole a)).place keepAll ρ u')
    fun p p' => p = ρ.at a ∧ p' = ρ.at a := by
  have k : (isAll h (whole a) && ((none : Option Nat).isNone || none == (h.arr (whole a).a).size)) = true := by simp [isAll, whole]
  simp only [span, Span.place, if_pos k]; exact .pure ⟨rfl, rfl⟩
theorem two_copied (w : Two h l ix sc ρ t t' m m') {y z : Slice} {r c : Region} (hy : y.off.wf h sc = .ok () ∧ y.len.wf h sc = .ok ())
    (hz : z.off.wf h sc = .ok () ∧ z.len.wf h sc = .ok ()) (ky : y.ok (h.env l) = true) (kz : z.ok (h.env l) = true)
    (a : At (ρ.view m) y r) (a' : At (ρ.view m') y r) (d : At (ρ.view m) z c) (d' : At (ρ.view m') z c) (hl : r.len = c.len) (hn : y.a ≠ z.a) :
    C.Same f (copied keepAll ρ t (span h top wr true none y) (span h top wr false none z)) (copied keepAll ρ t' (span h top wr true none y) (span h top wr false none z))
      fun p p' => p = (ρ.ptr r, copy (ρ.ptr r) (ρ.ptr c) t) ∧ p' = (ρ.ptr r, copy (ρ.ptr r) (ρ.ptr c) t') :=
  (two_span w hy ky a a' rfl).bind fun _ _ ⟨k, k'⟩ => (two_span w hz kz d d' rfl).bind fun _ _ ⟨j, j'⟩ => by
    subst k k' j j'; exact .left (check_eq (decide_eq_true ⟨hl, hn⟩)) (check_eq (decide_eq_true ⟨hl, hn⟩)) (.pure ⟨rfl, rfl⟩)
theorem loop_same {c : Stmt} (hf : Keeps f) (ih : Times O f c) {i : Nat} (hc : c.wf h top (i :: ix) (i :: sc) = .ok sc')
    (ok : c.ok (h.env l) = true) (h3 : (h.var i).w = .u64) : ∀ (r k : Nat) (t t' m m' : St), k + r ≤ 2 ^ 64 → Two h l ix sc ρ t t' m m' →
      Good f (loop (fun k s => sem O c ρ (s.set i k)) r k m) (loop (fun k s => sem O c ρ (s.set i k)) r k m') →
      C.Same f (loop (fun k s => do pure ((toS h top mu (i :: sc) c).1.leave (← run O h mu (i :: sc) c top ρ (s.set i k)))) r k t)
        (loop (fun k s => do pure ((toS h top mu (i :: sc) c).1.leave (← run O h mu (i :: sc) c top ρ (s.set i k)))) r k t') fun _ _ => True := by
  have app : ∀ r k s, App (loop (fun k s => sem O c ρ (s.set i k)) r k s) := relAppend.loop fun _ _ => App.hexec _ _ _
  have leave : ∀ {t m u n}, Pre h ix sc ρ t m → Pre h (i :: ix) sc' ρ u n → Pre h ix sc ρ ((toS h top mu (i :: sc) c).1.leave u) n := fun p a =>
    ⟨a.ap, a.ty, (leave_scope c (sc := i :: sc) (a.eq.mono (wf_grows c hc)) fun _ => id).mono fun _ => List.mem_cons_of_mem _, a.nv, p.sub⟩
  intro r
  induction r with
  | zero => exact fun _ _ _ _ _ _ _ _ => .pure trivial
  | succ r ihr =>
    intro k t t' m m' hk w g
    have lt : k < (h.var i).w.lim := h3 ▸ (show k < 2 ^ 64 by omega)
    simp only [loop, bind_assoc, pure_bind]
    exact (ih.post hf hc ok ⟨w.p.set lt (w.p.eq.set i k), w.p'.set lt (w.p'.eq.set i k), w.lo.set i fun _ => rfl, w.n⟩
      (g.first (app r _) (app r _))).bind fun u u' ⟨n, n', w', _, _, ran⟩ =>
        ihr (k + 1) _ _ n n' (by omega) ⟨leave w.p w'.p, leave w.p' w'.p', w'.lo, w'.n⟩ (g.next (App.hexec _ _ _) (App.hexec _ _ _) ran)

end Threshold.Lang.Rust
