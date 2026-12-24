import Lang.CTimeA
/-! Two runs of the printed tree beside two runs of the semantics: expressions, spans, loops. -/
namespace MlDsa.Lang.C
variable {O : Oracle} {f : Ev → Ev} {h : Head} {l top : Bool} {ix sc sc' : List Nat} {ρ : Places} {t t' m m' : St}

structure Two (h : Head) (l : Bool) (ix sc : List Nat) (ρ : Places) (t t' m m' : St) : Prop where
  p : Pre h ix sc ρ t m
  p' : Pre h ix sc ρ t' m'
  lo : Low (h.env l) (ρ.view m) (ρ.view m')
  n : m.arrs.size = m'.arrs.size
abbrev run (O : Oracle) (h : Head) (sc : List Nat) (c : Stmt) (top : Bool) (ρ : Places) (t : St) : Comp St :=
  (toS h sc c).1.exec (askO O) keepAll top ρ t
abbrev sem (O : Oracle) (c : Stmt) (ρ : Places) (m : St) : Comp St := hexec (askO O) keepAll c ρ m
/-- The claim on a statement. -/
def Times (O : Oracle) (f : Ev → Ev) (c : Stmt) : Prop :=
  ∀ {h : Head} {l top : Bool} {ix sc sc' : List Nat} {ρ : Places} {t t' m m' : St}, c.wf h top ix sc = .ok sc' → c.ok (h.env l) = true →
    Two h l ix sc ρ t t' m m' → Good (sem O c ρ m) (sem O c ρ m') → Upto f (run O h sc c top ρ t) (run O h sc c top ρ t') fun _ _ => True

theorem run_result {c : Stmt} (hc : c.wf h top ix sc = .ok sc') (p : Pre h ix sc ρ t m) (n : .fault ∉ ((sem O c ρ m).run.run []).2) (a : Events) :
    match ((sem O c ρ m).run.run []).1, ((run O h sc c top ρ t).run.run a).1 with
    | some k, some u => Pre h ix sc' ρ u k ∧ Keep ix m k | none, none => True | _, _ => False := by
  have k := Claim.pre (claim (O := O) c) hc p [] nofun
  have q := rel_exec relLeak relLeak_emit (fun q => relLeak.pure (O q)) (toS h sc c).1 top ρ t []
  have ap : App (run O h sc c top ρ t) := rel_exec relAppend relAppend_all (fun q => relAppend.pure (O q)) _ top ρ t
  have e : ((run O h sc c top ρ t).run.run a).1 = (((toS h sc c).1.run (askO O) keepAll top ρ t).run.run (noLeak [])).1 := by
    rw [ap.run, ← exec_quiet]
    exact (congrArg Prod.fst q).symm
  rw [e]
  revert k n
  rcases (hexec (askO O) keepAll c ρ m).run.run [] with ⟨_ | b, u⟩
  · intro n k; rw [show (_ : Option St) = none from congrArg Prod.fst (k.resolve_left n)]; trivial
  · intro _ ⟨_, a, k1, k2⟩; rw [show (_ : Option St) = some a from congrArg Prod.fst k1]; exact k2
theorem run_marks {c : Stmt} (hc : c.wf h top ix sc = .ok sc') (p : Pre h ix sc ρ t m) (n : .fault ∉ ((sem O c ρ m).run.run []).2) :
    noLeak ((run O h sc c top ρ t).run.run []).2 = noLeak ((sem O c ρ m).run.run []).2 := by
  have k := Claim.pre (claim (O := O) c) hc p [] nofun
  have q := rel_exec relLeak relLeak_emit (fun q => relLeak.pure (O q)) (toS h sc c).1 top ρ t []
  have e : noLeak ((run O h sc c top ρ t).run.run []).2 = (((toS h sc c).1.run (askO O) keepAll top ρ t).run.run (noLeak [])).2 := by
    rw [← exec_quiet]
    exact (congrArg Prod.snd q).symm
  rw [e]
  revert k n
  rcases (hexec (askO O) keepAll c ρ m).run.run [] with ⟨_ | b, u⟩
  · intro n k; exact congrArg Prod.snd (k.resolve_left n)
  · intro _ ⟨_, a, k1, _⟩; exact congrArg Prod.snd k1
theorem Times.post {c : Stmt} (hf : Keeps f) (k : Times O f c) (hc : c.wf h top ix sc = .ok sc') (ok : c.ok (h.env l) = true)
    (w : Two h l ix sc ρ t t' m m') (g : Good (sem O c ρ m) (sem O c ρ m')) :
    Upto f (run O h sc c top ρ t) (run O h sc c top ρ t') fun u u' => ∃ n n', Two h l ix sc' ρ u u' n n' ∧ Keep ix m n ∧ Keep ix m' n' ∧
      Ran (sem O c ρ m) (sem O c ρ m') n n' := fun a a' e => by
  refine (k hc ok w g a a' e).imp_left fun k => ⟨k.1, ?_⟩
  obtain ⟨n1, n2⟩ := g.start (App.hexec _ _ _) (App.hexec _ _ _)
  have ap : ∀ t, App (run O h sc c top ρ t) := app_exec _ top ρ
  have v := view_same hf (ap t) (ap t') e k.1 (run_marks hc w.p n1) (run_marks hc w.p' n2) n1 n2
  have r1 := run_result hc w.p n1 a
  have r2 := run_result hc w.p' n2 a'
  have t1 := Stmt.twin (O := O) c hc w.p.ap []
  have t2 := Stmt.twin (O := O) c hc w.p'.ap []
  have two := two_exec (O := O) hf ok w.lo (r := []) (r' := []) (t1.1 ▸ n1) (t2.1 ▸ n2) (by unfold full; rw [← t1.1, ← t2.1]; exact v)
  unfold full at two
  rw [← t1.1, ← t2.1] at two
  have t1 := t1.2; have t2 := t2.2; have two := two.2
  rcases e1 : ((hexec (askO O) keepAll c ρ m).run.run []).1 with _ | k1 <;> rcases e2 : ((hexec (askO O) keepAll c ρ m').run.run []).1 with _ | k2 <;>
    rw [e1] at t1 r1 <;> rw [e2] at t2 r2 <;>
    rcases e3 : ((exec (askO O) keepAll c (ρ.view m)).run.run []).1 with _ | s1 <;> rw [e3] at t1 two <;>
    rcases e4 : ((exec (askO O) keepAll c (ρ.view m')).run.run []).1 with _ | s2 <;> rw [e4] at t2 two <;>
    rcases e5 : ((run O h sc c top ρ t).run.run a).1 with _ | u <;> rw [e5] at r1 <;>
    rcases e6 : ((run O h sc c top ρ t').run.run a').1 with _ | u' <;> rw [e6] at r2 <;> first | trivial | exact r1.elim | exact r2.elim | exact t1.elim | exact t2.elim | exact two.elim | skip
  exact ⟨k1, k2, ⟨r1.1, r2.1, t1.1 ▸ t2.1 ▸ two, t1.2.n.trans (w.n.trans t2.2.n.symm)⟩, r1.2, r2.2, e1, e2, n1, n2⟩

theorem Two.same (w : Two h l ix sc ρ t t' m m') {e : Expr} {v v' : Nat} (k : e.pub (h.env l) = true) (hv : e.eval (ρ.view m) = some v)
    (hv' : e.eval (ρ.view m') = some v') : v = v' := by
  simp only [Expr.pub, Bool.and_eq_true, Bool.not_eq_true'] at k
  exact Option.some.inj (hv.symm.trans ((w.lo.eval _ k.2).trans hv'))
theorem Two.shows (w : Two h l ix sc ρ t t' m m') {e : Expr} {v v' : Nat} (he : e.wf h sc = .ok ()) (k : e.pub (h.env l) = true)
    (hv : e.eval (ρ.view m) = some v) (hv' : e.eval (ρ.view m') = some v') : (toC h true e).shows (ρ.view t) = (toC h true e).shows (ρ.view t') := by
  simp only [Expr.pub, Bool.and_eq_true, Bool.not_eq_true'] at k
  exact toC_shows w.p.ty w.p'.ty w.lo (view_scope w.p.eq) (view_scope w.p'.eq) he k.1 (fun _ => k.2) hv hv'
theorem Two.open (w : Two h l ix sc ρ t t' m m') {e : Expr} {v : Nat} (he : e.wf h sc = .ok ()) (k : e.pub (h.env l) = true)
    (hv : e.eval (ρ.view m) = some v) (hv' : e.eval (ρ.view m') = some v) :
    Same f ((toC h true e).open keepAll (ρ.view t)) ((toC h true e).open keepAll (ρ.view t')) fun p p' => p = v ∧ p' = v :=
  .open (w.shows he k hv hv') (toC_at w.p.ty (view_scope w.p.eq) he hv).u.ev (toC_at w.p'.ty (view_scope w.p'.eq) he hv').u.ev
theorem Two.region (w : Two h l ix sc ρ t t' m m') {y : Slice} {r r' : Region} (k : y.ok (h.env l) = true) (a : At (ρ.view m) y r)
    (a' : At (ρ.view m') y r') : r = r' := by
  rw [Slice.ok, Bool.and_eq_true] at k
  have := w.same k.1 a.2.1 a'.2.1; have := w.same k.2 a.2.2.1 a'.2.2.1; have := a.1.trans a'.1.symm
  cases r; cases r'; simp_all
theorem Same.place {n : String} {b : Bool} {off len : E} {r : Region}
    (h1 : Same f (off.open keepAll (ρ.view t)) (off.open keepAll (ρ.view t')) fun p p' => p = r.off ∧ p' = r.off)
    (h2 : Same f (len.open keepAll (ρ.view t)) (len.open keepAll (ρ.view t')) fun p p' => p = r.len ∧ p' = r.len) (h3 : r.off + r.len ≤ (ρ.at r.a).len) :
    Same f (Span.place keepAll ρ t ⟨n, r.a, off, len, b⟩) (Span.place keepAll ρ t' ⟨n, r.a, off, len, b⟩) fun p p' => p = ρ.ptr r ∧ p' = ρ.ptr r :=
  h1.bind fun _ _ ⟨e, e'⟩ => h2.bind fun _ _ ⟨k, k'⟩ => by
    subst e e' k k'
    have c := check_eq (decide_eq_true (show (0 : Int) ≤ r.off ∧ (0 : Int) ≤ r.len ∧ (r.off : Int) + r.len ≤ (ρ.at r.a).len by omega))
    exact .left c c (.pure ⟨rfl, rfl⟩)
theorem Two.span (w : Two h l ix sc ρ t t' m m') {y : Slice} {r : Region} {b : Bool} (hy : y.off.wf h sc = .ok () ∧ y.len.wf h sc = .ok ())
    (k : y.ok (h.env l) = true) (a : At (ρ.view m) y r) (a' : At (ρ.view m') y r) :
    Same f ((span h b y).place keepAll ρ t) ((span h b y).place keepAll ρ t') fun p p' => p = ρ.ptr r ∧ p' = ρ.ptr r := by
  rw [Slice.ok, Bool.and_eq_true] at k
  have := Same.place (f := f) (n := name (h.arr y.a).name) (b := b) (w.open hy.1 k.1 a.2.1 a'.2.1) (w.open hy.2 k.2 a.2.2.1 a'.2.2.1)
    (w.p.ap.size r.a ▸ a.2.2.2)
  rwa [a.1] at this
theorem Two.copied (w : Two h l ix sc ρ t t' m m') {y z : Slice} {r q : Region} (hy : y.off.wf h sc = .ok ())
    (hz : z.off.wf h sc = .ok () ∧ z.len.wf h sc = .ok ()) (ky : y.ok (h.env l) = true) (kz : z.ok (h.env l) = true)
    (a : At (ρ.view m) y r) (a' : At (ρ.view m') y r) (b : At (ρ.view m) z q) (b' : At (ρ.view m') z q) (hl : r.len = q.len)
    (hw : h.writable y.a = true) (hn : y.a ≠ z.a) :
    Same f (C.copied keepAll ρ t (C.span h true y) (C.span h true z)) (C.copied keepAll ρ t' (C.span h true y) (C.span h true z)) fun p p' =>
      p = (ρ.ptr r, copy (ρ.ptr r) (ρ.ptr q) t) ∧ p' = (ρ.ptr r, copy (ρ.ptr r) (ρ.ptr q) t') := by
  have s := w.span (f := f) (b := true) hz kz b b'
  rw [Slice.ok, Bool.and_eq_true] at ky kz
  have e := Same.place (f := f) (n := name (h.arr y.a).name) (b := true) (w.open hy ky.1 a.2.1 a'.2.1) (hl ▸ w.open hz.2 kz.2 b.2.2.1 b'.2.2.1)
    (w.p.ap.size r.a ▸ a.2.2.2)
  rw [a.1] at e
  have c := check_eq (apart_of fun x i k l =>
    w.p.ap.sep r.a q.a x i (a.1 ▸ hw) (a.1 ▸ b.1 ▸ hn) (ptr_has w.p.ap a.2.2.2 k).1 (ptr_has w.p.ap b.2.2.2 l).1)
  exact s.bind fun _ _ ⟨k, k'⟩ => e.bind fun _ _ ⟨j, j'⟩ => by subst k k' j j'; exact .left c c (.pure ⟨rfl, rfl⟩)

theorem rounds_same {c : Stmt} (hf : Keeps f) (ih : Times O f c) {i u : Nat} {n : String} {hi : E} (hc : c.wf h top (i :: ix) (i :: sc) = .ok sc')
    (ok : c.ok (h.env l) = true) (h1 : i < h.vars.length) (h2 : i ∉ sc) (h3 : (h.var i).w = .u64) (hu : u < 2 ^ 64)
    (hhi : ∀ t m, Pre h ix sc ρ t m → (∃ ty, U (ρ.view t) hi ty u) ∧ hi.shows (ρ.view t) = []) :
    ∀ (r k : Nat) (t t' m m' : St), r = u - k → k < 2 ^ 64 → Two h l ix sc ρ t t' m m' → t.var i = k → t'.var i = k →
      Good (loop (fun k s => sem O c ρ (s.set i k)) r k m) (loop (fun k s => sem O c ρ (s.set i k)) r k m') →
      Upto f (rounds keepAll i (fun s => (E.bin .lt (.var n .u64 i) hi).open keepAll (ρ.view s))
          (fun s => do pure ((toS h (i :: sc) c).1.leave (← run O h (i :: sc) c top ρ s))) k t)
        (rounds keepAll i (fun s => (E.bin .lt (.var n .u64 i) hi).open keepAll (ρ.view s))
          (fun s => do pure ((toS h (i :: sc) c).1.leave (← run O h (i :: sc) c top ρ s))) k t') fun _ _ => True := by
  have test : ∀ {k t t' m m'}, k < 2 ^ 64 → Two h l ix sc ρ t t' m m' → t.var i = k → t'.var i = k →
      Same f ((E.bin .lt (.var n .u64 i) hi).open keepAll (ρ.view t)) ((E.bin .lt (.var n .u64 i) hi).open keepAll (ρ.view t'))
        fun p p' => p = bit (k < u) ∧ p' = bit (k < u) := fun {k t t' m m'} hk w hv hv' => by
    obtain ⟨⟨_, a⟩, b⟩ := hhi t m w.p
    obtain ⟨⟨_, a'⟩, b'⟩ := hhi t' m' w.p'
    have c := U.var (s := ρ.view t) (n := n) (t := .u64) (by decide) hv hk
    have c' := U.var (s := ρ.view t') (n := n) (t := .u64) (by decide) hv' hk
    exact .open (by simp only [E.shows, b, b', a.ev, a'.ev, c.ev, c'.ev]) (c.cmp a (.inl ⟨rfl, .rfl⟩)).ev (c'.cmp a' (.inl ⟨rfl, .rfl⟩)).ev
  have app : ∀ r k s, App (loop (fun k s => sem O c ρ (s.set i k)) r k s) := relAppend.loop fun _ _ => App.hexec _ _ _
  have enter : ∀ {k t m}, Pre h ix sc ρ t m → t.var i = k → InScope (i :: sc) t (m.set i k) := fun {k t m} p hv =>
    ⟨p.eq.arrs, p.eq.nv.trans size_wr.symm, fun y hy => by
      rcases List.mem_cons.1 hy with rfl | hy
      · rw [var_set (p.nv ▸ h1), hv]
      · exact (p.eq.var y hy).trans (rd_wr_ne (a := m.vars) (i := i) (j := y) fun e => h2 (e ▸ hy)).symm⟩
  have leave : ∀ {k t m u n}, Pre h ix sc ρ t m → Pre h (i :: ix) sc' ρ u n → Keep (i :: ix) (m.set i k) n → ∀ v,
      Pre h ix sc ρ (((toS h (i :: sc) c).1.leave u).set i v) n ∧ ((toS h (i :: sc) c).1.leave u).var i = k ∧
        (((toS h (i :: sc) c).1.leave u).set i v).var i = v := fun p a b v => by
    have q := leave_scope c (sc := i :: sc) (h := h) (a.eq.mono (wf_grows c hc)) fun _ => id
    exact ⟨⟨a.ap, a.ty, junk_scope (q.mono fun _ => List.mem_cons_of_mem _) h2, a.nv, p.sub⟩,
      (q.var i List.mem_cons_self).trans ((b.2 i List.mem_cons_self).trans (var_set (p.nv ▸ h1))), var_set (q.nv ▸ a.nv ▸ h1)⟩
  intro r
  induction r with
  | zero =>
    intro k t t' m m' e hk w hv hv' _
    rw [rounds.eq_1 (s := t), rounds.eq_1 (s := t')]
    refine (test hk w hv hv').on fun _ _ ⟨a, a'⟩ => ?_
    rw [a, a', bit_neg (by omega), if_pos (by decide), if_pos (by decide)]
    exact .pure trivial
  | succ r ihr =>
    intro k t t' m m' e hk w hv hv' g
    rw [rounds.eq_1 (s := t), rounds.eq_1 (s := t')]
    refine (test hk w hv hv').on fun _ _ ⟨a, a'⟩ => ?_
    rw [a, a', bit_pos (by omega), if_neg (by decide), if_neg (by decide)]
    simp only [bind_assoc, pure_bind]
    refine (ih.post hf hc ok ⟨w.p.set (h3 ▸ hk) (enter w.p hv), w.p'.set (h3 ▸ hk) (enter w.p' hv'), w.lo.set i fun _ => rfl, w.n⟩
      (g.first (app r _) (app r _))).on fun u u' ⟨n, n', w', k1, k2, ran⟩ => ?_
    have a := leave w.p w'.p k1 (k + 1)
    have a' := leave w.p' w'.p' k2 (k + 1)
    rw [if_pos ⟨a.2.1, by omega⟩, if_pos ⟨a'.2.1, by omega⟩]
    exact ihr (k + 1) _ _ n n' (by omega) (by omega) ⟨a.1, a'.1, w'.lo, w'.n⟩ a.2.2 a'.2.2 (g.next (App.hexec _ _ _) (App.hexec _ _ _) ran)

end MlDsa.Lang.C
