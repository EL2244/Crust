import Lang.CTimeC
/-! What the printed C shows depends on public data only. -/
namespace Threshold.Lang.C
variable {O : Oracle} {f : Ev Store → Ev Bytes}

theorem app_pure {β : Type} (b : β) (_ : Unit) : App (pure b : Comp β) := relAppend.opt.pure b

theorem times (kf : Keeps f) (c : Stmt) : Times O f c := by
  induction c with
  | skip => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; exact .pure trivial
  | stop =>
    intro _ _ _ _ _ _ _ _ _ _ _ hc _ _ _
    simp only [Stmt.wf, bind_ok, need_ok, exists_unit] at hc
    exact .left (check_eq hc.1) (check_eq hc.1) .stop
  | seq a b iha ihb =>
    intro _ _ _ _ _ _ _ _ _ _ _ hc ok w G
    obtain ⟨_, h1, h2⟩ := bind_ok.1 hc
    rw [Stmt.ok, Bool.and_eq_true] at ok
    simp only [run, toS, S.exec, toS_scope a h1]
    exact (iha.post kf h1 ok.1 w (G.first (fun _ => App.hexec _ _ _) fun _ => App.hexec _ _ _)).bind fun _ _ ⟨_, _, w', _, _, r⟩ =>
      ihb h2 ok.2 w' (G.next (App.hexec _ _ _) (App.hexec _ _ _) r)
  | set x e =>
    intro h _ _ ix sc _ ρ t t' m m' hc ok w G
    obtain ⟨_, h1, h2⟩ := bind_ok.1 hc
    obtain ⟨rfl, -, b2, b3⟩ := assign_grow h2
    rw [Stmt.ok, Bool.and_eq_true] at ok
    obtain ⟨v, v', hv, hv', -⟩ := G.right (Quiet.value _ e) (Quiet.value _ e)
    have up : ∀ {t m v}, Pre h ix sc ρ t m → e.eval (ρ.view m) = some v → stored (ρ.view ((obj h sc x).enter t)) (.of (h.var x).w) (t.var x)
        (update h (h.var x).w (fun a => sc.contains x && (Expr.var x).eqv a) e).1 (update h (h.var x).w (fun a => sc.contains x && (Expr.var x).eqv a) e).2 =
        some (v : Int) := fun {t m v} p hv => by
      refine update_at p.ty (view_scope (enter_scope p.eq (fun _ => id) x)) h1 hv b3 fun a k => ?_
      rw [Bool.and_eq_true] at k
      have e : t.var x = m.var x := p.eq.var x (by simpa using k.1)
      exact ⟨e ▸ p.ty.var x, (eqv_eval k.2).trans (congrArg some e.symm)⟩
    have s := update_shows (w := (h.var x).w) (same := fun a => sc.contains x && (Expr.var x).eqv a) w.p.ty w.p'.ty w.lo
      (view_scope (enter_scope (h := h) w.p.eq (fun _ => id) x)) (view_scope (enter_scope (h := h) w.p'.eq (fun _ => id) x)) h1 ok.1 hv hv'
    exact (Same.store s.1 s.2 (up w.p hv) (up w.p' hv')).bind fun _ _ _ => .pure trivial
  | put a i e =>
    intro h _ _ ix sc _ ρ t t' m m' hc ok w G
    simp only [Stmt.wf, bind_ok, pure_ok, exists_unit] at hc
    obtain ⟨h1, h2, rfl⟩ := hc
    simp only [Stmt.ok, Bool.and_eq_true] at ok
    obtain ⟨j, j', hj, hj', G⟩ := G.right (Quiet.shown _ i) (Quiet.shown _ i)
    obtain rfl := w.same ok.1.1 hj hj'
    obtain ⟨v, v', hv, hv', G⟩ := G.right (Quiet.value _ e) (Quiet.value _ e)
    obtain ⟨_, _, hb, -, -⟩ := G.right (Quiet.check _) (Quiet.check _)
    have hb : j < (ρ.at a).len := of_decide_eq_true hb
    have up : ∀ {t m v}, Pre h ix sc ρ t m → i.eval (ρ.view m) = some j → e.eval (ρ.view m) = some v → stored (ρ.view t) (.of (h.arr a).w)
        (rd ((ρ.view t).arr a) (j : Int).toNat) (update h (h.arr a).w (Expr.get a i).eqv e).1 (update h (h.arr a).w (Expr.get a i).eqv e).2 =
        some (v : Int) := fun {t m v} p hj hv => by
      refine update_at p.ty (view_scope p.eq) (slice_ok h1).2.1 hv (of_decide_eq_true (need_ok.1 h2)) fun b k => ?_
      rw [(view_scope p.eq).arr, Int.toNat_natCast]
      refine ⟨p.ty.arr a j, (eqv_eval k).trans ?_⟩
      simp only [Expr.eval, hj, Option.bind_eq_bind, Option.bind_some, given, p.ap.size, if_pos hb]
    have s := update_shows (w := (h.arr a).w) (same := (Expr.get a i).eqv) w.p.ty w.p'.ty w.lo (view_scope w.p.eq) (view_scope w.p'.eq)
      (slice_ok h1).2.1 ok.1.2 hv hv'
    refine (w.open (slice_ok h1).1 ok.1.1 hj hj').bind fun _ _ ⟨q, q'⟩ => ?_
    subst q q'
    have c := check_eq (decide_eq_true (show (0 : Int) ≤ j ∧ (j : Int) < (ρ.at a).len by omega))
    exact .left c c ((Same.store s.1 s.2 (up w.p hj hv) (up w.p' hj' hv')).bind fun _ _ _ => .pure trivial)
  | ite c a b iha ihb =>
    intro h _ _ _ sc _ ρ t t' m m' hc ok w G
    simp only [Stmt.wf, bind_ok, pure_ok, exists_unit] at hc
    obtain ⟨h1, _, h2, _, h3, rfl⟩ := hc
    simp only [Stmt.ok, Bool.and_eq_true] at ok
    obtain ⟨v, v', hv, hv', G⟩ := G.right (Quiet.shown _ c) (Quiet.shown _ c)
    obtain rfl := w.same ok.1.1 hv hv'
    refine (w.open h1 ok.1.1 hv hv').bind fun _ _ ⟨q, q'⟩ => ?_
    subst q q'
    by_cases z : v = 0
    · rw [if_pos z, if_pos z] at G
      rw [if_pos (by omega), if_pos (by omega)]
      exact (ihb h3 ok.2 w G).bind fun _ _ _ => .pure trivial
    · rw [if_neg z, if_neg z] at G
      rw [if_neg (by omega), if_neg (by omega)]
      exact (iha h2 ok.1.2 w G).bind fun _ _ _ => .pure trivial
  | «for» i lo hi b ih =>
    intro h l _ ix sc _ ρ t t' m m' hc ok w G
    simp only [Stmt.wf, bind_ok, pure_ok, need_ok, exists_unit, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨h1, h2, h3, _, h4, rfl⟩ := hc
    simp only [Stmt.ok, Bool.and_eq_true] at ok
    have ni : i ∉ sc := by simpa using h3.1.2
    obtain ⟨x, x', hl, hl', G⟩ := G.right (Quiet.shown _ lo) (Quiet.shown _ lo)
    obtain rfl := w.same ok.1.1 hl hl'
    obtain ⟨u, u', hu, hu', G⟩ := G.right (Quiet.shown _ hi) (Quiet.shown _ hi)
    obtain rfl := w.same ok.1.2 hu hu'
    have sw : ∀ v, Two h l ix sc ρ (t.set i v) (t'.set i v) m m' := fun v =>
      ⟨⟨w.p.ap, w.p.ty, junk_scope w.p.eq ni, w.p.nv, w.p.sub⟩, ⟨w.p'.ap, w.p'.ty, junk_scope w.p'.eq ni, w.p'.nv, w.p'.sub⟩, w.lo, w.n⟩
    have st : ∀ {e : Expr} {v : Nat} z, e.wf h sc = .ok () → e.pub (h.env l) = true → e.eval (ρ.view m) = some v → e.eval (ρ.view m') = some v → v < 2 ^ 64 ∧
        Same f (store keepAll (ρ.view (t.set i z)) .u64 0 none (toC h true e)) (store keepAll (ρ.view (t'.set i z)) .u64 0 none (toC h true e))
          fun p p' => p = v ∧ p' = v := fun z he k hv hv' => by
      have r := (toC_at (pub := true) w.p.ty (view_scope (sw z).p.eq) he hv).mono (to64 _)
      have r' := (toC_at (pub := true) w.p'.ty (view_scope (sw z).p'.eq) he hv').mono (to64 _)
      exact ⟨r.lt, .store ((sw z).shows he k hv hv') (fun _ _ _ _ => rfl) r.stored r'.stored⟩
    obtain ⟨lx, s1⟩ := st junk h1 ok.1.1 hl hl'
    obtain ⟨lu, s2⟩ := st x h2 ok.1.2 hu hu'
    have go := fun {hi' : E} k => rounds_same (n := name (h.var i).name) (hi := hi') kf ih h4 ok.2 h3.1.1 ni h3.2 lu k _ x _ _ m m' rfl
      lx (sw x) (var_set (w.p.eq.nv ▸ w.p.nv ▸ h3.1.1)) (var_set (w.p'.eq.nv ▸ w.p'.nv ▸ h3.1.1)) G
    refine s1.bind fun _ _ ⟨q, q'⟩ => ?_
    subst q q'
    cases e : fixed hi
    · simp only [e, Bool.false_eq_true, if_false, Option.isSome_some, if_true, Int.toNat_natCast, bind_assoc]
      refine s2.bind fun _ _ ⟨q, q'⟩ => ?_
      subst q q'
      exact .left rfl rfl (go fun _ _ _ => ⟨⟨_, (U.lit lu).keep (u := .u64) (by decide) lu⟩, rfl⟩)
    · simp only [e, if_true, Option.isSome_none, Bool.false_eq_true, if_false, Int.toNat_natCast]
      refine .left rfl rfl (go fun t' m' q => ⟨⟨_, (toC_at q.ty (view_scope q.eq) h2 ?_).u⟩, ?_⟩)
      · cases hi <;> first | exact hu | cases e | skip
        rw [← hu]; simp only [Expr.eval, w.p.ap.size, q.ap.size]
      · cases hi <;> first | rfl | cases e | skip
        unfold toC lenOf; split <;> rfl
  | call g body res x args arrs ih =>
    intro h l top ix sc sc' ρ t t' m m' hc ok w G
    obtain ⟨k, ok, okb⟩ : ∃ k, callOk (h.env l) (g.env k) g res x args arrs = true ∧ body.ok (g.env k) = true := by
      rw [Stmt.ok] at ok
      cases e : anyVar (h.env l) g.vars args || anyArr (h.env l) g.params arrs <;> rw [e] at ok <;> exact ⟨_, Bool.and_eq_true_iff.1 ok⟩
    cases z : isLit 0 res
    · exact call_same kf ih hc ok okb w (fun _ => z) G
    cases x with
    | none => exact call_same kf ih hc ok okb w nofun G
    | some x =>
      obtain rfl := isLit_eq z
      have hc' := hc
      simp only [Stmt.wf, bind_ok] at hc'
      obtain ⟨_, k1, _, k2, _, k3, _, k4, _, k5, _, k6, k7⟩ := hc'
      have hn : (Stmt.call g body (.lit 0) none args arrs).wf h top ix sc = .ok sc := by
        simp only [Stmt.wf, bind_ok]; exact ⟨_, k1, _, k2, _, k3, _, k4, _, k5, _, k6, rfl⟩
      have e : ∀ m, sem O (.call g body (.lit 0) (some x) args arrs) ρ m =
          sem O (.call g body (.lit 0) none args arrs) ρ m >>= fun s => pure (s.set x 0) := fun m => by
        simp only [sem, hexec, value, Expr.eval, bind_assoc, pure_bind]
      rw [e, e] at G
      have ok' : callOk (h.env l) (g.env k) g (.lit 0) none args arrs = true := by
        simp only [callOk, Bool.and_eq_true] at ok ⊢; exact ⟨ok.1, rfl⟩
      have r : ∀ s y, stored s (.of (h.var x).w) y none (.lit 0) = some ((0 : Nat) : Int) := fun s y =>
        ((Rep.lit (n := 0) (by decide)).mono (w' := (h.var x).w) (by cases (h.var x).w <;> decide)).stored
      exact (call_same kf ih hn ok' okb w nofun (G.first (fun _ => app_pure _ ()) fun _ => app_pure _ ())).bind fun _ _ _ =>
        (Same.store rfl (fun _ _ _ _ => rfl) (r ..) (r ..)).bind fun _ _ _ => .pure trivial
  | xof d y ys =>
    intro h _ _ _ sc _ ρ t t' m m' hc ok w G
    simp only [Stmt.wf, bind_ok, pure_ok, exists_unit] at hc
    obtain ⟨h1, h2, -, rfl⟩ := hc
    simp only [Stmt.ok, Bool.and_eq_true] at ok
    obtain ⟨rs, rs', e1, e1', G⟩ := G.right (Quiet.mapM (Quiet.region _) ys) (Quiet.mapM (Quiet.region _) ys)
    obtain ⟨rfl, -⟩ := w.regions e1 e1' ok.1.2
    obtain ⟨r, r', e2, e2', -⟩ := G.right (Quiet.region _ y) (Quiet.region _ y)
    obtain rfl := w.region ok.1.1 e2 e2'
    refine (Same.mapM (w.parts e1 e1' (List.all_eq_true.1 ok.1.2) (forM_ok h2))).bind fun _ _ _ => (w.span ⟨(slice_ok h1).1, (slice_ok h1).2.1⟩ ok.1.1 e2 e2').bind fun _ _ ⟨q, q'⟩ => ?_
    subst q q'
    exact (Same.xof _ _ _ _).bind fun _ _ _ => .pure trivial
  | reveal x e =>
    intro h _ _ _ sc _ ρ t t' m m' hc ok w G
    obtain ⟨_, h1, h2⟩ := bind_ok.1 hc
    obtain ⟨rfl, -, b2, b3⟩ := assign_grow h2
    obtain ⟨v, v', hv, hv', G⟩ := G.right (Quiet.value _ e) (Quiet.value _ e)
    have k := view_scope (ρ := ρ) (enter_scope (h := h) w.p.eq (fun _ => id) x)
    have k' := view_scope (ρ := ρ) (enter_scope (h := h) w.p'.eq (fun _ => id) x)
    have r := toC_at (pub := false) w.p.ty k h1 hv
    have r' := toC_at (pub := false) w.p'.ty k' h1 hv'
    refine (Same.store (toC_shows (pub := false) w.p.ty w.p'.ty w.lo k k' h1 ok nofun hv hv') (fun _ _ _ _ => rfl) (r.mono (to64 _)).stored
      (r'.mono (to64 _)).stored).bind fun _ _ ⟨q, q'⟩ => ?_
    subst q q'
    exact (Same.emit (G.mark (app_pure _) (app_pure _) rfl rfl)).bind fun _ _ _ =>
      .left (defined_eq (conv_keep (by rw [obj, top_bits (of_ne _), of_lim]; exact (r.mono b3).lt)))
        (defined_eq (conv_keep (by rw [obj, top_bits (of_ne _), of_lim]; exact (r'.mono b3).lt))) (.pure trivial)
  | reveals y z =>
    intro h _ _ _ sc _ ρ t t' m m' hc ok w G
    simp only [Stmt.wf, bind_ok, pure_ok, need_ok, exists_unit, bne_iff_ne] at hc
    obtain ⟨h1, h2, h3, rfl⟩ := hc
    rw [Stmt.ok, Bool.and_eq_true] at ok
    obtain ⟨r, r', e1, e1', G⟩ := G.right (Quiet.region _ y) (Quiet.region _ y)
    obtain rfl := w.region ok.1 e1 e1'
    obtain ⟨q, q', e2, e2', G⟩ := G.right (Quiet.region _ z) (Quiet.region _ z)
    obtain rfl := w.region ok.2 e2 e2'
    obtain ⟨_, _, hb, -, G⟩ := G.right (Quiet.check _) (Quiet.check _)
    refine (w.copied (slice_ok h1).1 ⟨(slice_ok h2).1, (slice_ok h2).2.1⟩ ok.1 ok.2 e1 e1' e2 e2' (of_decide_eq_true hb)
      (written_ok h1 rfl) h3).bind fun _ _ ⟨a, a'⟩ => ?_
    subst a a'
    simp only [(copy_scope (d := ρ.ptr r) (q := ρ.ptr q) w.p.eq).1.read, (copy_scope (d := ρ.ptr r) (q := ρ.ptr q) w.p'.eq).1.read]
    exact (Same.emit (G.mark (app_pure _) (app_pure _) rfl rfl)).bind fun _ _ _ => .pure trivial
  | commit y z b =>
    intro h l _ ix sc _ ρ t t' m m' hc ok w G
    simp only [Stmt.wf, bind_ok, pure_ok, need_ok, exists_unit, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hc
    obtain ⟨h1, h2, h3, ⟨⟨⟨tp, -⟩, -⟩, h4⟩, rfl⟩ := hc
    rw [Stmt.ok, Bool.and_eq_true] at ok
    obtain ⟨r, r', e1, e1', G⟩ := G.right (Quiet.region _ y) (Quiet.region _ y)
    obtain rfl := w.region ok.1 e1 e1'
    obtain ⟨q, q', e2, e2', G⟩ := G.right (Quiet.region _ z) (Quiet.region _ z)
    obtain rfl := w.region ok.2 e2 e2'
    obtain ⟨_, _, hb, -, G⟩ := G.right (Quiet.check _) (Quiet.check _)
    have hl : r.len = q.len := of_decide_eq_true hb
    have hs : r.a ≠ q.a ∨ r = q := h4.imp (by rw [e1.1, e2.1]; exact id) fun e => by subst e; exact w.region ok.1 e1 e2'
    have i1 : isArr h y.a = .ok () := (bind_ok.1 h1).elim fun _ k => k.1
    have i3 : isArr h b = .ok () := (bind_ok.1 h3).elim fun _ k => k.1
    have one : ∀ a, isArr h a = .ok () → ∀ u u', InScope sc u (copy (ρ.ptr r) (ρ.ptr q) m) → InScope sc u' (copy (ρ.ptr r) (ρ.ptr q) m') →
        Same f ((whole h a).place keepAll ρ u) ((whole h a).place keepAll ρ u') fun p p' => p = ρ.at a ∧ p' = ρ.at a := fun a ha u u' k k' => by
      have ev : ∀ {t m u}, Pre h ix sc ρ t m → At (ρ.view m) y r → At (ρ.view m) z q → InScope sc u (copy (ρ.ptr r) (ρ.ptr q) m) →
          (toC h true (.len a)).eval (ρ.view u) = some ((ρ.at a).len : Int) := fun {t m u} p e1 e2 k => by
        obtain ⟨c1, c2⟩ := p.ap.copy (e1.1 ▸ written_ok h1 rfl) e1.2.2.2 e2.2.2.2 hl hs
        have wy : (h.arr r.a).w = (h.arr q.a).w := by rw [e1.1, e2.1, (slice_ok h1).2.2, (slice_ok h2).2.2]
        exact (toC_at (e := .len a) (c2 ▸ p.ty.write (wy ▸ p.ty.read q)) (view_scope k) ha (congrArg some ((p.ap.kept c1).size a))).u.ev
      exact Same.place (r := ⟨a, 0, (ρ.at a).len⟩) (.open rfl rfl rfl)
        (.open (by unfold toC lenOf; split <;> rfl) (ev w.p e1 e2 k) (ev w.p' e1' e2' k')) (Nat.le_of_eq (Nat.zero_add _))
    have k := (copy_scope (d := ρ.ptr r) (q := ρ.ptr q) w.p.eq).1
    have k' := (copy_scope (d := ρ.ptr r) (q := ρ.ptr q) w.p'.eq).1
    refine Same.bind (R := fun u u' => u = copy (ρ.ptr r) (ρ.ptr q) t ∧ u' = copy (ρ.ptr r) (ρ.ptr q) t') ?_ fun _ _ ⟨a, a'⟩ => ?_
    · split
      · rename_i e
        obtain rfl : r = q := hs.resolve_left fun n => n (by rw [e1.1, e2.1]; exact beq_iff_eq.1 e)
        have := w.p.ap.inb r.a; have := w.p'.ap.inb r.a; have := w.p.ap.size r.a ▸ e1.2.2.2
        rw [copy_self (by rw [w.p.eq.arr]; simp only [Places.ptr]; omega), copy_self (by rw [w.p'.eq.arr]; simp only [Places.ptr]; omega)]
        exact .pure ⟨rfl, rfl⟩
      · rename_i e
        exact (w.copied (slice_ok h1).1 ⟨(slice_ok h2).1, (slice_ok h2).2.1⟩ ok.1 ok.2 e1 e1' e2 e2' hl (written_ok h1 rfl)
          fun n => e (beq_iff_eq.2 n)).bind fun _ _ ⟨a, a'⟩ => .pure ⟨by rw [a], by rw [a']⟩
    subst a a'
    refine .left (check_eq tp) (check_eq tp) ((one _ i1 _ _ k k').bind fun _ _ ⟨a, a'⟩ => (one _ i3 _ _ k k').bind fun _ _ ⟨c, c'⟩ => ?_)
    subst a a' c c'
    rw [k.read, k'.read, ← e1.1]
    exact (Same.emit (G.mark (app_pure _) (app_pure _) rfl rfl)).bind fun _ _ _ => .pure trivial
  | reply y z =>
    intro h _ _ _ sc _ ρ t t' m m' hc ok w G
    simp only [Stmt.wf, bind_ok, pure_ok, need_ok, exists_unit] at hc
    obtain ⟨h1, h2, -, rfl⟩ := hc
    simp only [Stmt.ok, Bool.and_eq_true] at ok
    obtain ⟨r, r', e1, e1', G⟩ := G.right (Quiet.region _ y) (Quiet.region _ y)
    obtain rfl := w.region ok.1.1 e1 e1'
    obtain ⟨q, q', e2, e2', G⟩ := G.right (Quiet.region _ z) (Quiet.region _ z)
    obtain rfl := w.region ok.1.2 e2 e2'
    refine (w.span ⟨(slice_ok h1).1, (slice_ok h1).2.1⟩ ok.1.1 e1 e1').bind fun _ _ ⟨a, a'⟩ =>
      (w.span ⟨(slice_ok h2).1, (slice_ok h2).2.1⟩ ok.1.2 e2 e2').bind fun _ _ ⟨c, c'⟩ => ?_
    subst a a' c c'
    rw [w.p.eq.read, w.p'.eq.read]
    exact (Same.emit (G.mark (app_pure _) (app_pure _) rfl rfl)).bind fun _ _ _ => .pure trivial

/-- **Timing of the printed C.** Two calls of a checked entry on inputs that agree in public, without fault, with the same view of
their reveals, commits and replies, show the same in the printed tree. -/
theorem printed_time {es extra : List Proc} (hP : (Program.check es extra).isOk = true) {p : Proc} (hp : p ∈ es) (hk : p.checked = true)
    (O : Oracle) (kf : Keeps f) {ins ins' : List Bytes} (hA : Agree (p.head.env true) ins ins')
    (hi : ∀ b ∈ ins, b.length < 2 ^ 64 ∧ AllBelow 256 b) (hi' : ∀ b ∈ ins', b.length < 2 ^ 64 ∧ AllBelow 256 b)
    (hn : .fault ∉ trace O p ins) (hn' : .fault ∉ trace O p ins') (hv : (marks O p ins).map f = (marks O p ins').map f) :
    (timed O p ins).map f = (timed O p ins').map f := by
  cases hf : p.head.fits 0 (ins.map (·.length))
  · rw [trace_of_not_fits O p ins hf] at hn; exact absurd List.mem_cons_self hn
  obtain ⟨-, -, -, sc, hc⟩ := entry_ok hP p hp
  obtain ⟨a1, a2, a3⟩ := entry_start hP hp O hi hf
  obtain ⟨b1, b2, b3⟩ := entry_start hP hp O hi' (hA.1 ▸ hf)
  have hl : ins.length = ins'.length := by simpa using congrArg List.length hA.1
  have e : places p ins' = places p ins := by
    have k : ∀ l : List Bytes, l.zipIdx.map (fun (b, k) => (⟨k, 0, b.length⟩ : Region)) = (l.map (·.length)).zipIdx.map fun (n, k) => ⟨k, 0, n⟩ :=
      fun l => by rw [List.zipIdx_map, List.map_map]; rfl
    rw [places, places, k, k, hA.1, hl]
  have q := (times (O := O) kf p.body hc hk (ρ := places p ins) ⟨a1, e ▸ b1, by
      rw [a2, ← e, b2]
      exact Low.frame _ (SameLow.nil _ _) ⟨by simpa using hl, fun i hi => by simp only [List.getElem?_map, hA.2 i (by simpa using hi)]⟩
        (by simpa [Function.comp_def] using hA.1), by simp [Head.frame, hl]⟩
    ⟨[], [], [], [], nofun, nofun, rfl, a3 ▸ hn, e ▸ b3 ▸ hn', by
      rw [List.append_nil, List.append_nil, ← a3, ← e, ← b3]; exact hv⟩ [] [] rfl).1
  rw [← e] at q
  rw [← e] at a1
  exact (congrArg (fun ρ => List.map f (((toS p.head [] p.body).1.exec (askO O) keepAll true ρ _).run.run []).2) e.symm).trans q

/-- The same for an entry on pub, sec, inp, msg, priv, coins. -/
theorem entry_time {es extra : List Proc} (hP : (Program.check es extra).isOk = true) {p : Proc} (hp : p ∈ es) (hk : p.entryChecked = true)
    (O : Oracle) (kf : Keeps f) {pub inp msg sec sec' priv priv' coins coins' : Bytes}
    (hl : sec.length = sec'.length ∧ priv.length = priv'.length ∧ coins.length = coins'.length) {ins ins' : List Bytes}
    (e : ins = [pub, sec, inp, msg, priv, coins]) (e' : ins' = [pub, sec', inp, msg, priv', coins'])
    (hi : ∀ b ∈ ins ++ ins', b.length < 2 ^ 64 ∧ AllBelow 256 b) (hn : .fault ∉ trace O p ins ∧ .fault ∉ trace O p ins')
    (hv : (marks O p ins).map f = (marks O p ins').map f) : (timed O p ins).map f = (timed O p ins').map f := by
  simp only [Proc.entryChecked, Bool.and_eq_true] at hk
  refine printed_time hP hp hk.1.1.1 O kf ⟨by simp [e, e', hl], fun a ha => ?_⟩ (fun b k => hi b (List.mem_append_left _ k))
    (fun b k => hi b (List.mem_append_right _ k)) hn.1 hn.2 hv
  subst e e'
  match a with
  | 0 | 2 | 3 | _ + 6 => rfl
  | 1 => rw [hk.1.1.2] at ha; cases ha
  | 4 => rw [hk.1.2] at ha; cases ha
  | 5 => rw [hk.2] at ha; cases ha

end Threshold.Lang.C
