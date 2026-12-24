import Lang.RTimeB
/-! What the printed Rust shows depends on public data only. -/
namespace Threshold.Lang.Rust
open C (Sim Quiet At Each Pre Keep After view_scope junk_scope check_eq assign_grow copy_scope copy_self App Good Ran Two sem two_exec V)
variable {O : Oracle} {f : Ev Store → Ev Bytes} {h g : Head} {l top b q : Bool} {mu ix sc sc' wr : List Nat} {ρ : Places}
  {t t' m m' : St}

theorem times (kf : Keeps f) (c : Stmt) : Times O f c := by
  induction c with
  | skip => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; exact .pure trivial
  | stop =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hc _ _ _
    simp only [Stmt.wf, bind_ok, need_ok, exists_unit] at hc
    exact .left (check_eq hc.1) (check_eq hc.1) .stop
  | seq a b iha ihb =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hc ok w G
    obtain ⟨_, h1, h2⟩ := bind_ok.1 hc
    rw [Stmt.ok, Bool.and_eq_true] at ok
    simp only [run, toS, S.exec, toS_scope a h1]
    exact (iha.post kf h1 ok.1 w (G.first (fun _ => App.hexec _ _ _) fun _ => App.hexec _ _ _)).bind fun _ _ ⟨_, _, w', _, _, r⟩ =>
      ihb h2 ok.2 w' (G.next (App.hexec _ _ _) (App.hexec _ _ _) r)
  | set x e =>
    intro h _ _ mu ix sc _ ρ t t' m m' hc ok w G
    obtain ⟨_, h1, h2⟩ := bind_ok.1 hc
    obtain ⟨rfl, -, b2, b3⟩ := assign_grow h2
    rw [Stmt.ok, Bool.and_eq_true] at ok
    obtain ⟨v, v', hv, hv', -⟩ := G.right (Quiet.value _ e) (Quiet.value _ e)
    have pre : ∀ {t m}, Pre h ix sc ρ t m → Pre h ix sc ρ ((obj h mu sc x).enter t) m := fun p => ⟨p.ap, p.ty, enter_scope p.eq (fun _ => id) x, p.nv, p.sub⟩
    have up : ∀ {t m}, Pre h ix sc ρ t m → ∀ a b : Expr, (sc.contains x && a == .var x) = true → t.var x < (h.var x).w.lim ∧ a.eval (ρ.view m) = some (t.var x) :=
      fun {t m} p a _ k => by
        rw [Bool.and_eq_true, beq_iff_eq] at k
        have e : t.var x = m.var x := p.eq.var x (by simpa using k.1)
        exact ⟨e ▸ p.ty.var x, k.2 ▸ congrArg some e.symm⟩
    exact (two_store ⟨pre w.p, pre w.p', w.lo, w.n⟩ h1 ok.1 hv hv' b3 (up w.p) (up w.p')).bind fun _ _ _ => .pure trivial
  | put a i e =>
    intro h _ _ _ ix sc _ ρ t t' m m' hc ok w G
    simp only [Stmt.wf, bind_ok, pure_ok, exists_unit] at hc
    obtain ⟨h1, h2, rfl⟩ := hc
    simp only [Stmt.ok, Bool.and_eq_true] at ok
    obtain ⟨j, j', hj, hj', G⟩ := G.right (Quiet.shown _ i) (Quiet.shown _ i)
    obtain rfl := w.same ok.1.1 hj hj'
    obtain ⟨v, v', hv, hv', G⟩ := G.right (Quiet.value _ e) (Quiet.value _ e)
    obtain ⟨_, _, hb, -, -⟩ := G.right (Quiet.check _) (Quiet.check _)
    have up : ∀ {t m}, Pre h ix sc ρ t m → i.eval (ρ.view m) = some j → ∀ c d : Expr, (c == .get a i && !reads a d) = true →
        rd ((ρ.view t).arr a) j < (h.arr a).w.lim ∧ c.eval (ρ.view m) = some (rd ((ρ.view t).arr a) j) := fun p hj c _ k => by
      rw [Bool.and_eq_true, beq_iff_eq] at k
      rw [(view_scope p.eq).arr, k.1]
      refine ⟨p.ty.arr a j, ?_⟩
      simp only [Expr.eval, hj, Option.bind_eq_bind, Option.bind_some, given, p.ap.size, if_pos (of_decide_eq_true hb)]
    refine (same_open (by rw [index_shows, index_shows]; exact two_shows w (slice_ok h1).1 (Bool.and_eq_true_iff.1 ok.1.1).1 hj hj' (Nat.le_refl _))
      (index_at (val_at w.p (slice_ok h1).1 hj (Nat.le_refl _)) hj) (index_at (val_at w.p' (slice_ok h1).1 hj' (Nat.le_refl _)) hj')).bind fun _ _ ⟨q, q'⟩ => ?_
    subst q q'
    exact .left (check_eq hb) (check_eq hb) ((two_store w (slice_ok h1).2.1 ok.1.2 hv hv' (narrow_le h2) (up w.p hj) (up w.p' hj')).bind fun _ _ _ => .pure trivial)
  | ite c a b iha ihb =>
    intro h _ _ _ _ sc _ ρ t t' m m' hc ok w G
    simp only [Stmt.wf, bind_ok, pure_ok, exists_unit] at hc
    obtain ⟨h1, _, h2, _, h3, rfl⟩ := hc
    simp only [Stmt.ok, Bool.and_eq_true] at ok
    obtain ⟨v, v', hv, hv', G⟩ := G.right (Quiet.shown _ c) (Quiet.shown _ c)
    obtain rfl := w.same ok.1.1 hv hv'
    obtain ⟨u, hu, e⟩ := cond_at w.p.ty (view_scope (ρ := ρ) w.p.eq) h1 hv
    have s := cond_shows w.p.ty w.p'.ty w.lo (view_scope w.p.eq) (view_scope w.p'.eq) h1 ok.1.1 hv hv'
    refine (same_open s.1 hu (s.2 ▸ hu)).bind fun _ _ ⟨q, q'⟩ => ?_
    subst q q'
    by_cases z : v = 0
    · rw [if_pos z, if_pos z] at G
      rw [if_pos (e.2 z), if_pos (e.2 z)]
      exact (ihb h3 ok.2 w G).bind fun _ _ _ => .pure trivial
    · rw [if_neg z, if_neg z] at G
      rw [if_neg fun k => z (e.1 k), if_neg fun k => z (e.1 k)]
      exact (iha h2 ok.1.2 w G).bind fun _ _ _ => .pure trivial
  | «for» i lo hi b ih =>
    intro h l _ _ ix sc _ ρ t t' m m' hc ok w G
    simp only [Stmt.wf, bind_ok, pure_ok, need_ok, exists_unit, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨h1, h2, h3, _, h4, rfl⟩ := hc
    simp only [Stmt.ok, Bool.and_eq_true] at ok
    have ni : i ∉ sc := by simpa using h3.1.2
    obtain ⟨x, x', hl, hl', G⟩ := G.right (Quiet.shown _ lo) (Quiet.shown _ lo)
    obtain rfl := w.same ok.1.1 hl hl'
    obtain ⟨u, u', hu, hu', G⟩ := G.right (Quiet.shown _ hi) (Quiet.shown _ hi)
    obtain rfl := w.same ok.1.2 hu hu'
    have b1 : x < 2 ^ 64 := (val_at (b := false) w.p h1 hl (le64 _)).lt
    have ru := val_at (b := true) w.p h2 hu (le64 _)
    have b2 : u < 2 ^ 64 := ru.lt
    have c := check_eq (decide_eq_true (ru.ty (toR_sure (.inl rfl))))
    refine (two_open w h1 ok.1.1 hl hl').bind fun _ _ ⟨q, q'⟩ => (two_open w h2 ok.1.2 hu hu').bind fun _ _ ⟨j, j'⟩ => ?_
    subst q q' j j'
    exact .left c c ((loop_same kf ih h4 ok.2 h3.2 _ _ t t' m m' (by omega) w G).bind fun _ _ _ => .pure trivial)
  | call g body res x args arrs ih =>
    intro h l top _ ix sc sc' ρ t t' m m' hc ok w G
    obtain ⟨k, ok, okb⟩ : ∃ k, callOk (h.env l) (g.env k) g res x args arrs = true ∧ body.ok (g.env k) = true := by
      rw [Stmt.ok] at ok
      cases e : anyVar (h.env l) g.vars args || anyArr (h.env l) g.params arrs <;> rw [e] at ok <;> exact ⟨_, Bool.and_eq_true_iff.1 ok⟩
    exact call_same kf ih hc ok okb w G
  | xof d y ys =>
    intro h _ _ _ _ sc _ ρ t t' m m' hc ok w G
    simp only [Stmt.wf, bind_ok, pure_ok, exists_unit] at hc
    obtain ⟨h1, h2, -, rfl⟩ := hc
    simp only [Stmt.ok, Bool.and_eq_true] at ok
    obtain ⟨rs, rs', e1, e1', G⟩ := G.right (Quiet.mapM (Quiet.region _) ys) (Quiet.mapM (Quiet.region _) ys)
    obtain ⟨rfl, -⟩ := w.regions e1 e1' ok.1.2
    obtain ⟨r, r', e2, e2', -⟩ := G.right (Quiet.region _ y) (Quiet.region _ y)
    obtain rfl := w.region ok.1.1 e2 e2'
    refine (two_span w ⟨(slice_ok h1).1, (slice_ok h1).2.1⟩ ok.1.1 e2 e2' rfl).bind fun _ _ ⟨q, q'⟩ =>
      (C.Same.mapM (two_parts w e1 e1' (List.all_eq_true.1 ok.1.2) (forM_ok h2))).bind fun _ _ _ => ?_
    subst q q'
    exact (C.Same.xof _ _ _ _).bind fun _ _ _ => .pure trivial
  | reveal x e =>
    intro h _ _ mu ix sc _ ρ t t' m m' hc ok w G
    obtain ⟨_, h1, h2⟩ := bind_ok.1 hc
    obtain ⟨v, v', hv, hv', G⟩ := G.right (Quiet.value _ e) (Quiet.value _ e)
    have pre : ∀ {t m}, Pre h ix sc ρ t m → Pre h ix sc ρ ((obj h mu sc x).enter t) m := fun p => ⟨p.ap, p.ty, enter_scope p.eq (fun _ => id) x, p.nv, p.sub⟩
    exact (same_tell (two_shows ⟨pre w.p, pre w.p', w.lo, w.n⟩ h1 ok hv hv' (le64 _))).bind fun _ _ _ =>
      .left (defined_eq (val_at (pre w.p) h1 hv (le64 _)).ev) (defined_eq (val_at (pre w.p') h1 hv' (le64 _)).ev)
        ((C.Same.emit (G.mark (C.app_pure _) (C.app_pure _) rfl rfl)).bind fun _ _ _ => .pure trivial)
  | reveals y z =>
    intro h _ _ _ _ sc _ ρ t t' m m' hc ok w G
    simp only [Stmt.wf, bind_ok, pure_ok, need_ok, exists_unit, bne_iff_ne] at hc
    obtain ⟨h1, h2, h3, rfl⟩ := hc
    rw [Stmt.ok, Bool.and_eq_true] at ok
    obtain ⟨r, r', e1, e1', G⟩ := G.right (Quiet.region _ y) (Quiet.region _ y)
    obtain rfl := w.region ok.1 e1 e1'
    obtain ⟨q, q', e2, e2', G⟩ := G.right (Quiet.region _ z) (Quiet.region _ z)
    obtain rfl := w.region ok.2 e2 e2'
    obtain ⟨_, _, hb, -, G⟩ := G.right (Quiet.check _) (Quiet.check _)
    refine (two_copied w ⟨(slice_ok h1).1, (slice_ok h1).2.1⟩ ⟨(slice_ok h2).1, (slice_ok h2).2.1⟩ ok.1 ok.2 e1 e1' e2 e2' (of_decide_eq_true hb) h3).bind fun _ _ ⟨a, a'⟩ => ?_
    subst a a'
    simp only [(copy_scope (d := ρ.ptr r) (q := ρ.ptr q) w.p.eq).1.read, (copy_scope (d := ρ.ptr r) (q := ρ.ptr q) w.p'.eq).1.read]
    exact (C.Same.emit (G.mark (C.app_pure _) (C.app_pure _) rfl rfl)).bind fun _ _ _ => .pure trivial
  | commit y z b =>
    intro h l _ _ ix sc _ ρ t t' m m' hc ok w G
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
    have k := (copy_scope (d := ρ.ptr r) (q := ρ.ptr q) w.p.eq).1
    have k' := (copy_scope (d := ρ.ptr r) (q := ρ.ptr q) w.p'.eq).1
    refine C.Same.bind (R := fun u u' => u = copy (ρ.ptr r) (ρ.ptr q) t ∧ u' = copy (ρ.ptr r) (ρ.ptr q) t') ?_ fun _ _ ⟨a, a'⟩ => ?_
    · split
      · rename_i e
        obtain rfl : r = q := hs.resolve_left fun n => n (by rw [e1.1, e2.1]; exact beq_iff_eq.1 e)
        have := w.p.ap.inb r.a; have := w.p'.ap.inb r.a; have := w.p.ap.size r.a ▸ e1.2.2.2
        rw [copy_self (by rw [w.p.eq.arr]; simp only [Places.ptr]; omega), copy_self (by rw [w.p'.eq.arr]; simp only [Places.ptr]; omega)]
        exact .pure ⟨rfl, rfl⟩
      · rename_i e
        exact (two_copied w ⟨(slice_ok h1).1, (slice_ok h1).2.1⟩ ⟨(slice_ok h2).1, (slice_ok h2).2.1⟩ ok.1 ok.2 e1 e1' e2 e2' hl
          fun n => e (beq_iff_eq.2 n)).bind fun _ _ ⟨a, a'⟩ => .pure ⟨by rw [a], by rw [a']⟩
    subst a a'
    refine .left (check_eq tp) (check_eq tp) (whole_same.bind fun _ _ ⟨a, a'⟩ => whole_same.bind fun _ _ ⟨c, c'⟩ => ?_)
    subst a a' c c'
    rw [k.read, k'.read, ← e1.1]
    exact (C.Same.emit (G.mark (C.app_pure _) (C.app_pure _) rfl rfl)).bind fun _ _ _ => .pure trivial
  | reply y z =>
    intro h _ _ _ _ sc _ ρ t t' m m' hc ok w G
    simp only [Stmt.wf, bind_ok, pure_ok, need_ok, exists_unit] at hc
    obtain ⟨h1, h2, -, rfl⟩ := hc
    simp only [Stmt.ok, Bool.and_eq_true] at ok
    obtain ⟨r, r', e1, e1', G⟩ := G.right (Quiet.region _ y) (Quiet.region _ y)
    obtain rfl := w.region ok.1.1 e1 e1'
    obtain ⟨q, q', e2, e2', G⟩ := G.right (Quiet.region _ z) (Quiet.region _ z)
    obtain rfl := w.region ok.1.2 e2 e2'
    refine (two_span w ⟨(slice_ok h1).1, (slice_ok h1).2.1⟩ ok.1.1 e1 e1' rfl).bind fun _ _ ⟨a, a'⟩ =>
      (two_span w ⟨(slice_ok h2).1, (slice_ok h2).2.1⟩ ok.1.2 e2 e2' rfl).bind fun _ _ ⟨c, c'⟩ => ?_
    subst a a' c c'
    rw [w.p.eq.read, w.p'.eq.read]
    exact (C.Same.emit (G.mark (C.app_pure _) (C.app_pure _) rfl rfl)).bind fun _ _ _ => .pure trivial

/-- **Timing of the printed Rust.** Two calls of a checked entry on inputs that agree in public, without fault, with the same view of
their reveals, commits and replies, show the same in the printed tree. -/
theorem printed_time {es extra : List Proc} (hP : (Program.check es extra).isOk = true) {p : Proc} (hp : p ∈ es) (hk : p.checked = true)
    (O : Oracle) (kf : Keeps f) {ins ins' : List Bytes} (hA : Agree (p.head.env true) ins ins')
    (hi : ∀ b ∈ ins, b.length < 2 ^ 64 ∧ AllBelow 256 b) (hi' : ∀ b ∈ ins', b.length < 2 ^ 64 ∧ AllBelow 256 b)
    (hn : .fault ∉ trace O p ins) (hn' : .fault ∉ trace O p ins') (hv : (marks O p ins).map f = (marks O p ins').map f) :
    (timed O p ins).map f = (timed O p ins').map f := by
  cases hf : p.head.fits 0 (ins.map (·.length))
  · rw [trace_of_not_fits O p ins hf] at hn; exact absurd List.mem_cons_self hn
  obtain ⟨-, h0, -, sc, hc⟩ := entry_ok hP p hp
  obtain ⟨a1, a2, a3⟩ := C.entry_start hP hp O hi hf
  obtain ⟨b1, b2, b3⟩ := C.entry_start hP hp O hi' (hA.1 ▸ hf)
  have hl : ins.length = ins'.length := by simpa using congrArg List.length hA.1
  have e : C.places p ins' = C.places p ins := by
    have k : ∀ l : List Bytes, l.zipIdx.map (fun (b, k) => (⟨k, 0, b.length⟩ : Region)) = (l.map (·.length)).zipIdx.map fun (n, k) => ⟨k, 0, n⟩ :=
      fun l => by rw [List.zipIdx_map, List.map_map]; rfl
    rw [C.places, C.places, k, k, hA.1, hl]
  have q := (times (O := O) kf p.body (mu := (again [] p.body).1) hc hk (ρ := C.places p ins) ⟨a1, e ▸ b1, by
      rw [a2, ← e, b2]
      exact Low.frame _ (SameLow.nil _ _) ⟨by simpa using hl, fun i hi => by simp only [List.getElem?_map, hA.2 i (by simpa using hi)]⟩
        (by simpa [Function.comp_def] using hA.1), by simp [Head.frame, hl]⟩
    ⟨[], [], [], [], nofun, nofun, rfl, a3 ▸ hn, e ▸ b3 ▸ hn', by
      rw [List.append_nil, List.append_nil, ← a3, ← e, ← b3]; exact hv⟩ [] [] rfl).1
  rw [← e] at q
  rw [← e] at a1
  unfold timed bodyOf
  rw [h0]
  exact (congrArg (fun ρ => List.map f (((toS p.head true (again [] p.body).1 [] p.body).1.exec (askO O) keepAll true ρ _).run.run []).2) e.symm).trans q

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

end Threshold.Lang.Rust
