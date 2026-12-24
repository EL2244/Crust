import Lang.CRunB
/-! The printed C has the events of the semantics. -/
namespace Threshold.Lang.C
variable {O : Oracle} {h : Head} {ix sc : List Nat} {ρ : Places} {t m : St}

theorem to64 (w : W) : w.bits ≤ W.u64.bits := by cases w <;> decide
theorem Pre.moved (p : Pre h ix sc ρ t m) {y z : Slice} {r q : Region} (hy : y.off.wf h sc = .ok ()) (hz : z.off.wf h sc = .ok () ∧ z.len.wf h sc = .ok ())
    (hr : At (ρ.view m) y r) (hq : At (ρ.view m) z q) (hl : r.len = q.len) (hw : h.writable y.a = true) (hn : y.a ≠ z.a) :
    C.moved keepAll ρ t (C.span h true y) (C.span h true z) = (pure (ρ.ptr r, copy (ρ.ptr r) (ρ.ptr q) t) : Comp _) := by
  have e := p.at (n := name (h.arr y.a).name) (b := true) (toC_at (pub := true) p.ty (view_scope p.eq) hy hr.2.1).u.ev
    (hl ▸ (toC_at (pub := true) p.ty (view_scope p.eq) hz.2 hq.2.2.1).u.ev) hr.2.2.2
  rw [hr.1] at e
  have a : apart (ρ.ptr r) (ρ.ptr q) = true := apart_of fun b i k l =>
    p.ap.sep r.a q.a b i (hr.1 ▸ hw) (hr.1 ▸ hq.1 ▸ hn) (ptr_has p.ap hr.2.2.2 k).1 (ptr_has p.ap hq.2.2.2 l).1
  unfold C.moved
  rw [p.span hz hq, pure_bind, show ({ C.span h true y with len := (C.span h true z).len } : Span).run keepAll ρ t = _ from e, pure_bind, check_eq a, pure_bind]
theorem copy_scope {d q : Region} (k : InScope sc t m) : InScope sc (copy d q t) (copy d q m) ∧ (copy d q m).vars = m.vars := by
  unfold copy
  induction List.range d.len generalizing t m with
  | nil => exact ⟨k, rfl⟩
  | cons i l ih => rw [List.foldl_cons, List.foldl_cons, k.arr]; exact ih (k.change ..)
theorem Pre.whole (p : Pre h ix sc ρ t m) {a : Nat} (ha : isArr h a = .ok ()) : (C.whole h a).run keepAll ρ t = (pure (ρ.at a) : Comp Region) :=
  p.span (y := ⟨a, .lit 0, .len a⟩) (r := ⟨a, 0, (ρ.at a).len⟩) ⟨rfl, ha⟩ ⟨rfl, rfl, congrArg some (p.ap.size a), by rw [p.ap.size, Nat.zero_add]; exact Nat.le_refl _⟩
theorem copy_self {r : Region} (k : r.off + r.len ≤ (m.arr r.a).size) : copy r r m = m := by
  obtain ⟨h1, h2, h3⟩ := copy_spec (m := m) k rfl (.inl rfl)
  refine st_ext h1 h2.n fun b => vec_ext (h2.size b) fun i _ => ?_
  by_cases c : r.has b i
  · obtain ⟨rfl, c1, c2⟩ := c
    have := h3 (i - r.off) (by omega)
    rwa [Nat.add_sub_cancel' c1] at this
  · exact h2.same b i c

theorem claim (c : Stmt) : Claim O c := by
  induction c with
  | skip => intro _ _ _ _ _ _ _ _ hc p; exact .pure ⟨pure_ok.1 hc ▸ p.eq, .refl⟩
  | stop =>
    intro _ _ _ _ _ _ _ _ hc p
    simp only [Stmt.wf, bind_ok, need_ok, exists_unit] at hc
    exact Sim.left (check_eq hc.1) .stop
  | seq a b iha ihb =>
    intro _ _ _ _ _ _ _ _ hc p
    obtain ⟨_, h1, h2⟩ := bind_ok.1 hc
    simp only [toS, S.run, hexec, toS_scope a h1]
    exact (iha.pre h1 p).bind fun _ _ k => (ihb h2 k.1).mono fun _ _ q => ⟨q.1, k.2.trans q.2⟩
  | set x e =>
    intro h _ _ sc _ ρ t m hc p
    obtain ⟨_, h1, h2⟩ := bind_ok.1 hc
    obtain ⟨rfl, -, b2, b3⟩ := assign_grow h2
    refine Sim.right (Quiet.value _ e) fun v hv => Sim.left (c := (v : Int)) (defined_eq ?_) (.pure ⟨set_scope p.eq x v, .set b2⟩)
    refine update_at p.ty (view_scope (enter_scope p.eq (fun _ => id) x)) h1 hv b3 fun a k => ?_
    rw [Bool.and_eq_true] at k
    have e : t.var x = m.var x := p.eq.var x (by simpa using k.1)
    exact ⟨e ▸ p.ty.var x, (eqv_eval k.2).trans (congrArg some e.symm)⟩
  | put a i e =>
    intro h _ _ sc _ ρ t m hc p
    simp only [Stmt.wf, bind_ok, pure_ok, exists_unit] at hc
    obtain ⟨h1, h2, rfl⟩ := hc
    refine Sim.right (Quiet.shown _ i) fun j hj => Sim.right (Quiet.value _ e) fun v hv => Sim.right (Quiet.check _) fun _ hb => ?_
    have hb : j < (ρ.at a).len := of_decide_eq_true hb
    refine Sim.left (p.val (slice_ok h1).1 hj) (Sim.left (check_eq (decide_eq_true (by omega))) (Sim.left (c := (v : Int)) (defined_eq ?_)
      (.pure ⟨p.eq.change .., rfl, fun _ _ => rfl⟩)))
    refine update_at p.ty (view_scope p.eq) (slice_ok h1).2.1 hv (of_decide_eq_true (need_ok.1 h2)) fun b k => ?_
    rw [(view_scope p.eq).arr, Int.toNat_natCast]
    refine ⟨p.ty.arr a j, (eqv_eval k).trans ?_⟩
    simp only [Expr.eval, hj, Option.bind_eq_bind, Option.bind_some, given, p.ap.size, if_pos hb]
  | ite c a b iha ihb =>
    intro h _ _ sc _ ρ t m hc p
    simp only [Stmt.wf, bind_ok, pure_ok, exists_unit] at hc
    obtain ⟨h1, _, h2, _, h3, rfl⟩ := hc
    refine Sim.right (Quiet.shown _ c) fun v hv => Sim.left (p.val h1 hv) ?_
    by_cases z : v = 0
    · rw [if_pos z, if_pos (by omega)]
      exact Sim.post (ihb h3 p) fun _ _ q => ⟨leave_scope b (q.1.mono (wf_grows b h3)) fun _ => id, q.2⟩
    · rw [if_neg z, if_neg (by omega)]
      exact Sim.post (iha h2 p) fun _ _ q => ⟨leave_scope a (q.1.mono (wf_grows a h2)) fun _ => id, q.2⟩
  | «for» i lo hi b ih =>
    intro h _ ix sc _ ρ t m hc p
    simp only [Stmt.wf, bind_ok, pure_ok, need_ok, exists_unit, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨h1, h2, h3, _, h4, rfl⟩ := hc
    have ni : i ∉ sc := by simpa using h3.1.2
    refine Sim.right (Quiet.shown _ lo) fun l hl => Sim.right (Quiet.shown _ hi) fun u hu => ?_
    have rl := (toC_at (pub := true) p.ty (view_scope (ρ := ρ) (junk_scope (v := junk) p.eq ni)) h1 hl).mono (to64 _)
    have p' : Pre h ix sc ρ (t.set i l) m := ⟨p.ap, p.ty, junk_scope p.eq ni, p.nv, p.sub⟩
    have ru := (toC_at (pub := true) p.ty (view_scope p'.eq) h2 hu).mono (to64 _)
    have go := fun {hi' : E} k => again_sim (m := m) (n := name (h.var i).name) (hi := hi') ih h4 h3.1.1 ni h3.2 ru.lt k _ l _ m rfl
      rl.lt p' (var_set (p.eq.nv ▸ p.nv ▸ h3.1.1)) .refl
    refine Sim.left (defined_eq rl.stored) ?_
    cases f : fixed hi
    · simp only [f, Bool.false_eq_true, if_false, Option.isSome_some, if_true, Int.toNat_natCast, bind_assoc]
      exact Sim.left (defined_eq ru.stored) (Sim.left rfl (go fun _ _ _ => ⟨_, (U.lit ru.lt).keep (u := .u64) (by decide) ru.lt⟩))
    · simp only [f, if_true, Option.isSome_none, Bool.false_eq_true, if_false, Int.toNat_natCast]
      refine Sim.left rfl (go fun t' m' q => ⟨_, (toC_at q.ty (view_scope q.eq) h2 ?_).u⟩)
      cases hi <;> first | exact hu | cases f | skip
      rw [← hu]; simp only [Expr.eval, p.ap.size, q.ap.size]
  | call g body res x args arrs ih =>
    intro h top ix sc sc' ρ t m hc p
    cases z : isLit 0 res
    · exact call_sim ih hc p fun _ => z
    cases x with
    | none => exact call_sim ih hc p nofun
    | some x =>
      obtain rfl := isLit_eq z
      have hc' := hc
      simp only [Stmt.wf, bind_ok] at hc'
      obtain ⟨_, k1, _, k2, _, k3, _, k4, _, k5, _, k6, k7⟩ := hc'
      have hn : (Stmt.call g body (.lit 0) none args arrs).wf h top ix sc = .ok sc := by
        simp only [Stmt.wf, bind_ok]; exact ⟨_, k1, _, k2, _, k3, _, k4, _, k5, _, k6, rfl⟩
      obtain ⟨rfl, -, b2, -⟩ := assign_grow k7
      have e : hexec (askO O) keepAll (.call g body (.lit 0) (some x) args arrs) ρ m =
          hexec (askO O) keepAll (.call g body (.lit 0) none args arrs) ρ m >>= fun s => pure (s.set x 0) := by
        simp only [hexec, value, Expr.eval, bind_assoc, pure_bind]
      rw [e]
      refine (call_sim ih hn p nofun).bind fun t' m' q => Sim.left (c := ((0 : Nat) : Int)) (defined_eq ?_) (.pure ⟨set_scope q.1 x 0, q.2.trans (.set b2)⟩)
      exact ((Rep.lit (n := 0) (by decide)).mono (w' := (h.var x).w) (by cases (h.var x).w <;> decide)).stored
  | xof d y ys =>
    intro h _ _ sc _ ρ t m hc p
    simp only [Stmt.wf, bind_ok, pure_ok, exists_unit] at hc
    obtain ⟨h1, h2, -, rfl⟩ := hc
    refine Sim.right (Quiet.mapM (Quiet.region _) ys) fun rs e1 => Sim.right (Quiet.region _ y) fun r e2 => Sim.right (Quiet.leak rfl) fun _ _ => ?_
    have e : Each (fun y r => Span.run keepAll ρ t y = (pure r : Comp Region)) (ys.map (span h true)) (rs.map ρ.ptr) := by
      replace h2 := forM_ok h2
      clear h1 e2
      induction e1 with
      | nil => exact .nil
      | cons q _ ih =>
        have w := slice_ok (h2 _ List.mem_cons_self)
        exact .cons (p.span ⟨w.1, w.2.1⟩ q) (ih fun a k => h2 a (List.mem_cons_of_mem _ k))
    refine Sim.left (mapM_pure e) (Sim.left (p.span ⟨(slice_ok h1).1, (slice_ok h1).2.1⟩ e2) ?_)
    rw [List.flatMap_map, p.eq.read]
    exact (Sim.xof d _ _).bind fun _ _ k => .pure ⟨k ▸ p.eq.write .., rfl, fun _ _ => rfl⟩
  | reveal x e =>
    intro h _ _ sc _ ρ t m hc p
    obtain ⟨_, h1, h2⟩ := bind_ok.1 hc
    obtain ⟨rfl, -, b2, b3⟩ := assign_grow h2
    refine Sim.right (Quiet.value _ e) fun v hv => ?_
    have r := toC_at (pub := false) p.ty (view_scope (ρ := ρ) (enter_scope (h := h) p.eq (fun _ => id) x)) h1 hv
    refine Sim.left (defined_eq (r.mono (to64 _)).stored) ((Sim.mark (e := .reveal [v]) rfl nofun).bind fun _ _ _ =>
      Sim.left (c := (v : Int)) (defined_eq ?_) (.pure ⟨set_scope p.eq x v, .set b2⟩))
    exact conv_keep (by rw [obj, top_bits (of_ne _), of_lim]; exact (r.mono b3).lt)
  | reveals y z =>
    intro h _ _ sc _ ρ t m hc p
    simp only [Stmt.wf, bind_ok, pure_ok, need_ok, exists_unit, bne_iff_ne] at hc
    obtain ⟨h1, h2, h3, rfl⟩ := hc
    refine Sim.right (Quiet.region _ y) fun r e1 => Sim.right (Quiet.region _ z) fun q e2 => Sim.right (Quiet.check _) fun _ hb => ?_
    refine Sim.left (p.moved (slice_ok h1).1 ⟨(slice_ok h2).1, (slice_ok h2).2.1⟩ e1 e2 (of_decide_eq_true hb) (written_ok h1 rfl) h3) ?_
    obtain ⟨k1, k2⟩ := copy_scope (d := ρ.ptr r) (q := ρ.ptr q) p.eq
    simp only [k1.read]
    exact Sim.emit rfl nofun ⟨k1, congrArg _ k2, fun i _ => congrArg (rd · i) k2⟩
  | commit y z b =>
    intro h _ _ sc _ ρ t m hc p
    have hk := hexec_keeps (O := O) hc p
    simp only [Stmt.wf, bind_ok, pure_ok, need_ok, exists_unit, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hc
    obtain ⟨h1, h2, h3, ⟨⟨⟨tp, -⟩, -⟩, h4⟩, rfl⟩ := hc
    refine Sim.right (Quiet.region _ y) fun r e1 => Sim.right (Quiet.region _ z) fun q e2 => Sim.right (Quiet.check _) fun _ hb => ?_
    have hl : r.len = q.len := of_decide_eq_true hb
    obtain ⟨k1, k2⟩ := copy_scope (d := ρ.ptr r) (q := ρ.ptr q) p.eq
    have hs : r.a ≠ q.a ∨ r = q := h4.imp (by rw [e1.1, e2.1]; exact id) fun e => by
      subst e
      obtain ⟨_, _, _⟩ := r; obtain ⟨_, _, _⟩ := q
      have := e1.1.trans e2.1.symm; have := Option.some.inj (e1.2.1.symm.trans e2.2.1); simp_all
    obtain ⟨c1, c2⟩ := p.ap.copy (e1.1 ▸ written_ok h1 rfl) e1.2.2.2 e2.2.2.2 hl hs
    have wy : (h.arr r.a).w = (h.arr q.a).w := by rw [e1.1, e2.1, (slice_ok h1).2.2, (slice_ok h2).2.2]
    have p' : Pre h _ sc ρ (copy (ρ.ptr r) (ρ.ptr q) t) (copy (ρ.ptr r) (ρ.ptr q) m) :=
      ⟨p.ap.kept c1, c2 ▸ p.ty.write (wy ▸ p.ty.read q), k1, k2 ▸ p.nv, p.sub⟩
    have i1 : isArr h y.a = .ok () := (bind_ok.1 h1).elim fun _ k => k.1
    have i3 : isArr h b = .ok () := (bind_ok.1 h3).elim fun _ k => k.1
    refine Sim.left (c := copy (ρ.ptr r) (ρ.ptr q) t) ?_ (Sim.left (check_eq tp) (Sim.left (p'.whole i1) (Sim.left (p'.whole i3) ?_)))
    · split
      · rename_i e
        obtain rfl : r = q := hs.resolve_left fun n => n (by rw [e1.1, e2.1]; exact beq_iff_eq.1 e)
        have := p.ap.inb r.a; have := p.ap.size r.a ▸ e1.2.2.2
        rw [copy_self (by rw [p.eq.arr]; simp only [Places.ptr]; omega)]; rfl
      · rename_i e
        simp only [S.run, p.moved (slice_ok h1).1 ⟨(slice_ok h2).1, (slice_ok h2).2.1⟩ e1 e2 hl (written_ok h1 rfl) fun n => e (beq_iff_eq.2 n), pure_bind]
    · rw [k1.read, ← e1.1]
      exact Sim.emit rfl nofun ⟨k1, congrArg _ k2, fun i _ => congrArg (rd · i) k2⟩
  | reply y z =>
    intro h _ _ sc _ ρ t m hc p
    simp only [Stmt.wf, bind_ok, pure_ok, need_ok, exists_unit] at hc
    obtain ⟨h1, h2, -, rfl⟩ := hc
    refine Sim.right (Quiet.region _ y) fun r e1 => Sim.right (Quiet.region _ z) fun q e2 => ?_
    refine Sim.left (p.span ⟨(slice_ok h1).1, (slice_ok h1).2.1⟩ e1) (Sim.left (p.span ⟨(slice_ok h2).1, (slice_ok h2).2.1⟩ e2) ?_)
    rw [p.eq.read]
    exact Sim.emit rfl nofun ⟨p.eq, .refl⟩

abbrev places (p : Proc) (ins : List Bytes) : Places := ins.zipIdx.map (fun (b, k) => ⟨k, 0, b.length⟩) ++ fresh ins.length p.head.locals
abbrev first (p : Proc) (ins : List Bytes) : St := p.head.frame [] (ins.map (·.toArray))
theorem entry_start {es extra : List Proc} (hP : (Program.check es extra).isOk = true) {p : Proc} (hp : p ∈ es) (O : Oracle) {ins : List Bytes}
    (hi : ∀ b ∈ ins, b.length < 2 ^ 64 ∧ AllBelow 256 b) (hf : p.head.fits 0 (ins.map (·.length)) = true) :
    Pre p.head [] [] (places p ins) ⟨.replicate p.head.vars.length junk, (first p ins).arrs⟩ (first p ins) ∧
      (places p ins).view (first p ins) = first p ins ∧
      trace O p ins = ((hexec (askO O) keepAll p.body (places p ins) (first p ins)).run.run []).2 := by
  obtain ⟨h1, h0, h2, -⟩ := entry_ok hP p hp
  let ρ : Places := ins.zipIdx.map (fun (b, k) => ⟨k, 0, b.length⟩) ++ fresh ins.length p.head.locals
  let m := p.head.frame [] (ins.map (·.toArray))
  have hat : ∀ a, ρ.at a = ⟨a, 0, (m.arr a).size⟩ ∨ ρ.at a = ⟨0, 0, 0⟩ ∧ m.arr a = #[] := fun a => by
    rw [frame_arr, List.getD_eq_getElem?_getD]
    rcases at_parts (ins.zipIdx.map fun (b, k) => ⟨k, 0, b.length⟩) ins.length p.head.locals a with ⟨r, h1, h2⟩ | ⟨k, x, rfl, h1, h2⟩ | ⟨h1, h2⟩
    · have ha : a < ins.length := by simpa using (List.getElem?_eq_some_iff.1 h1).1
      refine .inl (h2.trans ?_)
      simp [ha] at h1
      simp [← h1, List.getElem?_append_left, ha]
    · exact .inl (h2.trans (by simp [List.getElem?_append_right, h1]))
    · exact .inr ⟨h2, by rw [List.getElem?_eq_none (by simpa using h1)]; rfl⟩
  have hm : Apart (p.head.writable · = true) ρ m := by
    refine ⟨fun a => ?_, fun a c b i _ n x y => ?_⟩
    · rcases hat a with e | ⟨e, -⟩ <;> rw [e]
      · exact Nat.le_of_eq (Nat.zero_add _)
      · exact Nat.zero_le _
    · rcases hat a with e | ⟨e, -⟩ <;> rw [e] at x <;> rcases hat c with e' | ⟨e', -⟩ <;> rw [e'] at y <;>
        simp only [Region.has] at x y <;> omega
  have hv : ρ.view m = m := st_ext rfl (by simp [view_size, ρ, m, fresh, Head.frame]) fun a => by
    rw [view_arr]
    rcases hat a with e | ⟨e, e'⟩ <;> rw [e]
    · exact slice_all rfl
    · rw [e']; exact slice_zero
  have ht : Typed p.head m := by
    refine Typed.frame h1 (fun _ _ => lim_pos _) (by simpa [Function.comp_def] using hf) (fun j a ha => ?_) fun a ha => ?_
    · rw [h2 a (List.mem_of_getElem? ha), List.getD_eq_getElem?_getD, List.getElem?_map]
      cases e : ins[j]? with
      | none => exact Bnd.of_lt (by decide) fun _ hi => absurd hi (Nat.not_lt_zero _)
      | some b => exact Bnd.toArray (by decide) (hi b (List.mem_of_getElem? e)).2
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact (hi b hb).1
  refine ⟨⟨hm, hv.symm ▸ ht, ⟨rfl, by simp [Head.frame, h0], nofun⟩, by simp [Head.frame, h0], nofun⟩, hv, ?_⟩
  rw [← references_sound hP hp]; unfold heapTrace Proc.hrun; rw [check_eq hf, pure_bind]; rfl

/-- **The printed C.** For an entry that passes the static check, on byte strings shorter than 2^64 on which the semantics does
not fault, the tree that is printed runs without undefined behaviour and has the events of the semantics without the leakage. -/
theorem printed_sound {es extra : List Proc} (hP : (Program.check es extra).isOk = true) {p : Proc} (hp : p ∈ es) (O : Oracle) {ins : List Bytes}
    (hi : ∀ b ∈ ins, b.length < 2 ^ 64 ∧ AllBelow 256 b) (hn : .fault ∉ trace O p ins) : events O p ins = marks O p ins := by
  cases hf : p.head.fits 0 (ins.map (·.length))
  · rw [trace_of_not_fits O p ins hf] at hn; exact absurd List.mem_cons_self hn
  obtain ⟨-, -, -, sc, hc⟩ := entry_ok hP p hp
  obtain ⟨pre, -, e⟩ := entry_start hP hp O hi hf
  let ρ := places p ins
  let m := first p ins
  have k := claim (O := O) p.body hc pre [] nofun
  have q := rel_exec relLeak relLeak_emit (fun q => relLeak.pure (O q)) (toS p.head [] p.body).1 true ρ ⟨.replicate p.head.vars.length junk, m.arrs⟩ []
  rw [show events O p ins = _ from (congrArg Prod.snd q).symm]
  show (((toS p.head [] p.body).1.exec (askO O) keepMarks true ρ _).run.run []).2 = _
  rw [exec_quiet]
  unfold marks
  rw [e] at hn ⊢
  revert hn
  revert k
  rcases (hexec (askO O) keepAll p.body (places p ins) (first p ins)).run.run [] with ⟨_ | b, u⟩
  · exact fun k hn => congrArg Prod.snd (k.resolve_left hn)
  · exact fun ⟨_, _, k, _⟩ _ => congrArg Prod.snd k

end Threshold.Lang.C
