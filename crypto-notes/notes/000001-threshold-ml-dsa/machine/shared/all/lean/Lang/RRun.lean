import Lang.RRunB
/-! The printed Rust has the events of the semantics. -/
namespace Threshold.Lang.Rust
open C (Sim Quiet At Each Pre Keep After view_scope junk_scope check_eq mapM_pure hexec_keeps var_set set_scope assign_grow copy_scope copy_self)
variable {O : Oracle} {h g : Head} {mu ix sc sc' : List Nat} {ρ : Places} {t m : St} {top : Bool}

theorem claim (c : Stmt) : Claim O c := by
  induction c with
  | skip => intro _ _ _ _ _ _ _ _ _ hc p; exact .pure ⟨pure_ok.1 hc ▸ p.eq, .refl⟩
  | stop =>
    intro _ _ _ _ _ _ _ _ _ hc p
    simp only [Stmt.wf, bind_ok, need_ok, exists_unit] at hc
    exact Sim.left (check_eq hc.1) .stop
  | seq a b iha ihb =>
    intro _ _ _ _ _ _ _ _ _ hc p
    obtain ⟨_, h1, h2⟩ := bind_ok.1 hc
    simp only [toS, S.run, hexec, toS_scope a h1]
    exact (iha.pre h1 p).bind fun _ _ k => (ihb h2 k.1).mono fun _ _ q => ⟨q.1, k.2.trans q.2⟩
  | set x e =>
    intro h _ _ _ sc _ ρ t m hc p
    obtain ⟨_, h1, h2⟩ := bind_ok.1 hc
    obtain ⟨rfl, -, b2, b3⟩ := assign_grow h2
    refine Sim.right (Quiet.value _ e) fun v hv => Sim.left (c := v) (defined_eq ?_) (.pure ⟨set_scope p.eq x v, .set b2⟩)
    refine update_at p.ty (view_scope (enter_scope p.eq (fun _ => id) x)) h1 hv b3 fun a _ k => ?_
    rw [Bool.and_eq_true, beq_iff_eq] at k
    have e : t.var x = m.var x := p.eq.var x (by simpa using k.1)
    exact ⟨e ▸ p.ty.var x, k.2 ▸ congrArg some e.symm⟩
  | put a i e =>
    intro h _ _ _ sc _ ρ t m hc p
    simp only [Stmt.wf, bind_ok, pure_ok, exists_unit] at hc
    obtain ⟨h1, h2, rfl⟩ := hc
    refine Sim.right (Quiet.shown _ i) fun j hj => Sim.right (Quiet.value _ e) fun v hv => Sim.right (Quiet.check _) fun _ hb => ?_
    refine Sim.left (defined_eq (index_at (val_at p (slice_ok h1).1 hj (Nat.le_refl _)) hj)) (Sim.left (check_eq hb) (Sim.left (c := v) (defined_eq ?_)
      (.pure ⟨p.eq.change .., rfl, fun _ _ => rfl⟩)))
    refine update_at p.ty (view_scope p.eq) (slice_ok h1).2.1 hv (narrow_le h2) fun b _ k => ?_
    rw [Bool.and_eq_true, beq_iff_eq] at k
    rw [(view_scope p.eq).arr, k.1]
    refine ⟨p.ty.arr a j, ?_⟩
    simp only [Expr.eval, hj, Option.bind_eq_bind, Option.bind_some, given, p.ap.size, if_pos (of_decide_eq_true hb)]
  | ite c a b iha ihb =>
    intro h _ _ _ sc _ ρ t m hc p
    simp only [Stmt.wf, bind_ok, pure_ok, exists_unit] at hc
    obtain ⟨h1, _, h2, _, h3, rfl⟩ := hc
    refine Sim.right (Quiet.shown _ c) fun v hv => ?_
    obtain ⟨u, hu, e⟩ := cond_at p.ty (view_scope (ρ := ρ) p.eq) h1 hv
    refine Sim.left (defined_eq hu) ?_
    by_cases z : v = 0
    · rw [if_pos z, if_pos (e.2 z)]
      exact Sim.post (ihb h3 p) fun _ _ q => ⟨leave_scope b (q.1.mono (wf_grows b h3)) fun _ => id, q.2⟩
    · rw [if_neg z, if_neg fun k => z (e.1 k)]
      exact Sim.post (iha h2 p) fun _ _ q => ⟨leave_scope a (q.1.mono (wf_grows a h2)) fun _ => id, q.2⟩
  | «for» i lo hi b ih =>
    intro h _ _ ix sc _ ρ t m hc p
    simp only [Stmt.wf, bind_ok, pure_ok, need_ok, exists_unit, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨h1, h2, h3, _, h4, rfl⟩ := hc
    have ni : i ∉ sc := by simpa using h3.1.2
    refine Sim.right (Quiet.shown _ lo) fun l hl => Sim.right (Quiet.shown _ hi) fun u hu => ?_
    have rl := val_at (b := false) p h1 hl (le64 _)
    have ru := val_at (b := true) p h2 hu (le64 _)
    have b1 : l < 2 ^ 64 := rl.lt
    have b2 : u < 2 ^ 64 := ru.lt
    exact Sim.left (defined_eq rl.ev) (Sim.left (defined_eq ru.ev) (Sim.left (check_eq (decide_eq_true (ru.ty (toR_sure (.inl rfl)))))
      (Sim.post (loop_sim ih h4 ni h3.2 _ l t m (by omega) p .refl) fun _ _ q => ⟨junk_scope q.1 ni, q.2⟩)))
  | call g body res x args arrs ih => exact fun hc p => call_sim ih hc p
  | xof d y ys =>
    intro h top _ _ sc _ ρ t m hc p
    simp only [Stmt.wf, bind_ok, pure_ok, exists_unit] at hc
    obtain ⟨h1, h2, -, rfl⟩ := hc
    refine Sim.right (Quiet.mapM (Quiet.region _) ys) fun rs e1 => Sim.right (Quiet.region _ y) fun r e2 => Sim.right (Quiet.leak rfl) fun _ _ => ?_
    have e : Each (fun y r => Span.run keepAll ρ t y = (pure r : Comp Region)) (ys.map (span h top [y.a] false none)) (rs.map ρ.ptr) := by
      replace h2 := forM_ok h2
      clear h1 e2
      induction e1 with
      | nil => exact .nil
      | cons q _ ih =>
        have w := slice_ok (h2 _ List.mem_cons_self)
        exact .cons (span_at p ⟨w.1, w.2.1⟩ q rfl) (ih fun a k => h2 a (List.mem_cons_of_mem _ k))
    refine Sim.left (span_at p ⟨(slice_ok h1).1, (slice_ok h1).2.1⟩ e2 rfl) (Sim.left (mapM_pure e) ?_)
    rw [List.flatMap_map, p.eq.read]
    exact (Sim.xof d _ _).bind fun _ _ k => .pure ⟨k ▸ p.eq.write .., rfl, fun _ _ => rfl⟩
  | reveal x e =>
    intro h _ _ _ sc _ ρ t m hc p
    obtain ⟨_, h1, h2⟩ := bind_ok.1 hc
    obtain ⟨rfl, -, b2, b3⟩ := assign_grow h2
    refine Sim.right (Quiet.value _ e) fun v hv => ?_
    have r := toR_at (q := false) p.ty (view_scope (ρ := ρ) (enter_scope (h := h) (mu := ‹_›) p.eq (fun _ => id) x)) h1 hv (le64 _)
    have l : v % (Ty.of (h.var x).w).lim = v := Nat.mod_eq_of_lt (val_at (b := false) p h1 hv b3).lt
    refine Sim.left (defined_eq r.ev) (Sim.emit rfl nofun ?_)
    simp only [obj, l]
    exact ⟨set_scope p.eq x v, .set b2⟩
  | reveals y z =>
    intro h _ _ _ sc _ ρ t m hc p
    simp only [Stmt.wf, bind_ok, pure_ok, need_ok, exists_unit, bne_iff_ne] at hc
    obtain ⟨h1, h2, h3, rfl⟩ := hc
    refine Sim.right (Quiet.region _ y) fun r e1 => Sim.right (Quiet.region _ z) fun q e2 => Sim.right (Quiet.check _) fun _ hb => ?_
    refine Sim.left (moved_at p ⟨(slice_ok h1).1, (slice_ok h1).2.1⟩ ⟨(slice_ok h2).1, (slice_ok h2).2.1⟩ e1 e2 (of_decide_eq_true hb) h3) ?_
    obtain ⟨k1, k2⟩ := copy_scope (d := ρ.ptr r) (q := ρ.ptr q) p.eq
    simp only [k1.read]
    exact Sim.emit rfl nofun ⟨k1, congrArg _ k2, fun i _ => congrArg (rd · i) k2⟩
  | commit y z b =>
    intro h _ _ _ sc _ ρ t m hc p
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
    refine Sim.left (c := copy (ρ.ptr r) (ρ.ptr q) t) ?_ (Sim.left (check_eq tp) (Sim.left (whole_at p' i1) (Sim.left (whole_at p' i3) ?_)))
    · split
      · rename_i e
        obtain rfl : r = q := hs.resolve_left fun n => n (by rw [e1.1, e2.1]; exact beq_iff_eq.1 e)
        have := p.ap.inb r.a; have := p.ap.size r.a ▸ e1.2.2.2
        rw [copy_self (by rw [p.eq.arr]; simp only [Places.ptr]; omega)]; rfl
      · rename_i e
        simp only [S.run, moved_at p ⟨(slice_ok h1).1, (slice_ok h1).2.1⟩ ⟨(slice_ok h2).1, (slice_ok h2).2.1⟩ e1 e2 hl fun n => e (beq_iff_eq.2 n), pure_bind]
    · rw [k1.read, ← e1.1]
      exact Sim.emit rfl nofun ⟨k1, congrArg _ k2, fun i _ => congrArg (rd · i) k2⟩
  | reply y z =>
    intro h _ _ _ sc _ ρ t m hc p
    simp only [Stmt.wf, bind_ok, pure_ok, need_ok, exists_unit] at hc
    obtain ⟨h1, h2, -, rfl⟩ := hc
    refine Sim.right (Quiet.region _ y) fun r e1 => Sim.right (Quiet.region _ z) fun q e2 => ?_
    refine Sim.left (span_at p ⟨(slice_ok h1).1, (slice_ok h1).2.1⟩ e1 rfl) (Sim.left (span_at p ⟨(slice_ok h2).1, (slice_ok h2).2.1⟩ e2 rfl) ?_)
    rw [p.eq.read]
    exact Sim.emit rfl nofun ⟨p.eq, .refl⟩

/-- **The printed Rust.** For an entry that passes the static check, on byte strings shorter than 2^64 on which the semantics does
not fault, the tree that is printed runs without a panic and has the events of the semantics without the leakage. -/
theorem printed_sound {es extra : List Proc} (hP : (Program.check es extra).isOk = true) {p : Proc} (hp : p ∈ es) (O : Oracle) {ins : List Bytes}
    (hi : ∀ b ∈ ins, b.length < 2 ^ 64 ∧ AllBelow 256 b) (hn : .fault ∉ trace O p ins) : events O p ins = marks O p ins := by
  cases hf : p.head.fits 0 (ins.map (·.length))
  · rw [trace_of_not_fits O p ins hf] at hn; exact absurd List.mem_cons_self hn
  obtain ⟨-, h0, -, sc, hc⟩ := entry_ok hP p hp
  obtain ⟨pre, -, e⟩ := C.entry_start hP hp O hi hf
  let ρ := C.places p ins
  let m := C.first p ins
  have k := claim (O := O) p.body (mu := (again [] p.body).1) hc pre [] nofun
  have q := rel_exec relLeak relLeak_emit (fun q => relLeak.pure (O q)) (toS p.head true (again [] p.body).1 [] p.body).1 true ρ ⟨.replicate p.head.vars.length junk, m.arrs⟩ []
  unfold events timed bodyOf
  rw [h0]
  refine (congrArg Prod.snd q).symm.trans ?_
  show (((toS p.head true (again [] p.body).1 [] p.body).1.exec (askO O) keepMarks true ρ _).run.run []).2 = _
  rw [exec_quiet]
  unfold marks
  rw [e] at hn ⊢
  revert hn
  revert k
  rcases (hexec (askO O) keepAll p.body (C.places p ins) (C.first p ins)).run.run [] with ⟨_ | b, u⟩
  · exact fun k hn => congrArg Prod.snd (k.resolve_left hn)
  · exact fun ⟨_, _, k, _⟩ _ => congrArg Prod.snd k

end Threshold.Lang.Rust
