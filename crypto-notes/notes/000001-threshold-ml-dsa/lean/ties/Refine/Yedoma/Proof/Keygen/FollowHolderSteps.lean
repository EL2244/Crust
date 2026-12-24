import Refine.Yedoma.Proof.Keygen.FollowHolderWork
/-! # Absorbing, picking, the points and the side follow their steps -/
namespace Refine.Yedoma.Proof.Keygen
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Keygen Deal
open _root_.seed_engine (Abort)
open Refine.SeedEngine (Matches Words64)
open Common (q Fq)
set_option linter.unusedSectionVars false
variable [X : Engine] (W : Words64) (B : BelowRun) {c : keygen.Keygen} {L : Layout} (hl : IsLayout c.layout L) {r r' : X.Run}
include W B hl

theorem absorb_follows (run : (holder c L).absorb r = some ((), r')) : keygen.Keygen.absorb c r ⦃ r2 => r2 = r' ⦄ := by
  simp only [Holder.absorb, run_bind] at run
  obtain ⟨all, r1, e1, e2⟩ := run
  have hd := hl.2.2.1
  unfold keygen.Keygen.absorb keygen.Keygen.absorb_loop
  step with ((B.lanes W).2.2.2.2.2 _ _ hd).1 as ⟨v, ev⟩
  refine spec_bind (list_follows _ _ L.slots (fun _ (x : X.Run × alloc.vec.Vec Secrets) y t => x.1 = t ∧ secrets x.2.val = y)
    (fun x => x.1 = r1 ∧ secrets x.2.val = all) _ _ _ (by simp [slots_eq hl]) e1 ⟨rfl, ev⟩ ?_ ?_) ?_
  · rintro i it it' ⟨t, v⟩ y _ z u - hi e ⟨rfl, rfl⟩ h run
    simp only [run_bind, run_shown, run_lift] at run
    obtain ⟨_, _, e0, sh, _, ⟨eo, e3⟩, run⟩ := run
    cases e0; cases e3
    simp only [slots_eq hl, List.getElem_map, show (0#usize).val = 0 from rfl, Nat.sub_zero] at eo run
    simp only [keygen.Keygen.absorb_loop.body, e, bind_tc_ok, alloc.vec.Vec.deref_mut, lift]
    step as ⟨x, ex⟩
    step with ((B.pieces W).2.2.1 t (alloc.vec.Vec.deref x.opened)).2 sh (by rw [ex, deref_val]; exact eo) as ⟨s, es, _⟩
    step as ⟨l, el⟩
    step with (B.plays W _ _ hd t l c.me v.slice).2.2.2 (alloc.vec.Vec.deref s) z u (by
      rw [deref_val, es, el, ex]; exact run) as ⟨t', n', e4, e5⟩
    exact ⟨_, rfl, e4, e5⟩
  · rintro it it' ⟨t, v⟩ e h
    simpa [keygen.Keygen.absorb_loop.body, e] using h
  · rintro ⟨t, v⟩ ⟨rfl, rfl⟩
    exact spec_mono ((B.plays W _ _ hd t ⟨false, 0#usize, 0#usize, .new _, .new _⟩ c.me (alloc.vec.Vec.deref v)).2.2.1 true r' (by rw [deref_val]; exact e2)) fun _ h => h

omit hl in
theorem kept_follows (x : keygen.Slot) {k} (run : Holder.keptLanes (.of x) r = some (k, r')) :
    r' = r ∧ (∀ a ∈ k, a < lanes) ∧ keygen.kept_lanes r x ⦃ v => nats v.val = k ⦄ := by
  simp only [Holder.keptLanes, run_bind, run_need] at run
  obtain ⟨_, _, ⟨⟨h6, hc⟩, e0⟩, run⟩ := run
  cases e0
  have one : ∀ i out t z u, (if out.length < (Slot.of x).count then do
      pure (if (← Pieces.number (← Play.shown) ((Slot.of x).digits.drop 6) i) ≠ 0 then out ++ [i] else out) else pure out : Play.Plays _) t =
      some (z, u) → u = t ∧ if out.length < x.count.val then ∃ n, Pieces.number (replies t) (x.digits.val.drop 6) i = some n ∧
        z = if n ≠ 0 then out ++ [i] else out else z = out := fun i out t z u e => by
    rw [run_ite] at e
    split at e
    · rename_i h
      simp only [run_bind, run_shown, run_lift, run_pure] at e
      obtain ⟨_, _, e0, n, _, ⟨en, e1⟩, e2⟩ := e
      cases e0; cases e1; cases e2
      exact ⟨rfl, by rw [if_pos (show out.length < x.count.val from h)]; exact ⟨n, en, rfl⟩⟩
    · rename_i h
      cases e
      exact ⟨rfl, by rw [if_neg (show ¬ out.length < x.count.val from h)]⟩
  have facts := foldlM_keeps (fun _ (o : List ℕ) u => u = r ∧ ∀ a ∈ o, a < lanes) run ⟨rfl, nofun⟩ fun i h o t z u hp e => by
    obtain ⟨e1, e2⟩ := one _ _ _ _ _ e
    refine ⟨e1.trans hp.1, fun a m => ?_⟩
    split at e2
    · obtain ⟨n, -, rfl⟩ := e2
      split at m
      · rcases List.mem_append.1 m with m | m
        · exact hp.2 a m
        · simp at m h; omega
      · exact hp.2 a m
    · exact hp.2 a (e2 ▸ m)
  refine ⟨facts.1, facts.2, ?_⟩
  have := big
  simp only [lanes] at hc
  replace h6 : 6 ≤ x.digits.val.length := h6
  unfold keygen.kept_lanes keygen.kept_lanes_loop
  step as ⟨l, el⟩
  have el' : Lines.of l = (Slot.of x).short := by rw [el]; rfl
  step with count_spec' W B l (by rw [el']; omega) as ⟨n, en⟩
  rw [el'] at en
  refine range_follows _ _ (fun i v y t => nats v.val = y ∧ y.length ≤ i ∧ t = r) _ _ _ en run ⟨rfl, by simp, rfl⟩ ?_ ?_
  · rintro i it it' v y t z u hi e ⟨rfl, hy, rfl⟩ run
    obtain ⟨rfl, e2⟩ := one _ _ _ _ _ run
    simp only [keygen.kept_lanes_loop.body, e, bind_tc_ok]
    rw [nats_length] at e2 hy
    split
    · rw [if_pos (by scalar_tac)] at e2
      obtain ⟨k, ek, rfl⟩ := e2
      step as ⟨s, es, _⟩
      step with number_spec W B s i es rfl ek as ⟨a, ea, _⟩
      split
      · step as ⟨b, eb⟩
        step as ⟨o, eo⟩
        have : b.val = i.val := by rw [eb]; scalar_tac
        rw [if_pos (by scalar_tac)]
        exact ⟨_, rfl, by simp [eo, nats, this], by simp [hy]⟩
      · rw [if_neg (by scalar_tac)]
        exact spec_of_eq rfl ⟨_, rfl, by simp; omega⟩
    · rw [if_neg (by scalar_tac)] at e2
      exact spec_of_eq rfl ⟨_, rfl, e2.symm, by rw [e2, nats_length]; omega, trivial⟩
  · rintro it it' v e h
    simpa [keygen.kept_lanes_loop.body, e] using h.1

theorem pick_follows (s : Usize) {x} (hx : c.layout.slots.val[s.val]? = some x) {g h}
    (run : (holder c L).pick (.of x) s.val r = some ((g, h), r')) :
    keygen.Keygen.pick_in c r s ⦃ b c' r2 => b = g ∧ r2 = r' ∧ c'.layout = c.layout ∧ holder c' L = h ⦄ := by
  obtain ⟨hs, ex⟩ := List.getElem?_eq_some_iff.1 hx
  simp only [Holder.pick, run_bind] at run
  obtain ⟨k, r1, ek, run⟩ := run
  obtain ⟨e0, hk, fk⟩ := kept_follows W B x ek
  subst r1
  unfold keygen.Keygen.pick_in
  step as ⟨x', ex'⟩
  rw [ex] at ex'
  subst x'
  step with fk as ⟨v, ev⟩
  subst ev
  rw [run_ite, nats_length] at run
  split
  · rw [if_pos (by change _ < x.count.val; scalar_tac)] at run
    cases run
    exact spec_of_eq rfl ⟨rfl, rfl, rfl, rfl⟩
  · rw [if_neg (by change ¬ _ < x.count.val; scalar_tac)] at run
    simp only [run_bind, run_entry, run_need] at run
    obtain ⟨d, _, ⟨hd, e1⟩, p, r2, ep, _, r3, eg, _, _, ⟨⟨h1, h2⟩, e2⟩, run⟩ := run
    cases e1; cases e2
    simp only [holder, secrets, secret, List.length_map, nats_length, List.getElem_map, lanes] at hd h1 h2 ep
    have hv : v.val.length < 2 ^ 24 := by simpa [lanes] using (run_changes.1 eg).1.1
    have := big
    step as ⟨z, ez⟩
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    obtain ⟨e3, ea⟩ := at_lanes_follows (alloc.vec.Vec.deref z.val) (alloc.vec.Vec.deref v) (by rw [deref_val, deref_val, ez]; exact ep)
    subst r2
    have lp := mapM_length ep
    step with ea as ⟨pts, epts⟩
    subst epts
    have cl : alloc.vec.CloneVec.clone core.clone.CloneU32 v = ok v := by
      obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU32.clone) (s := v.slice) fun _ _ => rfl)
      simp [alloc.vec.CloneVec.clone, e, ← h]
    have gp : yedoma.seed_engine.run.Run.give_picks r x.picks v = ok r3 := give_picks_run eg
    simp only [cl, bind_tc_ok, gp]
    simp only [nats_length] at lp
    cases hw : x.long with
    | none =>
      simp only [Slot.of, hw, Option.elim, run_pure] at run
      cases run
      simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, wipe, uncurry_apply_pair]
      step with extend32 c.long.val (alloc.vec.Vec.deref pts) (by rw [deref_val]; omega) as ⟨l, el⟩
      step as ⟨o, eo⟩
      simp [holder, eo, el, secret]
    | some w =>
      simp only [Slot.of, hw, Option.elim, run_bind, run_pure] at run
      obtain ⟨_, r4, e4, e5⟩ := run
      cases e5
      obtain ⟨w1, w2⟩ := w
      simp only [uncurry_apply_pair, give_residues_run e4, bind_tc_ok]
      step as ⟨o, eo⟩
      simp [holder, eo]

omit hl in
theorem short_follows (x : keygen.Slot) (kept sums : Slice U32) (k : U32) (kc : ℕ) (hk : k.val < 1021) (ek : (k.val : ZMod 1021) = kc + 4)
    (hd : x.digits.val.length = 10) (hc : x.count.val < lanes) (hs : ∀ a ∈ sums.val, a.val < 1021) {out}
    (run : (List.range x.count.val).mapM (fun i => do
      let l ← entry (nats kept.val) i
      let fold := (← Pieces.number (← Play.shown) (x.digits.val.take 6) i) + 64 * (← Pieces.number (← Play.shown) (x.digits.val.drop 6) l)
      pure ((fold - (kc + 4) - (← entry (nats sums.val) l) : ZMod 1021)).val : ℕ → Play.Plays ℕ) r = some (out, r')) :
    r' = r ∧ keygen.short_points r x kept sums k ⦃ v => nats v.val = out ⦄ := by
  have lift {α : Type} (o : Option α) : Still (liftM o : Play.Plays α) := fun _ _ h => (run_lift.1 h).2
  have shown : Still Play.shown := fun _ _ h => by rw [run_shown.1 h]
  refine ⟨Still.mapM (fun i => .bind (.entry _ _) fun _ => .bind shown fun _ => .bind (lift _) fun _ => .bind shown fun _ =>
    .bind (lift _) fun _ => .bind (.entry _ _) fun _ => .pure _) _ _ _ run, ?_⟩
  have := big
  simp only [lanes] at hc
  unfold keygen.short_points keygen.short_points_loop
  refine map_follows _ _ _ (fun v y t => nats v.val = y ∧ t = r) _ _ _ (by simp) run ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' v y t z u hi e hy ⟨rfl, rfl⟩ run
    simp only [run_bind, run_shown, run_lift, run_entry, run_pure, List.getElem_range] at run
    obtain ⟨l, _, ⟨hl, e1⟩, _, _, e2, a, _, ⟨ea, e3⟩, _, _, e4, b, _, ⟨eb, e5⟩, m, _, ⟨hm, e6⟩, e7⟩ := run
    cases e1; cases e2; cases e3; cases e4; cases e5; cases e6; cases e7
    simp only [nats_length, List.length_range] at hl hy hi
    simp only [nats, List.getElem_map, List.length_map] at hm eb ⊢
    simp only [keygen.short_points_loop.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨lane, el⟩
    have el' : lane.val = kept.val[i.val].val := by rw [el, e1]; simp
    step as ⟨s, es, _⟩
    step with number_spec W B s i (by simpa using es) rfl ea as ⟨a', ea', ha⟩
    step as ⟨s1, es1, _⟩
    step with number_spec W B s1 lane es1 el' eb as ⟨b', eb', hb⟩
    simp only [List.length_take, List.length_drop, hd] at ha hb
    step as ⟨i4, e4⟩
    step as ⟨f, ef⟩
    step with B.short.1 f as ⟨i5, e5⟩
    step with (B.short.2.1 i5 k (by omega) hk).2.1 as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    have h7 : i7.val < 1021 := hs _ (by simp [e7])
    step with (B.short.2.1 i6 i7 (by omega) h7).2.1 as ⟨i8, e8⟩
    step as ⟨o, eo⟩
    refine ⟨_, rfl, ?_⟩
    have : i8.val = ((a + 64 * b : ℕ) - (kc + 4) - (sums.val[kept.val[i.val].val].val : ℕ) : ZMod 1021).val := by
      have p : ((1021 : ℕ) : ZMod 1021) = 0 := ZMod.natCast_self _
      rw [e8, ← ZMod.val_natCast, Nat.cast_sub (by omega), Nat.cast_add, p, e6, ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, p,
        e5, ZMod.natCast_mod, ek, ef, e4, ea', eb', e7]
      simp [el']
    simp [eo, this]
  · rintro it it' v e h
    simpa [keygen.short_points_loop.body, e] using h.1

theorem points_follows (s : Usize) {x} (hx : c.layout.slots.val[s.val]? = some x) {h}
    (run : (holder c L).points (.of x) s.val r = some (h, r')) :
    keygen.Keygen.residues_in c r s ⦃ c' r2 => r2 = r' ∧ c'.layout = c.layout ∧ holder c' L = h ⦄ := by
  obtain ⟨hs, ex⟩ := List.getElem?_eq_some_iff.1 hx
  simp only [Holder.points, run_bind, run_entry, run_need] at run
  obtain ⟨sums, r1, em, k, _, ⟨hk, e1⟩, _, _, ⟨⟨h10, hc, h1, h2, hq⟩, e2⟩, out, r2, eo, run⟩ := run
  have e5 : r1 = r := mixed_still _ _ _ _ em
  subst r1
  cases e1; cases e2
  simp only [holder, secret, List.length_map, nats_length, lanes] at hk h1 h2
  have := big
  unfold keygen.Keygen.residues_in
  step as ⟨x', ex'⟩
  rw [ex] at ex'
  subst x'
  step with ((B.codes.2.2 _ _ hl.1 hl.2.1).2.2.2.2.2.2.1) as ⟨kc, ekc⟩
  step with (B.short.2.1 kc 4#u32 (by rw [ekc]; exact Nat.mod_lt _ (by decide)) (by decide)).1 as ⟨k4, ek4⟩
  step as ⟨l1, e1⟩
  step with (B.plays W _ _ hl.2.2.1 r l1 0#usize (Slice.new _)).2.1 _ (by rw [e1]; exact em) as ⟨form, ef⟩
  step as ⟨v, ev⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  obtain ⟨e3, es⟩ := short_follows W B x (alloc.vec.Vec.deref v) (alloc.vec.Vec.deref form.val) k4 L.code.shortConstant (by omega)
    (by rw [ek4, ekc, ZMod.natCast_mod]; simp) h10 hc (fun a m => hq _ (by rw [← ef]; exact List.mem_map_of_mem (by simpa using m)))
    (out := out) (r := r) (r' := r2) (by
      simp only [deref_val, ev]
      rw [← ef] at eo
      simpa [holder, secret, Slot.of, First.of] using eo)
  subst r2
  have lp := mapM_length eo
  step with es as ⟨pts, epts⟩
  subst epts
  simp only [nats_length, List.length_range] at lp
  replace hc : x.count.val < 2 ^ 24 := hc
  replace lp : pts.val.length = x.count.val := lp
  have plain : (holder c L).short ++ nats pts.val = (holder c L).short ++ nats pts.val → ∀ {post : keygen.Keygen × X.Run → Prop},
      (∀ l : alloc.vec.Vec U32, l.val = c.short.val.val ++ pts.val → post ({ c with short := ⟨l⟩ }, r)) →
      (do let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 c.short.val pts.deref
          ok (({ c with short := ⟨v3⟩ }, r) : keygen.Keygen × X.Run)) ⦃ post ⦄ := fun _ _ hp => by
    step with extend32 c.short.val (alloc.vec.Vec.deref pts) (by rw [deref_val]; omega) as ⟨l, el⟩
    exact hp l (by simpa using el)
  obtain ⟨cnt, lns, tr, opened, picks, digits, long, short⟩ := x
  rcases long with _ | ⟨a1, a2⟩
  · cases run
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, wipe, uncurry_apply_pair]
    exact plain rfl fun l el => by simp [holder, secret, el]
  rcases short with _ | ⟨b1, b2⟩
  · cases run
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, wipe, uncurry_apply_pair]
    exact plain rfl fun l el => by simp [holder, secret, el]
  simp only [Slot.of, Option.map_some, run_bind, run_pure] at run
  obtain ⟨mv, r3, e6, _, r4, e7, e8⟩ := run
  cases e8
  obtain ⟨e9, sm, fm, rfl, lm, -⟩ := residues_run e6
  subst r3
  have gr : yedoma.seed_engine.run.Run.give_residues r b1 pts = ok r' := give_residues_run e7
  simp only [lanes] at lm
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, uncurry_apply_pair, fm, gr]
  step with extend32 c.long.val sm (by omega) as ⟨l, el⟩
  simp [holder, secret, el]

theorem side_follows {o} (run : (holder c L).side r = some (o, r')) :
    keygen.Keygen.side c r ⦃ res r2 => r2 = r' ∧ Matches (fun _ _ => True) res o ⦄ := by
  simp only [Holder.side, run_bind, run_shown, run_lift, run_need] at run
  obtain ⟨_, _, e0, w, _, ⟨ew, e1⟩, _, _, ⟨h4, e2⟩, run⟩ := run
  cases e0; cases e1; cases e2
  have er : L.rho = c.layout.rho ∧ L.t = c.layout.t.val := by rw [hl.2.2.2.2.2]; exact ⟨rfl, rfl⟩
  obtain ⟨s, fs, rfl⟩ := shown_bits ew
  replace fs : yedoma.seed_engine.run.Run.public_bits r c.layout.rho = ok s := er.1 ▸ fs
  unfold keygen.Keygen.side
  simp only [fs, bind_tc_ok]
  step with seed_spec s h4 as ⟨a, ea⟩
  step with Mldsa.try_expand_a_exact .MlDsa65 a as ⟨m, b, hm, _, hb⟩
  rw [ea] at hm hb
  rw [run_ite] at run
  split
  · rename_i hb'
    rw [if_pos (hb ▸ hb')] at run
    simp only [run_bind, run_need, run_map] at run
    obtain ⟨_, _, ⟨⟨hn, hq⟩, e3⟩, _, r2, eg, e4⟩ := run
    cases e3; cases e4
    replace hn : 2816 ≤ c.long.val.val.length := by simpa [holder, secret] using hn
    step as ⟨v, ev⟩
    simp only [zeroize.Zeroizing.new, bind_tc_ok, lift, Array.to_slice_mut, uncurry_apply_pair,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step with side0_spec c.long _ hn hq as ⟨s1, a1, a2⟩
    step with Mldsa.times_spec (k := 6) (l := 5) m _ s1.to_slice (Array.repeat 6#usize (Array.repeat 256#usize 0#u32)).to_slice hm
      (by simpa using a1) (by rw [Array.val_to_slice]; exact (Std.Array.property (Array.repeat 6#usize (Array.repeat 256#usize 0#u32))).ge) as ⟨t, t1, t2, t3⟩
    have lt : t.val.length = 6 := by simpa using t3.1
    have et := Array.from_slice_val (Array.repeat 6#usize (Array.repeat 256#usize 0#u32)) t (by simpa using lt)
    step with side1_spec c.long ⟨v⟩ _ hn hq (by rw [et]; exact t1) (by rw [ev, List.length_replicate]; simp [profile.LOW]) as ⟨f, ef⟩
    step with wipe_polys
    step with wipe_polys
    step with ((B.pieces W).2.2.1 r (alloc.vec.Vec.deref c.layout.t)).1 (alloc.vec.Vec.deref f.val) r' (by
      rw [deref_val, deref_val, ← er.2]
      rw [et, t2, Array.val_to_slice, a2] at ef
      rw [show nats f.val.val = image (seed s.val) (secret c.long) from ef]
      exact eg) as ⟨r3, e5⟩
    exact ⟨e5, trivial⟩
  · rename_i hb'
    rw [if_neg (hb ▸ hb')] at run
    cases run
    exact spec_of_eq rfl ⟨rfl, rfl⟩

end Refine.Yedoma.Proof.Keygen
