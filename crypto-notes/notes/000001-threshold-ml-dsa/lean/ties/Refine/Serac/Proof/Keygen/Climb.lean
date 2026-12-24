import Refine.Serac.Proof.Keygen.Trees
/-! # One level of a tree -/
noncomputable section
namespace Refine.Serac.Proof.Keygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open seed_engine (Abort run.Run store.Data keys.Keys)
open seed_engine.program (Wire Public)
open Refine.Serac.Keygen Turn
open serac.keygen (compare.Nodes compare.Tree)
variable {n : compare.Nodes} {x : Nodes} {a w : ℕ} {r : run.Run}

/-- One row of a level: the last place, and then the kept values. -/
theorem row_get {l kept : List U64} {c half next o p : ℕ} {y : U64} (hn : half ≤ next) (h1 : 0 < next) (hl : (c + 1) * next ≤ l.length)
    (hk : o + half ≤ kept.length) (hp : p = o + half) : let l' := (l.set ((c + 1) * next - 1) y).setSlice! (c * next) (kept.slice o p)
    l'.length = l.length ∧ (∀ i < c * next, l'[i]! = l[i]!) ∧ (∀ j < half, l'[c * next + j]! = kept[o + j]!) ∧
      (half < next → l'[c * next + (next - 1)]! = y) := by
  have lk : (kept.slice o p).length = half := by simp [List.slice]; omega
  have e : (c + 1) * next = c * next + next := by ring
  obtain ⟨a, b⟩ := slice_get (l := l.set ((c + 1) * next - 1) y) (s := kept.slice o p) (a := c * next) (by simp only [List.length_set, lk]; omega)
  refine ⟨by simpa using a, fun i hi => ?_, fun j hj => ?_, fun h => ?_⟩ <;> rw [b, lk]
  · rw [if_neg (by omega), get_set _ _ _ _ (by omega), if_neg (by omega)]
  · rw [if_pos (by omega), cut_get _ (by omega)]; congr 1; omega
  · rw [if_neg (by omega), get_set _ _ _ _ (by omega), if_pos (by omega)]

set_option maxHeartbeats 800000 in
theorem join_body (z z1 : zeroize.Zeroizing (alloc.vec.Vec U64)) (kept : Slice U64) (wd m hf nx c : Usize) (p q : alloc.vec.Vec U64) {it it'} {A B : ℕ}
    (e : nextOf it = ok (some c, it')) (m1 : (c.val + 1) * wd.val ≤ A) (m2 : (c.val + 1) * nx.val ≤ B) (hA : A ≤ 1024) (hB : B ≤ 1024)
    (s2 : z.val.val.length = A) (s3 : z1.val.val.length = A) (I1 : p.val.length = B) (I2 : q.val.length = B) (hc : c.val < 16)
    (h1 : 0 < wd.val) (h2 : 0 < nx.val) (h3 : hf.val ≤ nx.val) (m3 : m.val + (c.val + 1) * hf.val ≤ kept.val.length) (lk : kept.val.length ≤ 2048) :
    compare.Nodes.join_loop.body z z1 kept wd m hf nx it p q ⦃ u => ∃ p' q', u = .cont (it', p', q') ∧
      p'.val = (p.val.set ((c.val + 1) * nx.val - 1) z.val.val[(c.val + 1) * wd.val - 1]!).setSlice! (c.val * nx.val)
        (kept.val.slice (c.val * hf.val) ((c.val + 1) * hf.val)) ∧
      q'.val = (q.val.set ((c.val + 1) * nx.val - 1) z1.val.val[(c.val + 1) * wd.val - 1]!).setSlice! (c.val * nx.val)
        (kept.val.slice (m.val + c.val * hf.val) (m.val + (c.val + 1) * hf.val)) ⦄ := by
  have big := @usize_big
  have n1 : (c.val + 1) * wd.val = c.val * wd.val + wd.val := by ring
  have n2 : (c.val + 1) * nx.val = c.val * nx.val + nx.val := by ring
  have n3 : (c.val + 1) * hf.val = c.val * hf.val + hf.val := by ring
  simp only [compare.Nodes.join_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, zread]
  step as ⟨i, f⟩
  have : i.val * wd.val ≤ Usize.max := by rw [f]; omega
  step as ⟨i1, f1⟩
  rw [f] at f1
  step as ⟨i2, f2⟩
  step as ⟨y3, g3⟩
  step as ⟨i4, f4⟩
  have : i4.val * wd.val ≤ Usize.max := by rw [f4]; omega
  step as ⟨i5, f5⟩
  rw [f4] at f5
  step as ⟨i6, f6⟩
  step as ⟨y7, g7⟩
  step as ⟨i8, f8⟩
  have : i8.val * nx.val ≤ Usize.max := by rw [f8]; omega
  step as ⟨i9, f9⟩
  rw [f8] at f9
  step as ⟨i10, f10⟩
  step as ⟨_, b0, _, k0⟩
  step as ⟨i11, f11⟩
  have : i11.val * nx.val ≤ Usize.max := by rw [f11]; omega
  step as ⟨i12, f12⟩
  rw [f11] at f12
  step as ⟨i13, f13⟩
  step as ⟨_, b1, _, k1⟩
  subst k0 k1
  step as ⟨i14, f14⟩
  step as ⟨i15, f15⟩
  step as ⟨i16, f16⟩
  step as ⟨t0, b2, _, l0, k2⟩
  step as ⟨i17, f17⟩
  step as ⟨i18, f18⟩
  have : i18.val * hf.val ≤ Usize.max := by rw [f18]; omega
  step as ⟨i19, f19⟩
  rw [f18] at f19
  step as ⟨t1, u1, l1⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ t0 t1 (by show Slice.length _ = Slice.length _; omega) as ⟨t2, u2⟩
  step as ⟨i20, f20⟩
  step as ⟨i21, f21⟩
  step as ⟨i22, f22⟩
  step as ⟨t3, b3, _, l3, k3⟩
  step as ⟨i23, f23⟩
  step as ⟨i24, f24⟩
  step as ⟨i25, f25⟩
  have : i25.val * hf.val ≤ Usize.max := by rw [f25]; omega
  step as ⟨i26, f26⟩
  rw [f25] at f26
  step as ⟨i27, f27⟩
  step as ⟨t4, u4, l4⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ t3 t4 (by show Slice.length _ = Slice.length _; omega) as ⟨t5, u5⟩
  refine ⟨_, _, rfl, ?_, ?_⟩
  · rw [k2, u2, u1, ← f14, ← f9, ← f10, ← f17, ← f19, ← f1, ← f2, getElem!_pos z.val.val _ (by omega), ← g3, ← alloc.vec.Vec.set_val_eq]
    simp [alloc.vec.Vec.setSlice!, alloc.vec.Vec.val]
  · rw [k3, u5, u4, ← f20, ← f12, ← f13, ← f23, ← f24, ← f26, ← f27, ← f5, ← f6, getElem!_pos z1.val.val _ (by omega), ← g7, ← alloc.vec.Vec.set_val_eq]
    simp [alloc.vec.Vec.setSlice!, alloc.vec.Vec.val]

theorem join_spec (kept : Slice U64) {y : List Fp} (h : IsNodes n x) (u : Wide x a w) (h0 : 0 < a) (ha : a ≤ 16) (h1 : 0 < w) (hw : w ≤ 64)
    (hy : HoldsP kept.val y) (hl : y.length = 2 * (couples x).length) : compare.Nodes.join n kept ⦃ r => IsNodes r (joinUp x y) ⦄ := by
  obtain ⟨s1, s2, s3, s4⟩ := h.sizes u
  obtain ⟨c1, c2⟩ := joinUp_facts y u
  have lk := hy.length
  rw [(couples_facts u).1] at hl
  have big := @usize_big
  have hb : a * ((w + 1) / 2) ≤ 512 := by have : (w + 1) / 2 ≤ 32 := by omega
                                          nlinarith
  have hb' : a * w ≤ 1024 := by nlinarith
  have lf : (joinUp x y).flatten.length = a * ((w + 1) / 2) := by rw [(flat_get c1.2).1, c1.1]
  unfold compare.Nodes.join
  simp only [zread, znew, bind_tc_ok]
  step as ⟨wd, e1⟩
  have e1 : wd.val = w := by rw [e1]; simp [s2, s1, Nat.mul_div_cancel_left _ h0]
  step as ⟨m, em⟩
  have em : m.val = y.length / 2 := by rw [em, ← lk]; simp
  step as ⟨hf, eh⟩
  step as ⟨nx, en⟩
  rw [e1] at eh
  have en : nx.val = (w + 1) / 2 := by rw [en, e1]; rfl
  have : n.count.val * nx.val ≤ 512 := by rw [s1, en]; exact hb
  step as ⟨i2, e2⟩
  refine spec_bind (zeros_spec _) fun v1 z1 => ?_
  step as ⟨i3, e3⟩
  refine spec_bind (zeros_spec _) fun v2 z2 => ?_
  rw [s1, en] at e2 e3
  refine spec_bind (Pₘ := fun r => HoldsP r.1.val ((joinUp x y).flatten.map (·.1)) ∧ HoldsP r.2.val ((joinUp x y).flatten.map (·.2))) ?_
    fun ⟨p, q⟩ hab => (spec_ok _).2 ⟨s1.trans c1.1.symm, hab⟩
  unfold compare.Nodes.join_loop
  refine index_loop _ (fun k (s : alloc.vec.Vec U64 × alloc.vec.Vec U64) =>
    s.1.val.length = a * nx.val ∧ s.2.val.length = a * nx.val ∧ ∀ i < k * nx.val,
      IsP s.1.val[i]! (joinUp x y).flatten[i]!.1 ∧ IsP s.2.val[i]! (joinUp x y).flatten[i]!.2)
    _ _ _ _ (by simp) ⟨by simp [z1, e2, en], by simp [z2, e3, en], by simp⟩ ?_ ?_
  · rintro c it it' ⟨p, q⟩ hc e ⟨I1, I2, I3⟩
    rw [s1] at hc
    have m1 : (c.val + 1) * wd.val ≤ a * w := by rw [e1]; exact Nat.mul_le_mul_right _ hc
    have m2 : (c.val + 1) * nx.val ≤ a * nx.val := Nat.mul_le_mul_right _ hc
    have m3 : (c.val + 1) * hf.val ≤ a * hf.val := Nat.mul_le_mul_right _ hc
    have n1 : (c.val + 1) * wd.val = c.val * wd.val + wd.val := by ring
    have n2 : (c.val + 1) * nx.val = c.val * nx.val + nx.val := by ring
    have n3 : (c.val + 1) * hf.val = c.val * hf.val + hf.val := by ring
    have m4 : a * hf.val ≤ a * nx.val := Nat.mul_le_mul_left _ (by omega)
    rw [← eh] at hl c2
    rw [← en] at hb c2
    dsimp only at I1 I2 I3
    refine spec_mono (join_body n.below n.equal kept wd m hf nx c p q e m1 m2 hb' (by omega) s2 s3 I1 I2 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)) ?_
    rintro _ ⟨p', q', rfl, v1, v2⟩
    obtain ⟨a1, a2, a3, a4⟩ := row_get (l := p.val) (kept := kept.val) (c := c.val) (half := hf.val) (next := nx.val) (o := c.val * hf.val)
      (p := (c.val + 1) * hf.val) (y := n.below.val.val[(c.val + 1) * wd.val - 1]!) (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨b1, b2, b3, b4⟩ := row_get (l := q.val) (kept := kept.val) (c := c.val) (half := hf.val) (next := nx.val) (o := m.val + c.val * hf.val)
      (p := m.val + (c.val + 1) * hf.val) (y := n.equal.val.val[(c.val + 1) * wd.val - 1]!) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [← v1] at a1 a2 a3 a4; rw [← v2] at b1 b2 b3 b4
    refine ⟨_, rfl, a1.trans I1, b1.trans I2, fun j hj => ?_⟩
    dsimp only
    by_cases d : j < c.val * nx.val
    · rw [a2 j d, b2 j d]; exact I3 j d
    · obtain ⟨j, rfl⟩ : ∃ k, j = c.val * nx.val + k := ⟨j - c.val * nx.val, by omega⟩
      rw [c2 _ hc j (by omega)]
      split
      · rw [a3 j ‹_›, b3 j ‹_›, em]; exact ⟨hy.get _, hy.get _⟩
      · have := s4 ((c.val + 1) * w - 1) (by rw [← e1]; omega) (by rw [← e1]; omega)
        rw [show j = nx.val - 1 by omega, a4 (by omega), b4 (by omega), e1, getElem!_pos n.below.val.val _ (by rw [← e1]; omega),
          getElem!_pos n.equal.val.val _ (by rw [← e1]; omega)]
        exact this
  · rintro it it' ⟨p, q⟩ e ⟨I1, I2, I3⟩
    simp only [compare.Nodes.join_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    rw [s1, en, ← lf] at I3
    refine ⟨_, rfl, holdsP_of (by rw [List.length_map, lf, ← en]; exact I1) fun i hi => ?_, holdsP_of (by rw [List.length_map, lf, ← en]; exact I2) fun i hi => ?_⟩ <;>
      rw [List.length_map] at hi <;> rw [map_get _ hi]
    · exact (I3 i hi).1
    · exact (I3 i hi).2

theorem step_spec (t : compare.Tree) {bits : ℕ} {z} (h : IsNodes n x) (h0 : 0 < a) (ha : a ≤ 16) (ht : t.from.val ≤ 16 ∧ 0 < t.levels.val.length ∧
    t.levels.val.length ≤ 16) (hw : ∀ i < t.levels.val.length, 0 < (widths bits)[i]! ∧ (widths bits)[i]! ≤ 64) (e : climb t a bits x r = some z) :
    compare.Nodes.step n t r ⦃ b n' r' => ∃ y o, z = (.ok (y, o), r') ∧ IsNodes n' y ∧ Moved r r' ∧
      o = if b then some (y.flatMap (·.map (·.1))) else none ⦄ := by
  have big := @usize_big
  unfold climb at e
  replace e := done_bind e
  unfold compare.Nodes.step
  simp only [run.Run.impl.done, bind_tc_ok]
  split
  · rw [if_pos (.inl (by scalar_tac))] at e
    exact (spec_ok _).2 ⟨_, _, pure_some e, h, .refl _, rfl⟩
  rename_i c1
  step as ⟨i1, f1⟩
  have f1 : i1.val = t.from.val + t.levels.val.length := by simpa using f1
  split
  · rw [if_pos (.inr (by scalar_tac))] at e
    exact (spec_ok _).2 ⟨_, _, pure_some e, h, .refl _, rfl⟩
  rename_i c2
  have c1 : t.from.val ≤ r.done.val := by scalar_tac
  have c2 : r.done.val ≤ i1.val := by scalar_tac
  rw [if_neg (by omega)] at e
  step as ⟨lv, fl⟩
  dsimp only at e
  rw [← fl] at e
  have rd : Reads (if lv.val = 0 then pure x else do
      let kept ← primes (← point t.levels.val[lv.val - 1]!.2)
      need (Wide x a (widths bits)[lv.val - 1]! ∧ kept.length = 2 * (couples x).length)
      pure (joinUp x kept) : Turn Nodes) := by
    split
    · exact reads_pure _
    · exact (reads_point _).then fun _ => (reads_primes _).then fun _ => (reads_need _).then fun _ => reads_pure _
  obtain ⟨y, e1, e⟩ := rd.bind e
  refine spec_bind (Pₘ := fun n' => IsNodes n' y) ?_ fun n' h' => ?_
  · split
    · have : lv.val ≠ 0 := by scalar_tac
      rw [if_neg this] at e1
      obtain ⟨s, k, a1, a2, -, -, e1⟩ := wide_bind e1
      obtain ⟨⟨u, hk⟩, e1⟩ := need_bind e1
      cases pure_some e1
      step as ⟨i2, f2⟩
      simp only [vec_at' t.levels i2 f2 (by omega), Std.uncurry, a1, bind_tc_ok]
      exact join_spec s h u h0 ha (hw _ (by omega)).1 (hw _ (by omega)).2 a2 hk
    · have : lv.val = 0 := by scalar_tac
      rw [if_pos this] at e1
      cases pure_some e1
      exact (spec_ok _).2 h
  split
  · rw [if_pos (by scalar_tac)] at e
    exact (spec_ok _).2 ⟨_, _, pure_some e, h', .refl _, rfl⟩
  have c3 : lv.val ≠ t.levels.val.length := by scalar_tac
  rw [if_neg c3] at e
  obtain ⟨u, e⟩ := need_bind e
  obtain ⟨r1, -, m1, g1, e⟩ := primes_bind e
  obtain ⟨r2, -, m2, g2, e⟩ := primes_bind e
  obtain ⟨r3, -, m3, g3, e⟩ := primes_bind e
  refine spec_bind (pairs_spec h' u h0 ha (hw _ (by omega)).2) fun ⟨l, rr, tt⟩ ⟨p1, p2, p3⟩ => ?_
  simp only [vec_at' t.levels lv rfl (by omega), bind_tc_ok, Std.uncurry, arr_at (n := 3#usize) _ 0#usize 0 rfl (by decide),
    arr_at (n := 3#usize) _ 1#usize 1 rfl (by decide), arr_at (n := 3#usize) _ 2#usize 2 rfl (by decide), g1 l p1, g2 rr p2, g3 tt p3]
  exact (spec_ok _).2 ⟨_, _, pure_some e, h', m1.trans (m2.trans m3), rfl⟩

end Refine.Serac.Proof.Keygen
