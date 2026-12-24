import Refine.SeedEngine.Proof.Tree.Prover
/-! # The list of a dealer -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Finset

open _root_.SeedEngine.Proof _root_.SeedEngine.Proof.TreeAt Stage Classical

instance : Inhabited link.tree.Layer := ⟨⟨alloc.vec.Vec.new _, 0#usize⟩⟩
variable {F : ℕ → K} {d n : ℕ} {g : Common.Bytes} {p : ℕ}

/-- L is layer j + 1 above the leaves. -/
def Above (F : ℕ → K) (d n j : ℕ) (L : link.tree.Layer) : Prop :=
  IsLayer L (layerOf F (j + 1)) ∧ 64 * n ≤ L.len.val * 2 ^ (j + 1) ∧ L.len.val ≤ 2 ^ (d - (j + 1))

theorem layers_spec (b : Usize) (hb : b.val = d) (hd : d ≤ 48) (h2 : 2 ≤ d) (v : alloc.vec.Vec link.tree.Layer) (hv : v.val.length = 2)
    (h : ∀ j < 2, Above F d n j v.val[j]!) : link.tree.prove_loop0 ⟨2#usize, b⟩ v ⦃ r =>
      r.val.length = d ∧ (∀ j < d, Above F d n j r.val[j]!) ∧ r.val[0]! = v.val[0]! ⦄ := by
  unfold link.tree.prove_loop0
  refine index_loop _ (fun i (x : alloc.vec.Vec link.tree.Layer) => 2 ≤ i ∧ x.val.length = i ∧ (∀ j < i, Above F d n j x.val[j]!) ∧
    x.val[0]! = v.val[0]!) _ _ b _ (by scalar_tac) ⟨le_rfl, hv, h, rfl⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h0, h1, h2, h3⟩
    have := @usize_big
    simp only [link.tree.prove_loop0.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨L, hL⟩
    obtain ⟨a1, a2, a3⟩ : Above F d n j.val L := by have := h2 j.val (by omega); rwa [getElem!_pos _ _ (by omega), ← hL] at this
    step with above_spec a1 as ⟨L', b1, b2⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, by omega, by simp [hy, h1], fun j' hj' => ?_, by rw [hy, ← h3]; simp_lists⟩
    by_cases c : j' < i.val
    · have e : y.val[j']! = x.val[j']! := by rw [hy]; simp_lists
      exact e ▸ h2 j' c
    · obtain rfl : j' = j.val + 1 := by omega
      have e : y.val[j.val + 1]! = L' := by rw [hy]; simp_lists
      rw [e]
      refine ⟨b1, ?_, ?_⟩
      · rw [pow_succ _ (j.val + 1), b2]
        refine a2.trans ?_
        rw [mul_comm _ 2, ← mul_assoc]
        exact Nat.mul_le_mul_right _ (by omega)
      · rw [show d - (j.val + 1) = d - (j.val + 1 + 1) + 1 by omega, pow_succ] at a3; omega
  · rintro it it' x e ⟨-, h⟩
    simp only [link.tree.prove_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, hb ▸ h⟩

theorem stage_start {m : List K} (k : ℕ) : (stage F d g p m (parts k)).u.length = k ∧ (stage F d g p m (parts k)).s = [] ∧
    remains F d (stage F d g p m (parts k)) = layerOf F (d - k - 1) := by
  obtain ⟨h1, h2⟩ : (stage F d g p m (parts k)).u.length = k ∧ (stage F d g p m (parts k)).s = [] := after_last _ _ _ _ k
  exact ⟨h1, h2, by rw [remains, h1, h2]; rfl⟩
theorem ready_first {S bits} {t : Stage K} {u s : List k.K} {f : ℕ → K} {A B : K} (hu : elsK u = t.u) (hs : s = u.drop 1) (e : t.s = [])
    (hf : remains F d t = f) (h : IsSums S (elsK s) bits none A B) (hA : A = extendIndex (elsK s) (squareOf f))
    (hB : B = extendIndex (elsK s) (sideOf none f)) : Ready F d S t := by
  rw [hA, hB, hs, elsK_drop, hu, ← hf] at h
  exact ⟨bits, none, by rw [e]; exact h, fun c => absurd e c⟩

theorem armed_spec (W : Words64) {m : List K} {P c} (i : Usize) (L : link.tree.Layer) (h : IsProver F d g p m P c (parts i.val))
    (hi : i.val + 2 ≤ d) (hd : d ≤ 48) (hn : 2 ^ (d - 1) < 64 * n) (hL : Above F d n (d - 2 - i.val) L) :
    (if i > 0#usize then do
      let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice k.K) P.u { start := 1#usize }
      let i2 ← core.num.Usize.trailing_zeros link.tree.RUN
      let i3 ← lift (UScalar.cast .Usize i2)
      let first ← link.tree.Sums.new s i3 none
      let first1 ← link.tree.Layer.add_to L first
      ok (P, some first1)
    else ok (P, none)) ⦃ P' sums => P' = P ∧ Armed F d (stage F d g p m (parts i.val)) i.val 0 L sums ⦄ := by
  obtain ⟨lu, ls, r⟩ := stage_start (F := F) (d := d) (g := g) (p := p) (m := m) i.val
  obtain ⟨a1, a2, a3⟩ := hL
  rw [show d - 2 - i.val + 1 = d - i.val - 1 by omega] at a1 a2 a3
  rw [show d - (d - i.val - 1) = i.val + 1 by omega] at a3
  have ul : P.u.val.length = i.val := by rw [← lu, ← h.u, elsK_length]
  split
  · step as ⟨s, hs1, hs2⟩
    step with run_zeros as ⟨z, hz⟩
    step as ⟨z', hz'⟩
    have hz' : z'.val = 6 := by rw [hz', ← hz]; scalar_tac
    step with newSums_spec W s z' none (by scalar_tac) (by omega) (.inl rfl) as ⟨S, hS⟩
    rw [hz'] at hS
    have sl : (elsK s.val).length = i.val - 1 := by rw [elsK_length, hs1, List.length_drop, ul]
    step with add_to_spec a1 hS (by
      rw [sl]; rwa [show i.val + 1 = i.val - 1 + 2 by scalar_tac, pow_add, mul_comm] at a3) as ⟨S', hS'⟩
    refine ⟨r ▸ a1, fun _ => ⟨fun c => ?_, a3, S', rfl, ready_first h.u hs1 ls r hS' (zero_add _) (zero_add _)⟩⟩
    have : 2 ^ (d - i.val - 1) ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [c] at a2; omega
  · exact ⟨rfl, r ▸ a1, fun c => absurd c (by scalar_tac)⟩

theorem upper_spec (W : Words64) {masks : Slice k.K} {P c} (depth b : Usize) (hd' : depth.val = d) (hb : b.val = d - 1) (h7 : 7 ≤ d)
    (hd : d ≤ 48) (hn : 2 ^ (d - 1) < 64 * n) (hm : d * (d + 1) ≤ masks.val.length) (v : alloc.vec.Vec link.tree.Layer)
    (hv : v.val.length = d) (ha : ∀ j < d, Above F d n j v.val[j]!) (h : IsProver F d g p (elsK masks.val) P c 0) :
    link.tree.prove_loop1 ⟨0#usize, b⟩ depth masks c v P ⦃ c' v' P' => IsProver F d g p (elsK masks.val) P' c' (parts (d - 1)) ∧
      1 ≤ v'.val.length ∧ (v'.val[0]!).v.val.length = (v.val[0]!).v.val.length ⦄ := by
  unfold link.tree.prove_loop1
  refine index_loop _ (fun i (x : link.tree.Coins × alloc.vec.Vec link.tree.Layer × link.tree.Prover) =>
    IsProver F d g p (elsK masks.val) x.2.2 x.1 (parts i) ∧ 1 ≤ x.2.1.val.length ∧ d - 1 - i ≤ x.2.1.val.length ∧
    (∀ j, j + i + 2 ≤ d → Above F d n j x.2.1.val[j]!) ∧ (x.2.1.val[0]!).v.val.length = (v.val[0]!).v.val.length)
    _ _ b _ (by scalar_tac) ⟨h, by dsimp only; omega, by dsimp only; omega, fun j hj => ha j (by omega), rfl⟩ ?_ ?_
  · rintro i it it' ⟨c, x, P⟩ hi e ⟨h0, h1, h2, h3, h4⟩
    dsimp only at h0 h1 h2 h3 h4
    simp only [link.tree.prove_loop1.body, e, bind_tc_ok]
    step as ⟨j0, hj0⟩
    step as ⟨j, hj⟩
    step as ⟨L, back, hL, hback⟩
    have hj : j.val = d - 2 - i.val := by omega
    have hL' : x.val[j.val]! = L := by rw [hL, getElem!_pos]
    have aL : Above F d n (d - 2 - i.val) L := by have := h3 j.val (by omega); rwa [hL', hj] at this
    step with armed_spec W i L h0 (by omega) hd hn aL as ⟨P1, sums, e1, hA⟩
    subst e1
    step with rest_spec W 0#usize (Nat.zero_le _) (show i.val < d by omega) hd hm h0 hA as ⟨P2, L2, c2, hP, hl⟩
    step as ⟨i2, hi2⟩
    have keep : ∀ j', j' < j.val → (back L2).val[j']! = x.val[j']! := fun j' c => by rw [hback]; simp_lists
    have len : (back L2).val.length = x.val.length := by rw [hback]; simp
    have zero : ((back L2).val[0]!).v.val.length = (v.val[0]!).v.val.length := by
      rcases Nat.eq_zero_or_pos j.val with c | c
      · have : (back L2).val[j.val]! = L2 := by rw [hback]; simp_lists
        rw [← h4, ← c, this, hL', hl]
      · rw [keep 0 c, h4]
    split
    · step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨y, hy⟩
      have hi4 : i4.val = j.val := by omega
      refine ⟨_, rfl, hP, by simp only [hy, List.length_take]; scalar_tac, by simp only [hy, List.length_take]; omega,
        fun j' hj' => ?_, ?_⟩
      · have := h3 j' (by omega)
        rw [← keep j' (by omega)] at this
        have e : y.val[j']! = (back L2).val[j']! := by rw [hy]; simp_lists
        exact e ▸ this
      · dsimp only; rw [hy, ← zero]; simp_lists
    · step as ⟨y, hy⟩
      refine ⟨_, rfl, hP, by simp only [hy, List.length_take]; scalar_tac, by simp only [hy, List.length_take]; scalar_tac,
        fun j' hj' => absurd hj' (by scalar_tac), ?_⟩
      dsimp only; rw [hy, ← zero]; simp_lists
  · rintro it it' ⟨c, x, P⟩ e ⟨h0, h1, -, -, h4⟩
    simp only [link.tree.prove_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, hb ▸ h0, h1, h4⟩

theorem remove_spec {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (h : 1 ≤ v.val.length) :
    alloc.vec.Vec.remove Global v 0#usize ⦃ x _ => x = v.val[0]! ⦄ := by
  unfold alloc.vec.Vec.remove
  have : v.val[(0#usize : Usize).val]? = some v.val[0]! := by
    rw [getElem!_pos v.val 0 (by omega)]; exact List.getElem?_eq_getElem (by simp; omega)
  rw [this]; simp

theorem start_prover {m : List K} {c} (P : link.tree.Prover) (h1 : P.out.val = []) (h2 : elK P.c = layerOf F d 0) (h3 : P.u.val = [])
    (h4 : P.s.val = [k.K.ZERO]) (hc : Chained c g p 0 0) : IsProver F d g p m P c 0 := by
  have e : stage F d g p m 0 = ⟨[], [], layerOf F d 0⟩ := by rw [stage, afterAt]
  refine ⟨by rw [h1, honestList]; rfl, by rw [e, h2], by rw [e, h3]; rfl, by rw [e, h4]; simp [elsK], fun _ c => absurd (by rw [e]) c,
    chained_congr hc fun _ c => absurd c (Nat.not_lt_zero _)⟩

theorem get_filled (l : List k.K) (x : k.K) {i m j : ℕ} (h1 : i ≤ j) (h2 : j < i + m) (h3 : j < l.length) :
    (l.setSlice! i (List.replicate m x))[j]! = x := by
  simp_lists

set_option maxHeartbeats 800000 in
theorem proves : Proves := by
  intro W L A B inst l a b n T depth masks c g p d hP h7 hd hn hn' hm hc
  have big : 2 ^ 60 ≤ Usize.max := by
    have : System.Platform.numBits = 64 := W
    simp only [Usize.max, Usize.numBits, UScalarTy.numBits, this]; omega
  have cap : 2 ^ d ≤ 2 ^ 48 := Nat.pow_le_pow_right (by omega) hd
  have e1 : 2 ^ d = 2 * 2 ^ (d - 1) := by rw [← pow_succ']; congr 1; omega
  have e2 : 2 ^ (d - 1) = 2 * 2 ^ (d - 2) := by rw [← pow_succ']; congr 1; omega
  have e3 : 2 ^ (d - 2) = 2 * 2 ^ (d - 3) := by rw [← pow_succ']; congr 1; omega
  have hdd : d * (d + 1) ≤ 48 * 49 := Nat.mul_le_mul hd (by omega)
  have hde : depth.val = d := rfl
  clear_value d
  unfold link.tree.prove
  step with hP.1 as ⟨w, hw⟩
  step as ⟨i0, hi0⟩
  step with roomLayer_spec as ⟨x, x1, x2, x3⟩
  step as ⟨i1, hi1⟩
  step with roomLayer_spec as ⟨y, y1, y2, y3⟩
  step with pour_build hP x y (by rw [x1, x2, ← hw, ← hi0]; exact ⟨rfl, rfl, x3⟩) (by rw [y1, y2, ← hw, ← hi1]; exact ⟨rfl, rfl, y3⟩)
    as ⟨xy, b1, b2, b3, b4, b5⟩
  obtain ⟨x', y'⟩ := xy
  dsimp only at b1 b2 b3 b4 b5 ⊢
  step with alloc.vec.Vec.push_spec (alloc.vec.Vec.with_capacity link.tree.Layer depth) x' (by rw [with_capacity_val, List.length_nil]; omega) as ⟨v1, hv1⟩
  step with alloc.vec.Vec.push_spec v1 y' (by rw [hv1, with_capacity_val]; simp; omega) as ⟨v2, hv2⟩
  have hv2 : v2.val = [x', y'] := by rw [hv2, hv1]; rfl
  step with layers_spec (F := fill n T) (n := n) depth hde hd (by omega) v2 (by rw [hv2]; rfl) (fun j hj => by
    rw [hv2]
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact ⟨b1, by show _ ≤ x'.len.val * 2; omega, by show x'.len.val ≤ 2 ^ (d - 1); omega⟩
    · exact ⟨b4, by show _ ≤ y'.len.val * 4; omega, by show y'.len.val ≤ 2 ^ (d - 2); omega⟩) as ⟨v3, c1, c2, c3⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨top, htop⟩
  have at0 : IsLayer top (layerOf (fill n T) d) := by
    have := (c2 i4.val (by omega)).1
    rwa [getElem!_pos v3.val _ (by omega), ← htop, show i4.val + 1 = d by omega] at this
  have := at0.room
  step as ⟨root, hroot⟩
  have hroot : elK root = layerOf (fill n T) d 0 := by
    rw [← at0.holds 0 (by omega), hroot, getElem!_pos top.v.val 0 (by omega)]
  step with alloc.vec.Vec.push_spec (alloc.vec.Vec.with_capacity k.K depth) k.K.ZERO (by rw [with_capacity_val, List.length_nil]; omega) as ⟨zs, hzs⟩
  step as ⟨i5, hi5⟩
  step with upper_spec (F := fill n T) (g := g) (p := p) W depth i5 hde (by omega) h7 hd hn hm v3 c1 c2
    (start_prover ⟨alloc.vec.Vec.with_capacity k.K i3, root, k.K.ZERO, alloc.vec.Vec.with_capacity k.K depth, zs⟩ rfl
      hroot rfl (by rw [hzs]; rfl) hc) as ⟨c1, v4, P1, hP1, l4, r4⟩
  obtain ⟨lu, ls, r⟩ := stage_start (F := fill n T) (d := d) (g := g) (p := p) (m := elsK masks.val) (d - 1)
  rw [show d - (d - 1) - 1 = 0 by omega] at r
  have ul : P1.u.val.length = d - 1 := by rw [← lu, ← hP1.u, elsK_length]
  have ne : ¬ (stage (fill n T) d g p (elsK masks.val) (parts (d - 1))).Ends := by unfold Ends; rw [lu, ls]; simp; omega
  have pd : SeedEngine.parts d = SeedEngine.parts (d - 1) + (d - 1) + 1 := by rw [← LinkTree.parts_succ]; congr 1; omega
  step as ⟨s, hs1, hs2⟩
  step with newSums_spec W s 4#usize none (by scalar_tac) (by simp) (.inl rfl) as ⟨S, hS⟩
  have sl : (elsK s.val).length = d - 2 := by rw [elsK_length, hs1, List.length_drop, ul]; omega
  step with pour_sums hP hS (by rw [sl]; omega) as ⟨S1, hS1⟩
  step with remove_spec v4 l4 as ⟨L0, v5, hL0⟩
  step with round_spec hP1 (by omega) hd hm ne 0#usize (by rw [ls]; rfl)
    (ready_first hP1.u hs1 ls r hS1 rfl (by simp [extendIndex, sideOf])) as ⟨z, P2, c2, hz, hP2⟩
  have l0 : L0.v.val.length = 32 * n + 4 := by rw [hL0, r4, c3, hv2]; exact b3
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  step as ⟨s1, back, hs11, hs12, hback⟩
  step with core.slice.Slice.fill.spec k.K.Insts.CoreCloneClone s1 k.K.ONE ((WP.spec_ok _).2 rfl) as ⟨s2, hs21, hs22⟩
  have l1 : s1.val.length = 4 := by rw [hs11, List.length_drop]; omega
  step with pour_bound hP ⟨back s2, i6⟩ z (by show i6.val = _; omega) (by show (back s2).val.length = _; rw [hback]; simpa using l0)
    (fun j j1 j2 => by
      have : (back s2).val[j]! = k.K.ONE := by
        rw [hback, hs22]; exact get_filled _ _ (by omega) (by show _ < _ + s1.val.length; omega) (by omega)
      show elK (back s2).val[j]! = 1
      rw [this, elK_one]) as ⟨bound, f1, f2⟩
  obtain ⟨L6, z'⟩ := bound
  dsimp only at f1 f2
  obtain ⟨lu', ls'⟩ := stage_lengths (fill n T) d g p (elsK masks.val) (show 1 ≤ d - 1 by omega)
  have ul' : P2.u.val.length = d - 1 := by rw [← lu', ← hP2.u, elsK_length]
  have r' : remains (fill n T) d (stage (fill n T) d g p (elsK masks.val) (SeedEngine.parts (d - 1) + 1)) =
      bindAt (elK z) (fill n T) := by
    rw [remains_inside ne, r, hz]; rfl
  step as ⟨s3, hs31, hs32⟩
  step with later_spec W s3 (by scalar_tac) (by scalar_tac) as ⟨S2, hS2⟩
  step with add_to_spec f1 hS2 (by
    rw [List.length_tail, elsK_length, hs31, List.length_drop, ul', show d - 1 - 1 - 1 = d - 3 by omega]; omega) as ⟨S3, hS3⟩
  step with rest_spec W 1#usize (show 1 ≤ d - 1 by omega) (by omega) hd hm hP2
    ⟨r' ▸ f1, fun _ => ⟨by omega, by rw [show d - 1 + 1 - (1#usize : Usize).val = d - 1 by simp]; omega, S3, rfl,
      ready_later hP2.u (by rw [hs31]; exact congrArg (List.drop · _) ls'.symm) (ls'.trans_lt ((show 1 < d - 1 by omega).trans_eq lu'.symm)) r' hS3⟩⟩
    as ⟨P3, L7, c3, hP3, _⟩
  rw [show d - 1 + 1 = d by omega] at hP3
  simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok, spec_ok]
  have e : elsK P3.out.val = honestList g p (filled n T) d (elsK masks.val) (parts d) := hP3.out
  refine ⟨e, chained_congr hP3.coins fun j hj => ?_⟩
  rw [Pi.add_apply, Pi.add_apply, hP3.out, pair_honest _ _ _ _ _ hj]

end Refine.SeedEngine.Proof
