import Refine.FrazilRobust.Proof.Story.Takes
/-! The reader of a case. -/
namespace Refine.FrazilRobust.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil_robust.story (Story)
open frazil.key (Group)
open seed_engine (Abort)
open Common (Bytes)

theorem part_take (b : Bytes) (a n m : ℕ) (h : a + n ≤ m) : ((b.take m).drop a).take n = (b.drop a).take n := by
  rw [List.drop_take, List.take_take, min_eq_left (by omega)]
theorem byte_take (b : Bytes) (i m : ℕ) (h : i < m) : (b.take m).getD i 0 = b.getD i 0 := by simp [List.getD_eq_getElem?_getD, h]

set_option maxHeartbeats 800000 in
theorem story_decode (W : Words64) (g : Group) (hp : Robust g.profile) (b : Slice U8) :
    Story.decode g b ⦃ r => Matches (fun a y => (tale a.1, feud a.2) = y) r (taleIn g (bytes b.val)) ⦄ := by
  have := size_max W
  have bad : b.val.length < 137 → Matches (α := Story × story.Quarrel) (fun a y => (tale a.1, feud a.2) = y) (.Err .Malformed) (taleIn g (bytes b.val)) :=
    fun h => by rw [taleIn_eq, cutOff, if_neg (by simpa using h)]; rfl
  unfold Story.decode
  by_cases c : 0 + 4 ≤ b.val.length
  swap; · simp only [number_err 0#usize b 4#usize (not_le.1 c), bind_tc_ok, uncurry_apply_pair, branch_err, residual_err, spec_ok]; exact bad (by omega)
  obtain ⟨x1, r1, e1, h1, k1⟩ := number_ok W 0#usize b 4#usize c (by simp)
  simp only [e1, bind_tc_ok, uncurry_apply_pair, branch_ok, lift]
  replace k1 : r1.val = 4 := k1
  by_cases c : r1.val + 64 ≤ b.val.length
  swap; · simp only [digest_err r1 b (not_le.1 c), bind_tc_ok, uncurry_apply_pair, branch_err, residual_err, spec_ok]; exact bad (by omega)
  obtain ⟨x2, r2, e2, h2, k2⟩ := digest_ok r1 b c
  simp only [e2, bind_tc_ok, uncurry_apply_pair, branch_ok]
  by_cases c : r2.val + 64 ≤ b.val.length
  swap; · simp only [digest_err r2 b (not_le.1 c), bind_tc_ok, uncurry_apply_pair, branch_err, residual_err, spec_ok]; exact bad (by omega)
  obtain ⟨x3, r3, e3, h3, k3⟩ := digest_ok r2 b c
  simp only [e3, bind_tc_ok, uncurry_apply_pair, branch_ok]
  by_cases c : r3.val + 1 ≤ b.val.length
  swap; · simp only [number_err r3 b 1#usize (not_le.1 c), bind_tc_ok, uncurry_apply_pair, branch_err, residual_err, spec_ok]; exact bad (by omega)
  obtain ⟨x4, r4, e4, h4, k4⟩ := number_ok W r3 b 1#usize c (by simp)
  simp only [e4, bind_tc_ok, uncurry_apply_pair, branch_ok]
  replace k4 : r4.val = 133 := by simp at k4; omega
  by_cases c : r4.val + 1 ≤ b.val.length
  swap; · simp only [number_err r4 b 1#usize (not_le.1 c), bind_tc_ok, uncurry_apply_pair, branch_err, residual_err, spec_ok]; exact bad (by omega)
  obtain ⟨x5, r5, e5, h5, k5⟩ := number_ok W r4 b 1#usize c (by simp)
  simp only [e5, bind_tc_ok, uncurry_apply_pair, branch_ok]
  replace k5 : r5.val = 134 := by simp at k5; omega
  by_cases c : r5.val + 1 ≤ b.val.length
  swap; · simp only [number_err r5 b 1#usize (not_le.1 c), bind_tc_ok, uncurry_apply_pair, branch_err, residual_err, spec_ok]; exact bad (by omega)
  obtain ⟨x6, r6, e6, h6, k6⟩ := number_ok W r5 b 1#usize c (by simp)
  simp only [e6, bind_tc_ok, uncurry_apply_pair, branch_ok]
  replace k6 : r6.val = 135 := by simp at k6; omega
  by_cases c : r6.val + 1 ≤ b.val.length
  swap; · simp only [number_err r6 b 1#usize (not_le.1 c), bind_tc_ok, uncurry_apply_pair, branch_err, residual_err, spec_ok]; exact bad (by omega)
  obtain ⟨x7, r7, e7, h7, k7⟩ := number_ok W r6 b 1#usize c (by simp)
  simp only [e7, bind_tc_ok, uncurry_apply_pair, branch_ok]
  replace k7 : r7.val = 136 := by simp at k7; omega
  by_cases c : r7.val + 1 ≤ b.val.length
  swap; · simp only [number_err r7 b 1#usize (not_le.1 c), bind_tc_ok, uncurry_apply_pair, branch_err, residual_err, spec_ok]; exact bad (by omega)
  obtain ⟨x8, r8, e8, h8, k8⟩ := number_ok W r7 b 1#usize c (by simp)
  simp only [e8, bind_tc_ok, uncurry_apply_pair, branch_ok, Story.new]
  replace k8 : r8.val = 137 := by simp at k8; omega
  simp only [UScalar.ofNatCore_val_eq, number_byte, k1, k2, k3, k4, k5, k6, k7, List.drop_zero] at h1 h2 h3 h4 h5 h6 h7 h8
  have hS : (UScalar.cast .U32 x1).val = x1.val := by rw [UScalar.cast_val_eq, h1]; exact Nat.mod_eq_of_lt (number_part 4 _)
  generalize UScalar.cast .U32 x1 = S at *
  rw [taleIn_eq, cutOff, if_pos (by simp; omega), ok_bind]
  simp only [byte_take _ _ 137 (by omega : 132 < _), byte_take _ _ 137 (by omega : 133 < _), byte_take _ _ 137 (by omega : 134 < _),
    byte_take _ _ 137 (by omega : 135 < _), byte_take _ _ 137 (by omega : 136 < _), part_take _ 4 64 137 (by omega), part_take _ 68 64 137 (by omega),
    List.take_take, show min 4 137 = 4 from rfl, ← h1, ← h4, ← h5, ← h6, ← h7, ← h8, ← hS]
  rw [← k8]
  have l5 : x5.val < 256 := h5 ▸ Fin.isLt _
  have l6 : x6.val < 256 := h6 ▸ Fin.isLt _
  have := Proof.MOST_POSITIONS_val
  have ep : story.POSITION.val = 53 := by simp [story.POSITION]
  step with count_spec as ⟨i, hi⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  refine spec_bind (take_sources W g hp _ b r8 x5 (by omega) rfl l5) ?_
  rintro ⟨x, s1, r9⟩ hx
  simp only [uncurry'_pair] at hx
  split at hx <;> rename_i y ey <;> rw [ey]
  swap; · subst hx; simp [error_bind, Matches]
  obtain ⟨among, src, rfl, ha, rfl, hsrc, k9, d9⟩ := hx
  obtain ⟨ly, sy, -⟩ := sourcesIn_ok ey
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, ok_bind]
  step as ⟨i4, hi4⟩
  obtain ⟨x, r10, e10, hx⟩ := take_cut r9 b i4 k9
  rw [d9, hi4] at hx
  simp only [e10, bind_tc_ok, uncurry_apply_pair]
  split at hx <;> rename_i t et <;> rw [et]
  swap; · subst hx; simp [error_bind, Matches]
  obtain ⟨v, rfl, hv, lv, k10, d10⟩ := hx
  simp only [branch_ok, bind_tc_ok, ok_bind]
  generalize hz : Tale.mk S.val y.1 (x7.val, x8.val) [] (zeros 64) [] ((chunks 2 x6.val t.1).map strideIn) [] [] = z
  have zs : z.sources = src.val := by rw [← hz, hsrc]
  refine spec_bind (take_steps W _ v x6.val lv l6 rfl z (by rw [← hz, hv])) ?_
  rintro ⟨⟨m, rel, cnt⟩, _⟩ ⟨st, rfl, s1, s2, s3, s4, s5, s6⟩
  dsimp only at s2 s3 s4 s5 s6
  simp only [uncurry_apply_pair]
  refine spec_bind (has_coin (g := g) z _ zs (by rw [← hz]; exact sy)) fun co hco => ?_
  step as ⟨i5, hi5⟩
  generalize hg : (((((decide (UScalar.cast .Usize i = g.profile.t) && decide (x5 ≤ i3)) && among) && cnt) &&
    (decide (m ≤ frazil.profile.MOST_POSITIONS) && decide (x4 ≤ rel))) && co) = good
  have gz : good = true ↔ z.Sized g x4.val := by
    have z1 : z.signers = S.val := by rw [← hz]
    have z2 : z.sources = y.1 := by rw [← hz]
    have z3 : z.coin = pairIn (x7, x8) := by rw [← hz]; rfl
    simp only [← hg, Bool.and_eq_true, decide_eq_true_eq, ha, s5, hco, UScalar.eq_equiv, UScalar.le_equiv, hi]
    refine ⟨fun ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e, f⟩, h⟩ => ⟨⟨z1 ▸ a, z1 ▸ S.hBounds, fun s hs => ⟨sy s (z2 ▸ hs), z1 ▸ c s (z2 ▸ hs)⟩⟩,
      by rw [z2]; omega, d, by omega, s6 d ▸ f, z3 ▸ h⟩, fun ⟨⟨a, _, c⟩, b, d, e, f, h⟩ => ⟨⟨⟨⟨⟨z1 ▸ a, by rw [z2] at b; omega⟩,
        fun s hs => z1 ▸ (c s (z2 ▸ hs)).2⟩, d⟩, by omega, s6 d ▸ f⟩, z3 ▸ h⟩⟩
  cases good
  · rw [need_neg _ (by simpa using gz)]
    refine spec_bind (Usize.mul_spec (by simp)) fun i7 hi7 => ?_
    obtain ⟨u, r11, e11, hu, -⟩ := take_ok r10 b i7 (by simp at hi7; omega)
    simp only [e11, bind_tc_ok, uncurry_apply_pair, branch_ok]
    refine spec_bind (take_positions W z _ zs u 0 (by simp at hi7; simp [hu, hi7]) (by omega) rfl rfl) ?_
    rintro ⟨_, _⟩ -
    exact (spec_ok _).2 rfl
  have zz := gz.1 rfl
  rw [need_pos _ zz, ok_bind]
  refine spec_bind (Usize.mul_spec (by simp; scalar_tac)) fun i7 hi7 => ?_
  obtain ⟨x, r11, e11, hx⟩ := take_cut r10 b i7 k10
  rw [d10, show i7.val = 53 * z.masked by simp at hi7; rw [hi7, hi5, ep, s2]] at hx
  simp only [e11, bind_tc_ok, uncurry_apply_pair]
  split at hx <;> rename_i u eu <;> rw [eu]
  swap; · subst hx; simp [error_bind, Matches]
  obtain ⟨w, rfl, hw, lw, k11, d11⟩ := hx
  simp only [branch_ok, bind_tc_ok, ok_bind]
  refine spec_bind (take_positions W z _ zs w z.masked lw (by omega) rfl rfl) ?_
  rintro ⟨items, _⟩ ⟨ps, hs, rfl, p1, p2, p3⟩
  rw [hw] at p1 p2 p3
  simp only [uncurry_apply_pair, if_true]
  cases items
  · rw [need_neg _ (by simpa using p3)]
    exact (spec_ok _).2 rfl
  rw [need_pos _ (p3.1 rfl), ok_bind, if_pos rfl]
  refine spec_bind (rest_spec r11 b k11) fun q hq => spec_bind (Large.takeP_spec W q rel (by omega)) fun x hx => ?_
  rw [hq, bytes_drop, d11, s6 zz.counts.2.1] at hx
  rcases en : unpackP z.released u.2 with _ | nums <;> rw [en] at hx <;> rcases x with x | x <;> try exact hx.elim
  · simpa [orElse, error_bind, Matches] using hx
  simp only [branch_ok, bind_tc_ok, spec_ok, orElse, ok_bind]
  refine Prod.ext ?_ ?_
  · rw [tale_eq, ← hz]
    simp only [p1, p2, s1, hsrc, zeros64, pairIn, ← hz]
    exact hx ▸ rfl
  · simp only [feud, h2, h3, bytes_take, bytes_drop]

theorem cases : Cases := fun W g hp => ⟨story_decode W g hp, fun _ _ _ => told_of_read, read_of_told⟩

end Refine.FrazilRobust.Proof
