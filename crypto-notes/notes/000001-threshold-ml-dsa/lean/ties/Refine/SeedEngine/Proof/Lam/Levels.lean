import Refine.SeedEngine.Proof.Lam.Lanes
/-! # The five levels of Karatsuba's rule on entries of eight lanes -/
noncomputable section
namespace Refine.SeedEngine.Polys
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Refine.SeedEngine.Proof
variable {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}

variable {ψ : lam.eight.Lanes W → R}

/-- Coefficient j of the product of two polynomials with eight coefficients. -/
def coeff16 (A B : ℕ → R) (j : ℕ) : R :=
  if j < 8 then ∑ i ∈ range (j + 1), A i * B (j - i) else ∑ i ∈ range 8, if j - 8 < i then A i * B (j - i) else 0
theorem coeff16_sm (A B : ℕ → R) : sm x 16 (coeff16 A B) = sm x 8 A * sm x 8 B := by
  simp [sm, coeff16, sum_range_succ]; ring
/-- f writes the product of two polynomials with h coefficients, with scratch memory of 4 h entries or more. -/
def Muls (ψ : lam.eight.Lanes W → R) (x : R) (h : ℕ) (f : Slice (lam.eight.Lanes W) → Slice (lam.eight.Lanes W) →
    Slice (lam.eight.Lanes W) → Slice (lam.eight.Lanes W) → Result (Slice (lam.eight.Lanes W) × Slice (lam.eight.Lanes W))) : Prop :=
  ∀ a b out room, a.val.length = h → b.val.length = h → out.val.length = 2 * h → 4 * h ≤ room.val.length →
    f a b out room ⦃ o r => o.val.length = 2 * h ∧ r.val.length = room.val.length ∧
      sm x (2 * h) (rd ψ o.val) = sm x h (rd ψ a.val) * sm x h (rd ψ b.val) ⦄
/-- One level of the rule, over the product below. -/
def level (I : lam.Word W) (H H' : Usize) (below : Slice (lam.eight.Lanes W) → Slice (lam.eight.Lanes W) →
    Slice (lam.eight.Lanes W) → Slice (lam.eight.Lanes W) → Result (Slice (lam.eight.Lanes W) × Slice (lam.eight.Lanes W)))
    (a b out room : Slice (lam.eight.Lanes W)) : Result (Slice (lam.eight.Lanes W) × Slice (lam.eight.Lanes W)) := do
  let i ← 2#usize * H
  let a1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice (lam.eight.Lanes W)) a { «end» := i }
  let i1 ← 2#usize * H
  let b1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice (lam.eight.Lanes W)) b { «end» := i1 }
  let i2 ← 4#usize * H
  let (out1, back) ←
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice (lam.eight.Lanes W)) out { «end» := i2 }
  let i3 ← 2#usize * H
  let ((sums, room1), split) ← core.slice.Slice.split_at_mut room i3
  let i4 ← 2#usize * H
  let ((middle, room2), split1) ← core.slice.Slice.split_at_mut room1 i4
  let sums1 ← lam.eight.halves H' I a1 b1 sums
  let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice (lam.eight.Lanes W)) sums1 { «end» := H }
  let s1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice (lam.eight.Lanes W)) sums1 { start := H }
  let (middle1, room3) ← below s s1 middle room2
  let s2 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice (lam.eight.Lanes W)) a1 { «end» := H }
  let s3 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice (lam.eight.Lanes W)) b1 { «end» := H }
  let i5 ← 2#usize * H
  let (s4, back1) ←
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice (lam.eight.Lanes W)) out1 { «end» := i5 }
  let (s5, room4) ← below s2 s3 s4 room3
  let s6 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice (lam.eight.Lanes W)) a1 { start := H }
  let s7 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice (lam.eight.Lanes W)) b1 { start := H }
  let out2 := back1 s5
  let i6 ← 2#usize * H
  let (s8, back2) ←
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice (lam.eight.Lanes W)) out2 { start := i6 }
  let (s9, room5) ← below s6 s7 s8 room4
  let out3 := back2 s9
  let out4 ← lam.eight.merge H' I out3 middle1
  let out5 := back out4
  let room6 := split1 (middle1, room5)
  let room7 := split (sums1, room6)
  ok (out5, room7)
theorem sixteen_eq : lam.eight.sixteen I = level I lam.eight.sixteen.H 8#usize (lam.eight.base I) := rfl
theorem thirty_two_eq : lam.eight.thirty_two I = level I lam.eight.thirty_two.H 16#usize (lam.eight.sixteen I) := rfl
theorem sixty_four_eq : lam.eight.sixty_four I = level I lam.eight.sixty_four.H 32#usize (lam.eight.thirty_two I) := rfl
theorem half_eq : lam.eight.half I = level I lam.eight.half.H 64#usize (lam.eight.sixty_four I) := rfl
theorem whole_eq : lam.eight.whole I = level I lam.eight.whole.H 128#usize (lam.eight.half I) := rfl

theorem merge_math (h : ℕ) (o m r : ℕ → R) (e : ∀ j, r j = if h ≤ j ∧ j < h + h then o j - o (h + j) + m (j - h) - o (j - h)
    else if 2 * h ≤ j ∧ j < 2 * h + h then m (j - h) - (o (j - h) - o j) - o (h + j) else o j) :
    sm x (2 * (2 * h)) r = sm x (2 * h) o + x ^ (2 * h) * sm x (2 * h) (fun i => o (2 * h + i)) +
      x ^ h * (sm x (2 * h) m - sm x (2 * h) o - sm x (2 * h) fun i => o (2 * h + i)) := by
  have r0 : sm x h r = sm x h o := sm_congr fun i hi => by rw [e, if_neg (by omega), if_neg (by omega)]
  have r1 : sm x h (fun i => r (h + i)) = sm x h (fun i => o (h + i)) - sm x h (fun i => o (2 * h + i)) + sm x h m - sm x h o := by
    rw [← sm_sub, ← sm_add, ← sm_sub]
    exact sm_congr fun i hi => by rw [e, if_pos (by omega), Nat.add_sub_cancel_left, ← Nat.add_assoc, ← two_mul]
  have r2 : sm x h (fun i => r (2 * h + i)) = sm x h (fun i => m (h + i)) - (sm x h (fun i => o (h + i)) - sm x h (fun i => o (2 * h + i))) -
      sm x h (fun i => o (2 * h + (h + i))) := by
    rw [← sm_sub, ← sm_sub, ← sm_sub]
    exact sm_congr fun i hi => by
      rw [e, if_neg (by omega), if_pos (by omega), show 2 * h + i - h = h + i by omega, show h + (2 * h + i) = 2 * h + (h + i) by omega]
  have r3 : sm x h (fun i => r (2 * h + (h + i))) = sm x h (fun i => o (2 * h + (h + i))) :=
    sm_congr fun i hi => by rw [e, if_neg (by omega), if_neg (by omega)]
  have two (f : ℕ → R) : sm x (2 * h) f = sm x h f + x ^ h * sm x h fun i => f (h + i) := by rw [two_mul, sm_split]
  rw [two_mul (2 * h), sm_split, two r, two o, two m, two fun i => r (2 * h + i), two fun i => o (2 * h + i), r0, r1, r2, r3, two_mul h, pow_add]
  ring

section
variable (M : Laws (LanesI I) ψ)
include M
theorem ladd (a b) : lam.eight.Lanes.Insts.Seed_engineLamWord.add I a b ⦃ r => ψ r = ψ a + ψ b ⦄ := M.add a b
theorem lsub (a b) : lam.eight.Lanes.Insts.Seed_engineLamWord.sub I a b ⦃ r => ψ r = ψ a - ψ b ⦄ := M.sub a b
theorem lmul (a b) : lam.eight.Lanes.Insts.Seed_engineLamWord.mul I a b ⦃ r => ψ r = ψ a * ψ b ⦄ := M.mul a b
theorem lzero : lam.eight.Lanes.Insts.CoreDefaultDefault.default I.coredefaultDefaultInst ⦃ r => ψ r = 0 ⦄ := M.zero

theorem pair_spec (K : Usize) (hK : K.val < 8) (a : Array (lam.eight.Lanes W) 8#usize) (b out : Slice (lam.eight.Lanes W))
    (lb : b.val.length = 8) (lo : out.val.length = 16) (h : ∀ j < 16, j % 8 < K.val → rd ψ out.val j = coeff16 (rd ψ a.val) (rd ψ b.val) j) :
    lam.eight.pair K I a b out ⦃ r => r.val.length = 16 ∧
      ∀ j < 16, j % 8 < K.val + 1 → rd ψ r.val j = coeff16 (rd ψ a.val) (rd ψ b.val) j ⦄ := by
  unfold lam.eight.pair lam.eight.pair_loop0 lam.eight.pair_loop1
  step with get_array ψ as ⟨u, hu⟩
  step with get_slice ψ as ⟨v, hv⟩
  step with lmul M as ⟨low, hl⟩
  step with lzero M as ⟨high, hh⟩
  step as ⟨i, hi⟩
  refine spec_bind (index_loop _ (fun k t => ψ t = ∑ i ∈ range k, rd ψ a.val i * rd ψ b.val (K.val - i))
    (fun t => ψ t = ∑ i ∈ range (K.val + 1), rd ψ a.val i * rd ψ b.val (K.val - i)) _ _ _ (by scalar_tac)
    (by rw [hl, hu, hv]; simp) ?_ ?_) fun low1 h1 => ?_
  · intro j it it' t hj e ht
    simp only [lam.eight.pair_loop0.body, e, bind_tc_ok]
    step with get_array ψ as ⟨p, hp⟩
    step as ⟨k, hk⟩
    step with get_slice ψ as ⟨q, hq⟩
    step with lmul M as ⟨w, hw⟩
    step with ladd M as ⟨y, hy⟩
    exact ⟨_, rfl, by rw [sum_range_succ, hy, hw, hp, hq, ht, hk]⟩
  · intro it it' t e ht
    simp only [lam.eight.pair_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hi ▸ ht⟩
  step as ⟨i1, hi1⟩
  refine spec_bind (index_loop _ (fun k t => K.val < k ∧ ψ t = ∑ i ∈ range k, if K.val < i then rd ψ a.val i * rd ψ b.val (8 + K.val - i) else 0)
    (fun t => ψ t = ∑ i ∈ range 8, if K.val < i then rd ψ a.val i * rd ψ b.val (8 + K.val - i) else 0) _ _ _ (by scalar_tac)
    ⟨by omega, by rw [hh]; exact (sum_eq_zero fun j hj => if_neg (by have := mem_range.1 hj; omega)).symm⟩ ?_ ?_) fun high1 h2 => ?_
  · rintro j it it' t hj e ⟨hK', ht⟩
    simp only [lam.eight.pair_loop1.body, e, bind_tc_ok]
    step with get_array ψ as ⟨p, hp⟩
    step as ⟨k0, hk0⟩
    step as ⟨k, hk⟩
    step with get_slice ψ as ⟨q, hq⟩
    step with lmul M as ⟨w, hw⟩
    step with ladd M as ⟨y, hy⟩
    exact ⟨_, rfl, by omega, by rw [sum_range_succ, hy, hw, hp, hq, ht, hk, hk0, if_pos hK']⟩
  · rintro it it' t e ⟨-, ht⟩
    simp only [lam.eight.pair_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ht⟩
  step as ⟨o1, e1⟩
  step as ⟨i2, hi2⟩
  step as ⟨o2, e2⟩
  refine ⟨by simp [e2, e1, lo], fun j hj hj' => ?_⟩
  rw [e2, e1, Slice.set_val_eq, Slice.set_val_eq, rd_set, rd_set, List.length_set, lo, hi2]
  split
  · rw [h2, coeff16, if_neg (by omega), show j - 8 = K.val by omega, show j = 8 + K.val by omega]
  · split
    · rw [h1, coeff16, if_pos (by omega), show j = K.val by omega]
    · exact h j hj (by omega)
theorem short_spec (x : R) (a b out : Slice (lam.eight.Lanes W)) (la : a.val.length = 8) (lb : b.val.length = 8) (lo : out.val.length = 16) :
    lam.eight.short I a b out ⦃ r => r.val.length = 16 ∧ sm x 16 (rd ψ r.val) = sm x 8 (rd ψ a.val) * sm x 8 (rd ψ b.val) ⦄ := by
  unfold lam.eight.short
  step as ⟨l0, e0⟩
  step as ⟨l1, e1⟩
  step as ⟨l2, e2⟩
  step as ⟨l3, e3⟩
  step as ⟨l4, e4⟩
  step as ⟨l5, e5⟩
  step as ⟨l6, e6⟩
  step as ⟨l7, e7⟩
  step as ⟨b1, eb, lb1⟩
  step as ⟨o, back, eo, lo1, hb⟩
  have ea : (Array.make 8#usize [l0, l1, l2, l3, l4, l5, l6, l7]).val = a.val := by
    refine List.ext_getElem (by simp [la]) fun i h1 h2 => ?_
    rw [la] at h2
    subst e0 e1 e2 e3 e4 e5 e6 e7
    interval_cases i <;> rfl
  have eb' : b1.val = b.val := by rw [eb, List.slice]; simp [lb]
  generalize Array.make 8#usize [l0, l1, l2, l3, l4, l5, l6, l7] = c at ea ⊢
  have lb2 : b1.val.length = 8 := lb1
  refine spec_bind (pair_spec M _ (by simp) c b1 o lb2 lo1 fun j _ h => by simp at h) fun _ h => ?_
  iterate 6 refine spec_bind (pair_spec M _ (by simp) c b1 _ lb2 h.1 h.2) fun _ h => ?_
  refine spec_bind (pair_spec M _ (by simp) c b1 _ lb2 h.1 h.2) fun r h => (spec_ok _).2 ⟨by simp [hb, lo], ?_⟩
  rw [← ea, ← eb', ← coeff16_sm]
  refine sm_congr fun j hj => ?_
  rw [hb, rd_setSlice _ _ _ _ (by omega), if_pos (by omega)]
  exact h.2 j hj (Nat.mod_lt _ (by norm_num))
theorem base_spec (x : R) : Muls ψ x 8 (lam.eight.base I) := fun a b out _ la lb lo _ =>
  spec_bind (short_spec M x a b out la lb lo) fun _ h => (spec_ok _).2 ⟨h.1, rfl, h.2⟩

theorem halves_spec (H : Usize) (hH : H.val ≤ 128) (a b sums : Slice (lam.eight.Lanes W)) (la : a.val.length = 2 * H.val)
    (lb : b.val.length = 2 * H.val) (ls : sums.val.length = 2 * H.val) :
    lam.eight.halves H I a b sums ⦃ r => r.val.length = 2 * H.val ∧ ∀ i < H.val, rd ψ r.val i = rd ψ a.val i + rd ψ a.val (H.val + i) ∧
      rd ψ r.val (H.val + i) = rd ψ b.val i + rd ψ b.val (H.val + i) ⦄ := by
  unfold lam.eight.halves lam.eight.halves_loop
  refine index_loop _ (fun k (r : Slice (lam.eight.Lanes W)) => r.val.length = 2 * H.val ∧ ∀ i < k,
    rd ψ r.val i = rd ψ a.val i + rd ψ a.val (H.val + i) ∧ rd ψ r.val (H.val + i) = rd ψ b.val i + rd ψ b.val (H.val + i)) _ _ _ _ (by simp)
    ⟨ls, fun i hi => by simp at hi⟩ ?_ ?_
  · rintro i it it' t hi e ⟨lt, ht⟩
    simp only [lam.eight.halves_loop.body, e, bind_tc_ok]
    step with get_slice ψ as ⟨p0, f0⟩
    step as ⟨i1, e1⟩
    step with get_slice ψ as ⟨p1, f1⟩
    step with ladd M as ⟨p2, f2⟩
    step as ⟨t1, g1⟩
    step with get_slice ψ as ⟨p3, f3⟩
    step as ⟨i2, e2⟩
    step with get_slice ψ as ⟨p4, f4⟩
    step with ladd M as ⟨p5, f5⟩
    step as ⟨i3, e3⟩
    step as ⟨t2, g2⟩
    refine ⟨_, rfl, by simp [g2, g1, lt], fun j hj => ?_⟩
    simp only [g2, g1, Slice.set_val_eq, rd_set, List.length_set, lt, e3, f5, f4, f3, f2, f1, f0, e1, e2]
    by_cases c : j = i.val
    · subst c
      rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]; exact ⟨rfl, rfl⟩
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact ht j (by omega)
  · rintro it it' t e ht
    simp only [lam.eight.halves_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ht⟩
theorem merge_spec (H : Usize) (hH : H.val ≤ 128) (out middle : Slice (lam.eight.Lanes W)) (lo : out.val.length = 4 * H.val)
    (lm : middle.val.length = 2 * H.val) :
    lam.eight.merge H I out middle ⦃ r => r.val.length = 4 * H.val ∧ ∀ j, rd ψ r.val j =
      if H.val ≤ j ∧ j < H.val + H.val then rd ψ out.val j - rd ψ out.val (H.val + j) + rd ψ middle.val (j - H.val) - rd ψ out.val (j - H.val)
      else if 2 * H.val ≤ j ∧ j < 2 * H.val + H.val then
        rd ψ middle.val (j - H.val) - (rd ψ out.val (j - H.val) - rd ψ out.val j) - rd ψ out.val (H.val + j) else rd ψ out.val j ⦄ := by
  unfold lam.eight.merge lam.eight.merge_loop
  refine index_loop _ (fun k (r : Slice (lam.eight.Lanes W)) => r.val.length = 4 * H.val ∧ ∀ j, rd ψ r.val j =
      if H.val ≤ j ∧ j < H.val + k then rd ψ out.val j - rd ψ out.val (H.val + j) + rd ψ middle.val (j - H.val) - rd ψ out.val (j - H.val)
      else if 2 * H.val ≤ j ∧ j < 2 * H.val + k then
        rd ψ middle.val (j - H.val) - (rd ψ out.val (j - H.val) - rd ψ out.val j) - rd ψ out.val (H.val + j) else rd ψ out.val j) _ _ _ _ (by simp)
    ⟨lo, fun j => by rw [if_neg (by simp), if_neg (by simp)]⟩ ?_ ?_
  · rintro i it it' t hi e ⟨lt, ht⟩
    have old (j : ℕ) (h : ¬(H.val ≤ j ∧ j < H.val + i.val)) (h' : ¬(2 * H.val ≤ j ∧ j < 2 * H.val + i.val)) : rd ψ t.val j = rd ψ out.val j := by
      rw [ht, if_neg h, if_neg h']
    simp only [lam.eight.merge_loop.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step with get_slice ψ as ⟨p0, f0⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step with get_slice ψ as ⟨p1, f1⟩
    step with lsub M as ⟨both, f2⟩
    step with get_slice ψ as ⟨p3, f3⟩
    step with ladd M as ⟨p4, f4⟩
    step with get_slice ψ as ⟨p5, f5⟩
    step with lsub M as ⟨p6, f6⟩
    step as ⟨i4, e4⟩
    step as ⟨t1, g1⟩
    have l1 : t1.val.length = 4 * H.val := by simp [g1, lt]
    step as ⟨i5, e5⟩
    step with get_slice ψ as ⟨p7, f7⟩
    step with lsub M as ⟨p8, f8⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step with get_slice ψ as ⟨p9, f9⟩
    step with lsub M as ⟨p10, f10⟩
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step as ⟨t2, g2⟩
    refine ⟨_, rfl, by simp [g2, l1], fun j => ?_⟩
    rw [g1, Slice.set_val_eq, rd_set, if_neg (by omega), e7, e6, old _ (by omega) (by omega)] at f9
    rw [e1, old _ (by omega) (by omega)] at f0
    rw [e3, e2, old _ (by omega) (by omega)] at f1
    rw [old _ (by omega) (by omega)] at f5
    rw [g2, g1, Slice.set_val_eq, Slice.set_val_eq, rd_set, rd_set, List.length_set, lt, e9, e8, e4, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0, e5]
    by_cases c : j = 2 * H.val + i.val
    · subst c
      rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), show 2 * H.val + i.val - H.val = H.val + i.val by omega,
        show H.val + (2 * H.val + i.val) = 3 * H.val + i.val by omega]
    · by_cases c' : j = H.val + i.val
      · subst c'
        rw [if_neg (by omega), if_pos (by omega), if_pos (by omega), Nat.add_sub_cancel_left, ← Nat.add_assoc, ← two_mul]
      · rw [if_neg (by omega), if_neg (by omega), ht]
        split_ifs <;> first | rfl | omega
  · rintro it it' t e ht
    simp only [lam.eight.merge_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ht⟩
theorem level_spec {H H' : Usize} {below} (e : H = H') (hH : H'.val ≤ 128) (hb : Muls ψ x H'.val below) :
    Muls ψ x (2 * H'.val) (level I H H' below) := by
  subst e
  intro a b out room la lb lo lr
  unfold level
  step as ⟨i0, e0⟩
  step as ⟨a1, ea, la1⟩
  step as ⟨i1, e1⟩
  step as ⟨b1, eb, lb1⟩
  step as ⟨i2, e2⟩
  step as ⟨out1, back, eo, lo1, hback⟩
  step as ⟨i3, e3⟩
  refine spec_bind (core.slice.Slice.split_at_mut.spec room i3 (by scalar_tac)) ?_
  rintro ⟨⟨sums, room1⟩, split⟩ ⟨ls, lr1, -, -, hsplit⟩
  step as ⟨i4, e4⟩
  refine spec_bind (core.slice.Slice.split_at_mut.spec room1 i4 (by scalar_tac)) ?_
  rintro ⟨⟨middle, room2⟩, split1⟩ ⟨lm, lr2, -, -, hsplit1⟩
  dsimp only [Slice.length] at *
  refine spec_bind (halves_spec M H hH a1 b1 sums (by omega) (by omega) (by omega)) fun sums1 ⟨ls1, hs⟩ => ?_
  step as ⟨s, es, ls0⟩
  step as ⟨s1, es1, ls2⟩
  refine spec_bind (hb s s1 middle room2 ls0 (by scalar_tac) (by omega) (by omega)) ?_
  rintro ⟨middle1, room3⟩ ⟨lm1, lr3, hm⟩
  step as ⟨s2, es2, ls3⟩
  step as ⟨s3, es3, ls4⟩
  step as ⟨i5, e5⟩
  step as ⟨s4, back1, es4, ls5, hback1⟩
  refine spec_bind (hb s2 s3 s4 room3 ls3 ls4 (by scalar_tac) (by scalar_tac)) ?_
  rintro ⟨s5, room4⟩ ⟨ls6, lr4, hlow⟩
  step as ⟨s6, es6, ls7⟩
  step as ⟨s7, es7, ls8⟩
  step as ⟨i6, e6⟩
  have lo2 : (back1 s5).val.length = 4 * H.val := by rw [hback1]; simp; omega
  step as ⟨s8, back2, es8, ls9, hback2⟩
  refine spec_bind (hb s6 s7 s8 room4 (by scalar_tac) (by scalar_tac) (by scalar_tac) (by scalar_tac)) ?_
  rintro ⟨s9, room5⟩ ⟨ls10, lr5, hhigh⟩
  have lo3 : (back2 s9).val.length = 4 * H.val := by rw [hback2]; simp; omega
  refine spec_bind (merge_spec M H hH (back2 s9) middle1 lo3 lm1) fun out4 ⟨lo4, h4⟩ => (spec_ok _).2 ⟨?_, ?_, ?_⟩
  · rw [hback]; simp; omega
  · have := (hsplit1 middle1 room5 (by omega) (by omega)).2
    exact (hsplit sums1 _ (by omega) (by omega)).2
  · have ea' : a1.val = a.val := by rw [ea, List.slice, e0, ← la]; simp
    have eb' : b1.val = b.val := by rw [eb, List.slice, e1, ← lb]; simp
    have o5 : sm x (2 * (2 * H.val)) (rd ψ (back out4).val) = sm x (2 * (2 * H.val)) (rd ψ out4.val) :=
      sm_congr fun j hj => by rw [hback, rd_setSlice _ _ _ _ (by omega), if_pos (by omega), Nat.sub_zero]
    have low : sm x (2 * H.val) (rd ψ (back2 s9).val) = sm x (2 * H.val) (rd ψ s5.val) := sm_congr fun j hj => by
      rw [hback2, rd_setSlice _ _ _ _ (by omega), if_neg (by omega), hback1, rd_setSlice _ _ _ _ (by omega), if_pos (by omega), Nat.sub_zero]
    have high : sm x (2 * H.val) (fun i => rd ψ (back2 s9).val (2 * H.val + i)) = sm x (2 * H.val) (rd ψ s9.val) := sm_congr fun j hj => by
      rw [hback2, rd_setSlice _ _ _ _ (by omega), if_pos (by omega), e6, Nat.add_sub_cancel_left]
    have head (u v : List (lam.eight.Lanes W)) (h : u = v.slice 0 H.val) : sm x H.val (rd ψ u) = sm x H.val (rd ψ v) :=
      sm_congr fun j hj => by rw [h, rd_slice, if_pos (by omega), Nat.zero_add]
    have tail (u v : List (lam.eight.Lanes W)) (h : u = v.drop H.val) : sm x H.val (rd ψ u) = sm x H.val fun i => rd ψ v (H.val + i) :=
      sm_congr fun j hj => by rw [h, rd_drop]
    have two (f : ℕ → R) : sm x (2 * H.val) f = sm x H.val f + x ^ H.val * sm x H.val fun i => f (H.val + i) := by rw [two_mul, sm_split]
    rw [head _ _ es, tail _ _ es1, sm_congr fun j hj => (hs j hj).1, sm_congr fun j hj => (hs j hj).2, sm_add, sm_add] at hm
    rw [head _ _ es2, head _ _ es3] at hlow
    rw [tail _ _ es6, tail _ _ es7] at hhigh
    rw [o5, merge_math _ _ _ _ h4, low, high, hm, hlow, hhigh, two (rd ψ a.val), two (rd ψ b.val), ea', eb', two_mul H.val, pow_add]
    ring
theorem whole_spec (x : R) : Muls ψ x 256 (lam.eight.whole I) := by
  have h16 : Muls ψ x 16 (lam.eight.sixteen I) := sixteen_eq (I := I) ▸ level_spec M (H' := 8#usize)
    (show lam.eight.sixteen.H = _ by unfold lam.eight.sixteen.H; rfl) (by simp) (base_spec M x)
  have h32 : Muls ψ x 32 (lam.eight.thirty_two I) := thirty_two_eq (I := I) ▸ level_spec M (H' := 16#usize)
    (show lam.eight.thirty_two.H = _ by unfold lam.eight.thirty_two.H; rfl) (by simp) h16
  have h64 : Muls ψ x 64 (lam.eight.sixty_four I) := sixty_four_eq (I := I) ▸ level_spec M (H' := 32#usize)
    (show lam.eight.sixty_four.H = _ by unfold lam.eight.sixty_four.H; rfl) (by simp) h32
  have h128 : Muls ψ x 128 (lam.eight.half I) := half_eq (I := I) ▸ level_spec M (H' := 64#usize)
    (show lam.eight.half.H = _ by unfold lam.eight.half.H; rfl) (by simp) h64
  exact whole_eq (I := I) ▸ level_spec M (H' := 128#usize)
    (show lam.eight.whole.H = _ by unfold lam.eight.whole.H; rfl) (by simp) h128
end

end Refine.SeedEngine.Polys
