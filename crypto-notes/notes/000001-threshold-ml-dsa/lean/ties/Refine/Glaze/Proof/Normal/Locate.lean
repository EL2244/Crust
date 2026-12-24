import Refine.Glaze.Proof.Normal.Series
/-! # The piece and the place of a chance -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)

open Rust.Scalar ControlFlow Fx
namespace Nm
/-- The number that three words hold. -/
def val3 (a : Std.Array U64 3#usize) : ℕ := (a.val[0]!).val + (a.val[1]!).val * 2 ^ 64 + (a.val[2]!).val * 2 ^ 128
theorem three_words (a : Std.Array U64 3#usize) : ∃ x y z, a = Array.make 3#usize [x, y, z] := by
  obtain ⟨x, y, z, e⟩ := List.length_eq_three.1 (show a.val.length = 3 by simp)
  exact ⟨x, y, z, Std.Array.ext _ _ (by simpa using e)⟩
theorem val3_make (x y z : U64) : val3 (Array.make 3#usize [x, y, z]) = x.val + y.val * 2 ^ 64 + z.val * 2 ^ 128 := rfl

abbrev Up := core.ops.range.Range I32
abbrev up (it : Up) := core.iter.range.IteratorRange.next core.iter.range.StepI32 it
theorem up_loop {σ β : Type} (body : Up × σ → Result (ControlFlow (Up × σ) β)) (I : ℕ → σ → Prop) (post : β → Prop) (s : σ)
    (h0 : I 0 s)
    (hs : ∀ (i : I32) (k : ℕ) it it' s, i.val = k → k < 6 → up it = ok (some i, it') → I k s →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ I (k + 1) s' ⦄)
    (hd : ∀ it it' s, up it = ok (none, it') → I 6 s → body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (⟨0#i32, 6#i32⟩, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun s => 6 - s.1.start.val.toNat)
    (fun s => s.1.end.val = 6 ∧ 0 ≤ s.1.start.val ∧ s.1.start.val ≤ 6 ∧ I s.1.start.val.toNat s.2) _ _ _ ?_
    ⟨rfl, by simp, by simp, h0⟩
  rintro ⟨⟨a, b⟩, r⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  have lt : core.iter.range.StepI32.partialOrdInst.lt a b = ok (decide (a.val < b.val)) := rfl
  have cl : core.iter.range.StepI32.cloneInst.clone a = ok a := rfl
  by_cases h : a.val < b.val
  · have e : ∃ i : I32, i.val = a.val + 1 ∧ up ⟨a, b⟩ = ok (some a, ⟨i, b⟩) := by
      have key : core.iter.range.StepI32.forward_checked a 1#usize ⦃ o => ∃ n, o = some n ∧ n.val = a.val + 1 ⦄ := by
        show core.iter.range.IScalarStep.forward_checked a 1#usize ⦃ _ ⦄
        unfold core.iter.range.IScalarStep.forward_checked
        rw [dif_pos (by scalar_tac)]
        exact (spec_ok _).2 ⟨_, rfl, by simp⟩
      obtain ⟨_, e, n, rfl, hn⟩ := spec_imp_exists key
      refine ⟨n, hn, ?_⟩
      unfold up core.iter.range.IteratorRange.next
      dsimp only
      rw [lt, cl]
      simp only [h, decide_true, if_true, bind_tc_ok]
      exact (congrArg (· >>= _) e).trans (by rw [bind_tc_ok])
    obtain ⟨i, e1, e2⟩ := e
    refine spec_mono (hs a a.val.toNat _ _ r (by omega) (by omega) e2 h4) ?_
    rintro _ ⟨s', rfl, h5⟩
    exact ⟨⟨h1, by show 0 ≤ i.val; omega, by show i.val ≤ 6; omega, by
      show I i.val.toNat s'; rwa [show i.val.toNat = a.val.toNat + 1 by omega]⟩, by
      show 6 - i.val.toNat < 6 - a.val.toNat; omega⟩
  · have e : up ⟨a, b⟩ = ok (none, ⟨a, b⟩) := by
      simp only [up, core.iter.range.IteratorRange.next, lt, bind_tc_ok, h, decide_false, Bool.false_eq_true, if_false]
    refine spec_mono (hd _ _ r e (by rwa [show a.val.toNat = 6 by omega] at h4)) ?_
    rintro _ ⟨y, rfl, h5⟩
    exact h5

theorem size64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
/-- Two words shifted left by c, with the top bits of the lower one. -/
theorem join_words (x y s t : U64) (c : ℕ) (hc : c ≤ 64) (es : s.val = x.val <<< c % U64.size) (et : t.val = y.val >>> (64 - c)) :
    (s ||| t).val = y.val / 2 ^ (64 - c) + x.val % 2 ^ (64 - c) * 2 ^ c := by
  have e : 2 ^ 64 = 2 ^ (64 - c) * 2 ^ c := by rw [← pow_add]; congr 1; omega
  rw [Nat.shiftRight_eq_div_pow] at et
  rw [Nat.shiftLeft_eq, size64, e, Nat.mul_mod_mul_right] at es
  rw [UScalar.val_or, Nat.or_comm, ← UScalar.val_or, or_high (k := c) ?_ es, et]
  rw [et, Nat.div_lt_iff_lt_mul (by positivity), Nat.mul_comm, ← e]; exact lt64 y
theorem shift3 {x y z w : ℕ} (_ : x < 2 ^ 64) (_ : y < 2 ^ 64) (_ : z < 2 ^ 64) (hw : w ∈ [32, 16, 8, 4, 2, 1])
    (h0 : z / 2 ^ (64 - w) = 0) (h : 2 ^ (192 - 2 * w) ≤ x + y * 2 ^ 64 + z * 2 ^ 128) :
    let v := x * 2 ^ w % 2 ^ 64 + (x / 2 ^ (64 - w) + y % 2 ^ (64 - w) * 2 ^ w) * 2 ^ 64 +
      (y / 2 ^ (64 - w) + z % 2 ^ (64 - w) * 2 ^ w) * 2 ^ 128
    v = (x + y * 2 ^ 64 + z * 2 ^ 128) * 2 ^ w ∧ 2 ^ (192 - w) ≤ v := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reduceSub, Nat.reduceMul] at h0 h ⊢ <;> omega
theorem normalize_turn (N : ℕ) (i : I32) (n : ℕ) (it it') (b : Std.Array U64 3#usize) (k : U64) (ei : i.val = n) (hn : n < 6)
    (e : up it = ok (some i, it')) (a1 : k.val ≤ 64 + 32 * n) (a2 : val3 b = N * 2 ^ k.val) (a3 : 2 ^ (192 - 64 / 2 ^ n) ≤ val3 b) :
    normal.normalize_loop.body it b k ⦃ r => ∃ s' : Std.Array U64 3#usize × U64, r = cont (it', s') ∧
      s'.2.val ≤ 64 + 32 * (n + 1) ∧ val3 s'.1 = N * 2 ^ s'.2.val ∧ 2 ^ (192 - 64 / 2 ^ (n + 1)) ≤ val3 s'.1 ⦄ := by
  obtain ⟨x, y, z, rfl⟩ := three_words b
  rw [val3_make] at a2 a3
  simp only [normal.normalize_loop.body, e, bind_tc_ok, lift]
  step as ⟨c, ec⟩
  have ec : c.val = 32 / 2 ^ n := by rw [ec, Nat.shiftRight_eq_div_pow, show i.val.toNat = n by omega]
  have c1 : 1 ≤ c.val ∧ c.val ≤ 32 ∧ 64 / 2 ^ n = 2 * c.val ∧ 64 / 2 ^ (n + 1) = c.val ∧
      c.val ∈ [32, 16, 8, 4, 2, 1] := by
    rw [ec]; interval_cases n <;> simp
  step as ⟨z1, ez1⟩
  obtain rfl : z = z1 := ez1.symm
  step as ⟨d, ed⟩
  step as ⟨top, et⟩
  step with zero_mask top as ⟨m, hm⟩
  step as ⟨z1, ez1⟩
  obtain rfl : z = z1 := ez1.symm
  step as ⟨s2, es2⟩
  step as ⟨y1, ey1⟩
  obtain rfl : y = y1 := ey1.symm
  step as ⟨d1, ed1⟩
  step as ⟨t2, et2⟩
  step as ⟨z1, ez1⟩
  obtain rfl : z = z1 := ez1.symm
  step with pick_spec m _ z hm as ⟨z', ez'⟩
  step as ⟨q1, eq1⟩
  obtain rfl : q1 = Array.make 3#usize [x, y, z'] := eq1
  step as ⟨y1, ey1⟩
  obtain rfl : y = y1 := ey1.symm
  step as ⟨s1, es1⟩
  step as ⟨x1, ex1⟩
  obtain rfl : x = x1 := ex1.symm
  step as ⟨d2, ed2⟩
  step as ⟨t1, et1⟩
  step as ⟨y1, ey1⟩
  obtain rfl : y = y1 := ey1.symm
  step with pick_spec m _ y hm as ⟨y', ey'⟩
  step as ⟨q2, eq2⟩
  obtain rfl : q2 = Array.make 3#usize [x, y', z'] := eq2
  step as ⟨x1, ex1⟩
  obtain rfl : x = x1 := ex1.symm
  step as ⟨s0, es0⟩
  step as ⟨x1, ex1⟩
  obtain rfl : x = x1 := ex1.symm
  step with pick_spec m _ x hm as ⟨x', ex'⟩
  step as ⟨q3, eq3⟩
  obtain rfl : q3 = Array.make 3#usize [x', y', z'] := eq3
  have vc := hm.and_left c
  have vc' : (m &&& c).val ≤ 32 := by rw [vc]; split <;> omega
  step as ⟨k1, ek⟩
  have j2 := join_words z y s2 t2 c.val (by omega) es2 (by rw [et2, ed1])
  have j1 := join_words y x s1 t1 c.val (by omega) es1 (by rw [et1, ed2])
  rw [ed, Nat.shiftRight_eq_div_pow] at et
  rw [Nat.shiftLeft_eq, size64] at es0
  refine ⟨_, rfl, by show k1.val ≤ _; omega, ?_⟩
  dsimp only
  rw [val3_make, ek, vc, c1.2.2.2.1]
  rw [c1.2.2.1] at a3
  have lx := lt64 x; have ly := lt64 y; have lz := lt64 z
  by_cases u : top.val = 0
  · simp only [if_pos u] at ez' ey' ex' ⊢
    rw [ex', ey', ez', j1, j2, es0, pow_add, ← Nat.mul_assoc, ← a2]
    exact shift3 lx ly lz c1.2.2.2.2 (u ▸ et).symm a3
  · simp only [if_neg u] at ez' ey' ex' ⊢
    rw [ex', ey', ez', Nat.add_zero]
    refine ⟨a2, ?_⟩
    have : 2 ^ (64 - c.val) ≤ z.val := by
      by_contra w
      exact u (et.trans (Nat.div_eq_of_lt (by simpa using w)))
    have e2 : 2 ^ (192 - c.val) = 2 ^ (64 - c.val) * 2 ^ 128 := by rw [← pow_add]; congr 1; omega
    omega
theorem normalize_spec (a : Std.Array U64 3#usize) (h : 2 ^ 64 ≤ val3 a) : normal.normalize a ⦃ k b =>
    val3 b = val3 a * 2 ^ k.val ∧ 2 ^ 191 ≤ val3 b ∧ val3 b < 2 ^ 192 ⦄ := by
  have turns : ∀ (b : Std.Array U64 3#usize) (k : U64), k.val ≤ 64 → val3 b = val3 a * 2 ^ k.val → 2 ^ 128 ≤ val3 b →
      normal.normalize_loop ⟨0#i32, 6#i32⟩ b k ⦃ k b => val3 b = val3 a * 2 ^ k.val ∧ 2 ^ 191 ≤ val3 b ∧ val3 b < 2 ^ 192 ⦄ := by
    intro b k h1 h2 h3
    unfold normal.normalize_loop
    refine up_loop _ (fun i (s : Std.Array U64 3#usize × U64) => s.2.val ≤ 64 + 32 * i ∧ val3 s.1 = val3 a * 2 ^ s.2.val ∧
      2 ^ (192 - 64 / 2 ^ i) ≤ val3 s.1) _ _ ⟨h1, h2, h3⟩ ?_ ?_
    · rintro i n it it' ⟨b, k⟩ ei hn e ⟨a1, a2, a3⟩
      exact normalize_turn _ i n it it' b k ei hn e a1 a2 a3
    · rintro it it' ⟨b, k⟩ e ⟨a1, a2, a3⟩
      simp only [normal.normalize_loop.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, a2, a3, ?_⟩
      have := lt64 b.val[0]!; have := lt64 b.val[1]!; have := lt64 b.val[2]!
      show val3 b < _
      unfold val3; omega
  obtain ⟨x, y, z, rfl⟩ := three_words a
  rw [val3_make] at h turns ⊢
  unfold normal.normalize
  simp only [lift, bind_tc_ok]
  step as ⟨z1, ez1⟩
  obtain rfl : z = z1 := ez1.symm
  step with zero_mask z as ⟨m, hm⟩
  step as ⟨y1, ey1⟩
  obtain rfl : y = y1 := ey1.symm
  step as ⟨z1, ez1⟩
  obtain rfl : z = z1 := ez1.symm
  step with pick_spec m y z hm as ⟨z', ez'⟩
  step as ⟨q1, eq1⟩
  obtain rfl : q1 = Array.make 3#usize [x, y, z'] := eq1
  step as ⟨x1, ex1⟩
  obtain rfl : x = x1 := ex1.symm
  step as ⟨y1, ey1⟩
  obtain rfl : y = y1 := ey1.symm
  step with pick_spec m x y hm as ⟨y', ey'⟩
  step as ⟨q2, eq2⟩
  obtain rfl : q2 = Array.make 3#usize [x, y', z'] := eq2
  step as ⟨x1, ex1⟩
  obtain rfl : x = x1 := ex1.symm
  step as ⟨q3, eq3⟩
  obtain rfl : q3 = Array.make 3#usize [x &&& ~~~m, y', z'] := eq3
  have v0 := hm.not.and_right x
  have vk := hm.and_left 64#u64
  have lx := lt64 x
  refine turns _ _ ?_ ?_ ?_ <;> by_cases u : z.val = 0 <;>
    simp only [val3_make, v0, vk, ez', ey', u, if_true, if_false, not_true, not_false_iff, show (64#u64).val = 64 from rfl] <;> omega

theorem log_of {p k : ℕ} (h1 : 2 ^ 191 ≤ p * 2 ^ k) (h2 : p * 2 ^ k < 2 ^ 192) : k ≤ 191 ∧ Nat.log 2 p = 191 - k := by
  have p0 : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; simp at h1)
  have hk : k < 192 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 ((Nat.le_mul_of_pos_left _ p0).trans_lt h2)
  have e : 2 ^ 191 = 2 ^ (191 - k) * 2 ^ k := by rw [← pow_add]; congr 1; omega
  have e' : 2 ^ 192 = 2 ^ (191 - k + 1) * 2 ^ k := by rw [← pow_add]; congr 1; omega
  refine ⟨by omega, (Nat.log_eq_iff (.inr ⟨by norm_num, p0.ne'⟩)).2 ⟨?_, ?_⟩⟩
  · rw [e] at h1; exact Nat.le_of_mul_le_mul_right h1 (by positivity)
  · rw [e'] at h2; exact Nat.lt_of_mul_lt_mul_right h2
theorem log2_fine : Fine (ints tables.LOG2.val) (2 ^ 112) ∧
    -2 ^ 110 ≤ (ints tables.LOG2.val).headD 0 - spread (ints tables.LOG2.val) (2 ^ 112) ∧
    (ints tables.LOG2.val).headD 0 + spread (ints tables.LOG2.val) (2 ^ 112) ≤ 5 * 2 ^ 110 ∧
    3 * 2 ^ 110 ≤ Normal.chebyshev (ints tables.LOG2.val) (-2 ^ 112) := by
  unfold tables.LOG2; decide +kernel
/-- The leading zero bits of a chance from 2^-128 to 1/2. -/
theorem lead {p : ℕ} (h1 : 2 ^ 64 ≤ p) (h2 : p ≤ 2 ^ 191) : let k := 191 - Nat.log 2 p
    k < 128 ∧ 2 ^ 191 ≤ p * 2 ^ k ∧ p * 2 ^ k < 2 ^ 192 ∧ (k = 0 → p = 2 ^ 191) := by
  intro k
  have p0 : p ≠ 0 := by omega
  have a1 : 64 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by norm_num) h1
  have a2 : Nat.log 2 p ≤ 191 := by
    have := Nat.log_mono_right (b := 2) h2
    rwa [Nat.log_pow (by norm_num)] at this
  have b1 := Nat.pow_log_le_self 2 p0
  have b2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) p
  have e : 2 ^ 191 = 2 ^ Nat.log 2 p * 2 ^ k := by rw [← pow_add]; congr 1; omega
  have e' : 2 ^ 192 = 2 ^ (Nat.log 2 p).succ * 2 ^ k := by rw [← pow_add]; congr 1; omega
  refine ⟨by omega, e ▸ Nat.mul_le_mul_right _ b1, e' ▸ Nat.mul_lt_mul_of_pos_right b2 (by positivity), fun z => ?_⟩
  rw [show Nat.log 2 p = 191 by omega] at b1; omega
theorem piece : ∀ k < 128, Nat.log 2 k < 7 ∧ (k = 0 ∨ 2 ^ Nat.log 2 k ≤ k) ∧ k < 2 ^ (Nat.log 2 k + 1) ∧
    ∀ i < 7, (((k ||| 1) >>> i) ^^^ 1 = 0 ↔ i = Nat.log 2 k) := by decide +kernel
theorem locate_le {p : ℕ} (h1 : 2 ^ 64 ≤ p) (h2 : p ≤ 2 ^ 191) :
    (Normal.locate p).1 < 7 ∧ |(Normal.locate p).2| ≤ 3 * 2 ^ 111 := by
  obtain ⟨k1, k2, k3, k4⟩ := lead h1 h2
  unfold Normal.locate
  dsimp only at k1 k2 k3 k4 ⊢
  generalize 191 - Nat.log 2 p = k at *
  obtain ⟨i1, i2, i3, -⟩ := piece k k1
  obtain ⟨-, f1, f2, f3⟩ := log2_fine
  have near := abs_le.1 (chebyshev_near (t := ((p * 2 ^ k / 2 ^ 78 : ℕ) : ℤ) - 3 * 2 ^ 112) (τ := 2 ^ 112)
    (by rw [abs_le]; omega) (ints tables.LOG2.val))
  refine ⟨i1, ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | k0
  · rw [k4 rfl] at near ⊢
    rw [show (((2 ^ 191 * 2 ^ 0 / 2 ^ 78 : ℕ) : ℤ) - 3 * 2 ^ 112) = -2 ^ 112 by norm_num] at near ⊢
    rw [Nat.log_zero_right, abs_le]; constructor <;> omega
  · generalize Normal.chebyshev _ _ = v at *
    generalize Nat.log 2 k = i at *
    rw [abs_le]
    interval_cases i <;> constructor <;> omega
theorem ior_zero (x y : I128) : (x.val = 0 → (x ||| y).val = y.val) ∧ (y.val = 0 → (x ||| y).val = x.val) := by
  have z : ∀ w : I128, w.val = 0 → w.bv = 0 := fun w h => BitVec.eq_of_toInt_eq h
  constructor <;> intro h
  · show (x.bv ||| y.bv).toInt = _
    rw [z x h]; simp
  · show (x.bv ||| y.bv).toInt = _
    rw [z y h]; simp
theorem PIECES_val : normal.PIECES.val = 7 := by simp [normal.PIECES]
theorem TERMS_val : normal.TERMS.val = 32 := by simp [normal.TERMS]
theorem locate_turns (k : U64) (l : I128) (k1 : k.val < 128) (hl : |l.val| < 2 ^ 125) :
    normal.locate_loop ⟨0#usize, normal.PIECES⟩ k l (Array.repeat 7#usize 0#u64) 0#i128 ⦃ here t =>
      (∀ i < 7, Mask here.val[i]! (i = Nat.log 2 k.val)) ∧ t.val = 2 * l.val / 2 ^ Nat.log 2 k.val ⦄ := by
  obtain ⟨p1, -, -, p4⟩ := piece k.val k1
  generalize Nat.log 2 k.val = j at *
  have hl := abs_lt.1 hl
  unfold normal.locate_loop
  refine index_loop _ (fun n s => (∀ i < n, Mask s.1.val[i]! (i = j)) ∧ s.2.val = if j < n then 2 * l.val / 2 ^ j else 0)
    _ _ _ _ (by simp) ⟨nofun, rfl⟩ ?_ ?_
  · rintro i it it' ⟨here, t⟩ hi e ⟨a1, a2⟩
    have hi : i.val < 7 := PIECES_val ▸ hi
    dsimp only at a1 a2
    simp only [normal.locate_loop.body, e, bind_tc_ok, lift]
    step as ⟨s, es⟩
    step with zero_mask as ⟨m, hm⟩
    have hm : Mask m (i.val = j) := hm.congr (by rw [UScalar.val_xor, es, UScalar.val_or]; exact p4 _ hi)
    step as ⟨here1, eh⟩
    step as ⟨m1, em⟩
    obtain rfl : m = m1 := by rw [em, eh]; simp
    step with widen_spec m hm as ⟨w, ew⟩
    step as ⟨l2, el⟩
    step as ⟨sh, esh⟩
    have va := (sign_and ew sh).1
    rw [esh, shr_eq, el] at va
    refine ⟨_, rfl, fun n hn => ?_, ?_⟩
    · show Mask here1.val[n]! _
      rw [eh]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with u | rfl
      · have := a1 n u; simpa [Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne u.ne'] using this
      · simpa [Array.set_val_eq, List.getElem!_eq_getElem?_getD, hi] using hm
    · show (t ||| (w &&& sh)).val = _
      by_cases u : i.val = j
      · rw [(ior_zero _ _).1 (by rw [a2, if_neg (by omega)]), va, if_pos u, if_pos (by omega), u]
      · rw [(ior_zero _ _).2 (by rw [va, if_neg u]), a2]; exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨here, t⟩ e ⟨a1, a2⟩
    simp only [normal.locate_loop.body, e, bind_tc_ok]
    rw [PIECES_val] at a1 a2
    exact (spec_ok _).2 ⟨_, rfl, a1, a2.trans (if_pos p1)⟩
theorem top_words {x y z : ℕ} (hx : x < 2 ^ 64) (_ : y < 2 ^ 64) (h1 : 2 ^ 191 ≤ x + y * 2 ^ 64 + z * 2 ^ 128)
    (h2 : x + y * 2 ^ 64 + z * 2 ^ 128 < 2 ^ 192) : (y + z * 2 ^ 64) / 2 ^ 14 = (x + y * 2 ^ 64 + z * 2 ^ 128) / 2 ^ 78 ∧
      2 ^ 113 ≤ (y + z * 2 ^ 64) / 2 ^ 14 ∧ (y + z * 2 ^ 64) / 2 ^ 14 < 2 ^ 114 := by omega
theorem shl_small {k : ℕ} (h : k < 128) : |(k : ℤ) * 2 ^ 112| < 2 ^ 127 := by rw [abs_of_nonneg (by positivity)]; omega
theorem locate_spec (a : Std.Array U64 3#usize) (h1 : 2 ^ 64 ≤ val3 a) (h2 : val3 a ≤ 2 ^ 191) : normal.locate a ⦃ here t =>
    (∀ i < 7, Mask here.val[i]! (i = (Normal.locate (val3 a)).1)) ∧ t.val = (Normal.locate (val3 a)).2 ⦄ := by
  unfold normal.locate
  have hW := WIDE_val
  step with normalize_spec a h1 as ⟨k, b, e1, e2, e3⟩
  have ek : 191 - Nat.log 2 (val3 a) = k.val := by have := log_of (e1 ▸ e2) (e1 ▸ e3); omega
  have k1 : k.val < 128 := ek ▸ (lead h1 h2).1
  have bound := abs_le.1 (locate_le h1 h2).2
  unfold Normal.locate at bound ⊢
  dsimp only at bound ⊢
  rw [ek, ← e1] at bound ⊢
  obtain ⟨x, y, z, rfl⟩ := three_words b
  rw [val3_make] at e2 e3 bound ⊢
  simp only [lift, bind_tc_ok]
  step as ⟨z1, ez1⟩
  obtain rfl : z = z1 := ez1.symm
  step as ⟨i2, v2⟩
  step as ⟨y1, ey1⟩
  obtain rfl : y = y1 := ey1.symm
  step as ⟨i6, v6⟩
  step as ⟨i7, v7⟩
  step as ⟨i9, v9⟩
  have lx := lt64 x; have ly := lt64 y; have lz := lt64 z
  have tw := top_words lx ly e2 e3
  clear e1 e2 e3 ek h1 h2
  have w2 : i2.val = z.val * 2 ^ 64 := by
    rw [v2, c128, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by simp only [U128.size, U128.numBits, UScalarTy.numBits]; clear bound tw v2 v6 v7 v9; omega)
  have w7 : i7.val = (y.val + z.val * 2 ^ 64) / 2 ^ 14 := by
    rw [v7, v6, hW, UScalar.val_or, Nat.or_comm, ← UScalar.val_or, or_high (k := 64) (by rw [c128]; exact ly) w2, c128,
      Nat.shiftRight_eq_div_pow]
  rw [← tw.1, ← w7] at bound ⊢
  rw [← w7] at tw
  obtain ⟨-, b1, b2⟩ := tw
  clear w7 w2 v2 v7
  have w8 : (UScalar.hcast .I128 i7).val = i7.val := by
    rw [hcastI, bmod128 (by rw [Nat.abs_cast]; exact_mod_cast b2.trans (by norm_num))]
  have w9 : i9.val = 3 * 2 ^ 112 := by rw [v9, hW, Int.shiftLeft_eq, bmod_small (by norm_num)]
  step as ⟨t0, v0⟩
  step as ⟨i11, v11⟩
  have w11 : i11.val = k.val * 2 ^ 112 := by
    have : (UScalar.hcast .I128 k).val = k.val := by
      rw [UScalar.hcast_val_eq]; exact bmod128 (by rw [Nat.abs_cast]; omega)
    rw [v11, hW, this, Int.shiftLeft_eq, bmod_small (shl_small k1)]
  obtain ⟨f0, f1, f2, -⟩ := log2_fine
  have t1 : |t0.val| ≤ 2 ^ 112 := by rw [abs_le]; omega
  step with chebyshev_spec (Array.to_slice tables.LOG2) t0 t1 (by simpa using f0) as ⟨c, vc⟩
  have near := abs_le.1 (chebyshev_near t1 (ints tables.LOG2.val))
  have vc : c.val = Normal.chebyshev (ints tables.LOG2.val) t0.val := by simpa using vc
  rw [← vc] at near
  step as ⟨l, vl⟩
  rw [← w8, ← w9, ← v0, ← vc, ← w11, ← vl, w9] at bound ⊢
  step with locate_turns k l k1 (by rw [abs_lt]; omega) as ⟨here, t, u1, u2⟩
  step as ⟨i13, v13⟩
  have w13 : i13.val = 3 * 2 ^ 112 := by rw [v13, hW, Int.shiftLeft_eq, bmod_small (by norm_num)]
  step as ⟨r, vr⟩
  exact ⟨u1, by rw [vr, u2, w13]⟩

/-- gather adds the marked row to a row of zeros, and changes nothing if the mask on is clear. -/
theorem gather_spec (c : Std.Array I128 32#usize) (rows here) (on : U64) {b : Prop} [Decidable b] (j : ℕ) (hj : j < 7)
    (hh : ∀ i < 7, Mask here.val[i]! (i = j)) (ho : Mask on b) (hc : b → ∀ n < 32, (c.val[n]!).val = 0) :
    normal.gather c rows here on ⦃ r => ∀ n < 32, (r.val[n]!).val = if b then ((rows.val[j]!).val[n]!).val else (c.val[n]!).val ⦄ := by
  unfold normal.gather normal.gather_loop0
  refine index_loop _ (fun k r => ∀ n < 32, (r.val[n]!).val = if b ∧ j < k then ((rows.val[j]!).val[n]!).val else (c.val[n]!).val)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi e a
    have hi : i.val < 7 := PIECES_val ▸ hi
    simp only [normal.gather_loop0.body, e, bind_tc_ok, lift, core.hint.black_box]
    step as ⟨m0, em⟩
    have hm : Mask (m0 &&& on) (i.val = j ∧ b) := Mask.and (by rw [em, ← getElem!_pos]; exact hh _ hi) ho
    step with widen_spec _ hm as ⟨m, ew⟩
    have row : normal.gather_loop0_loop0 ⟨0#usize, normal.TERMS⟩ r rows i m ⦃ r' => ∀ n < 32,
        (r'.val[n]!).val = (r.val[n]! ||| (m &&& (rows.val[i.val]!).val[n]!)).val ⦄ := by
      unfold normal.gather_loop0_loop0
      refine spec_mono (fill_loop _ (fun n v => v = r.val[n]! ||| (m &&& (rows.val[i.val]!).val[n]!)) _ _ r (by simp)
        (by simp [TERMS_val]) ?_ ?_) fun r' h n hn => by rw [h.1 n (by simp) (TERMS_val ▸ hn)]
      · intro n it it' x _ hn e _ rest
        have hn : n.val < 32 := TERMS_val ▸ hn
        simp only [normal.gather_loop0_loop0.body, e, bind_tc_ok, lift]
        step as ⟨w, e1⟩
        step as ⟨v, e2⟩
        step as ⟨u, e3⟩
        step as ⟨y, e4⟩
        rw [e4, ← rest n.val (.inr le_rfl), e3, e2, e1, getElem!_pos x.val _ (by simpa using hn), getElem!_pos rows.val _ (by simpa using hi),
          getElem!_pos _ n.val (by simpa using hn)]
      · intro it it' x e
        simp [normal.gather_loop0_loop0.body, e]
    step with row as ⟨r', hr⟩
    refine ⟨_, rfl, fun n hn => ?_⟩
    have va := (sign_and ew (rows.val[i.val]!).val[n]!).1
    rw [hr n hn]
    by_cases u : i.val = j ∧ b
    · rw [(ior_zero _ _).1 (by rw [a n hn, if_neg (by omega), hc u.2 n hn]), va, if_pos u, if_pos ⟨u.2, by omega⟩, u.1]
    · rw [(ior_zero _ _).2 (by rw [va, if_neg u]), a n hn]
      exact if_congr (and_congr_right fun w => by have : i.val ≠ j := fun v => u ⟨v, w⟩; omega) rfl rfl
  · rintro it it' r e a
    simp only [normal.gather_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun n hn => (a n hn).trans (if_congr ?_ rfl rfl)⟩
    rw [PIECES_val]; exact and_iff_left hj
theorem ints_eq {a b : Std.Array I128 32#usize} (h : ∀ n < 32, (a.val[n]!).val = (b.val[n]!).val) : ints a.val = ints b.val := by
  refine List.ext_getElem (by simp) fun n h1 h2 => ?_
  have hn : n < 32 := by simpa using h1
  have := h n hn
  rw [getElem!_pos a.val n (by simpa using hn), getElem!_pos b.val n (by simpa using hn)] at this
  simpa [ints] using this
/-- Each row of the table fits its words, and its series lies between lo and hi. -/
def Between (rows : Std.Array (Std.Array I128 32#usize) 7#usize) (lo hi : ℤ) : Prop := ∀ i < 7,
  let c := ints (rows.val[i]!).val
  Fine c (3 * 2 ^ 111) ∧ lo ≤ c.headD 0 - spread c (3 * 2 ^ 111) ∧ c.headD 0 + spread c (3 * 2 ^ 111) ≤ hi
instance (rows lo hi) : Decidable (Between rows lo hi) := by unfold Between; infer_instance
theorem normal_between : Between tables.NORMAL (-2 ^ 112) (15 * 2 ^ 112) := by unfold tables.NORMAL; decide +kernel
theorem low_between : Between tables.RADIUS_LOW 0 (31 * 2 ^ 112) := by unfold tables.RADIUS_LOW; decide +kernel
theorem high_between : Between tables.RADIUS_HIGH 0 (31 * 2 ^ 112) := by unfold tables.RADIUS_HIGH; decide +kernel
theorem Between.invert {rows lo hi} (h : Between rows lo hi) {p : ℕ} (h1 : 2 ^ 64 ≤ p) (h2 : p ≤ 2 ^ 191) :
    lo ≤ Normal.invert rows p ∧ Normal.invert rows p ≤ hi := by
  have l := locate_le h1 h2
  have b := h _ l.1
  have := abs_le.1 (chebyshev_near l.2 (ints (rows.val[(Normal.locate p).1]!).val))
  unfold Normal.invert
  dsimp only at b
  constructor <;> omega
end Nm

end Refine.Glaze
