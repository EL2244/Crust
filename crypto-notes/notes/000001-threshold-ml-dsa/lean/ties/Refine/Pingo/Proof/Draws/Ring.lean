import Refine.Pingo.Proof.Draws.Four
/-! # The product with a self-adjoint element -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Refine.Glaze (Runs firstKept draws retry)
open _root_.Pingo.Squares (Vectors horner variance)
open _root_.Pingo.Relation (spin adjoint)
namespace Dr
open Finset Sq

def part (p : ℕ) (v : ℤ) : ℤ := if p = 0 then v % 2 ^ 58 else v / 2 ^ 58
theorem part_le (p : ℕ) {v : ℤ} (h : |v| ≤ 2 ^ 116) : |part p v| ≤ 2 ^ 58 := by
  rw [abs_le] at h ⊢; unfold part; split <;> omega
theorem part_sum (v : ℤ) : v = part 0 v + part 1 v * 2 ^ 58 := by simp only [part, if_true, one_ne_zero, if_false]; omega
theorem ext_part (y : Fin 256 → ℤ) (m : ℤ) : ext y m = ext (fun i => part 0 (y i)) m + ext (fun i => part 1 (y i)) m * 2 ^ 58 := by
  simp only [ext]; rw [part_sum (y _)]; simp only [← part_sum]; conv_lhs => rw [part_sum (y _)]
  ring
def fold (u : ℕ → ℤ) (v : Fin 256 → ℤ) (k : ℤ) (n : ℕ) : ℤ := u 0 * ext v k + ∑ i ∈ Ico 1 n, u i * (ext v (k - i) + ext v (k + i))
theorem ext_shift (y : Fin 256 → ℤ) (m : ℤ) (h0 : 0 ≤ m) (h : m < 512) : ext y (m - 256) = -ext y m := by
  simp only [ext, show (m - 256) % 256 = m % 256 by omega]
  split_ifs <;> first | omega | ring
theorem spin_whole (x : Fin 128 → ℤ) (y : Fin 256 → ℤ) (k : Fin 256) : spin (Relation.whole x) y k = fold (atN (Relation.whole x)) y k.val 128 := by
  have w (i : ℕ) (h1 : 1 ≤ i) (h : i < 128) : atN (Relation.whole x) (256 - i) = -atN (Relation.whole x) i := by
    simp only [atN, Relation.whole, Fin.ofNat]
    rw [dif_neg (by omega), dif_pos (by omega), dif_pos (by omega)]; congr 2; exact Fin.ext (by dsimp only; omega)
  have z : atN (Relation.whole x) 128 = 0 := by simp [atN, Relation.whole, Fin.ofNat]
  have := k.2
  rw [spin_ext, fold]
  generalize atN (Relation.whole x) = u at w z
  have s (f : ℕ → ℤ) : ∑ i ∈ range 256, f i = f 0 + (∑ i ∈ Ico 1 128, f i + (f 128 + ∑ i ∈ Ico 1 128, f (256 - i))) := by
    rw [range_eq_Ico, ← sum_Ico_consecutive _ (show 0 ≤ 128 by omega) (show 128 ≤ 256 by omega),
      sum_eq_sum_Ico_succ_bot (show 0 < 128 by omega), sum_eq_sum_Ico_succ_bot (show 128 < 256 by omega), add_assoc,
      sum_Ico_reflect f 1 (show 128 ≤ 256 + 1 by omega)]
  rw [s, z, zero_mul, zero_add, ← sum_add_distrib, Nat.cast_zero, sub_zero]
  refine congrArg _ (sum_congr rfl fun i hi => ?_)
  rw [mem_Ico] at hi
  rw [w i hi.1 hi.2, show (k.val : ℤ) - (256 - i : ℕ) = k.val + i - 256 by omega, ext_shift _ _ (by omega) (by omega)]; ring

abbrev Two (N : Usize) := Std.Array (Std.Array I64 N) 2#usize
def at2 {N : Usize} (s : Two N) (p i : ℕ) : ℤ := ((s.val[p]!).val[i]!).val
theorem HALF_val : wide.HALF = 58#u32 := by simp [wide.HALF]
theorem up128 (x : I64) : (IScalar.cast .I128 x).val = x.val := by
  rw [IScalar.cast_val_eq]; exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]; scalar_tac) (by simp [IScalarTy.numBits]; scalar_tac)
theorem and58 (x m : I128) (h : m.val = 2 ^ 58 - 1) : (x &&& m).val = x.val % 2 ^ 58 := by
  have hm : m.bv = BitVec.ofNat 128 (2 ^ 58 - 1) := by
    apply BitVec.eq_of_toInt_eq; exact h.trans (by decide)
  show (x.bv &&& m.bv).toInt = x.bv.toInt % 2 ^ 58
  have e : (x.bv &&& m.bv).toNat = x.bv.toNat % 2 ^ 58 := by
    rw [BitVec.toNat_and, hm, show (BitVec.ofNat 128 (2 ^ 58 - 1)).toNat = 2 ^ 58 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have : x.bv.toNat < 2 ^ 128 := x.bv.isLt
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, e]
  show (if _ < 2 ^ 128 then _ else _ - ((2 ^ 128 : ℕ) : ℤ)) = (if _ < 2 ^ 128 then _ else _ - ((2 ^ 128 : ℕ) : ℤ)) % _
  split_ifs <;> omega

theorem parts_spec (a : Slice I128) (v : ℕ → ℤ) (la : 256 ≤ a.length) (h : ∀ i < 256, (a.val[i]!).val = v i) (bv : ∀ i, |v i| ≤ 2 ^ 116) :
    wide.parts a ⦃ r => ∀ p < 2, ∀ i < 256, at2 r p i = part p (v i) ⦄ := by
  unfold wide.parts wide.parts_loop
  rw [N_val]
  refine index_loop _ (fun k (r : Two 256#usize) => ∀ p < 2, ∀ i < k, at2 r p i = part p (v i)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e hr
    have hi : i.val < 256 := by simpa using hi
    have li : i.val < a.val.length := by scalar_tac
    simp only [wide.parts_loop.body, e, bind_tc_ok, lift, HALF_val]
    step as ⟨x, hx⟩
    rw [← getElem!_pos a.val _ li] at hx
    have vx : x.val = v i := by rw [hx, h _ hi]
    step as ⟨m, hm⟩
    have vm : m.val = 2 ^ 58 := by rw [hm]; simp [I128.size, I128.numBits, Int.shiftLeft_eq]
    step as ⟨m1, hm1⟩
    step as ⟨a1, back, ha1, hback⟩
    step with upd_spec a1 i _ (by simpa using hi) as ⟨a2, ha2⟩
    step as ⟨x', hx'⟩
    rw [← getElem!_pos a.val _ li, ← hx] at hx'
    step as ⟨s, hs⟩
    step as ⟨a3, back1, ha3, hback1⟩
    step with upd_spec a3 i _ (by simpa using hi) as ⟨a4, ha4⟩
    have b0 := part_le 0 (bv i); have b1 := part_le 1 (bv i)
    have c0 : (IScalar.cast .I64 (x &&& m1)).val = part 0 (v i) := by
      rw [IScalar.cast_val_eq, and58 _ _ (by omega), vx]; exact Glaze.Rotation.bmod_small (k := 63) (b0.trans_lt (by norm_num))
    have c1 : (IScalar.cast .I64 s).val = part 1 (v i) := by
      rw [IScalar.cast_val_eq, hs, hx', vx, Int.shiftRight_eq_div_pow]; exact Glaze.Rotation.bmod_small (k := 63) (b1.trans_lt (by norm_num))
    rw [← getElem!_pos r.val _ (by simp)] at ha1
    rw [← getElem!_pos (back a2).val _ (by simp), hback, set_get _ _ _ _ (by simp), if_neg (by simp)] at ha3
    refine ⟨_, rfl, fun p hp j hj => ?_⟩
    have old := hr p hp j
    rw [at2] at old ⊢
    rw [hback1, set_get _ _ _ _ (by simp), hback]
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
    · rw [if_neg (by simp), set_get _ _ _ _ (by simp), if_pos (by simp), ha2, set_get _ _ _ _ (by simpa using hi), ha1]
      split_ifs with c
      · rw [c, c0]
      · exact old (by omega)
    · rw [if_pos (by simp), ha4, set_get _ _ _ _ (by simpa using hi), ha3]
      split_ifs with c
      · rw [c, c1]
      · exact old (by omega)
  · intro it it' r e hr
    simp only [wide.parts_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩

theorem spread_spec (b : Two 256#usize) (t) (y : ℕ → Fin 256 → ℤ) (hb : ∀ p < 2, ∀ i < 256, at2 b p i = atN (y p) i) (hy : ∀ p i, |y p i| ≤ 2 ^ 58) :
    wide.long_loop0 ⟨0#usize, 2#usize⟩ b t ⦃ r => ∀ p < 2, ∀ n : ℕ, n < 512 → at2 r p n = ext (y p) (n - 128) ⦄ := by
  unfold wide.long_loop0
  refine index_loop _ (fun k (r : Two 512#usize) => ∀ p < k, ∀ n : ℕ, n < 512 → at2 r p n = ext (y p) (n - 128)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro p it it' r hp e hr
    have hp : p.val < 2 := by simpa using hp
    simp only [wide.long_loop0.body, e, bind_tc_ok]
    have inner : wide.long_loop0_loop0 ⟨0#usize, wide.N⟩ b r p ⦃ s => (∀ q, q ≠ p.val → s.val[q]! = r.val[q]!) ∧
        ∀ n : ℕ, n < 512 → at2 s p n = ext (y p) (n - 128) ⦄ := by
      unfold wide.long_loop0_loop0
      rw [N_val]
      refine index_loop _ (fun k (s : Two 512#usize) => (∀ q, q ≠ p.val → s.val[q]! = r.val[q]!) ∧
        ∀ n : ℕ, n < 512 → (n + 128) % 256 < k → at2 s p n = ext (y p) (n - 128)) _ _ _ _ (by simp)
        ⟨fun _ _ => rfl, fun _ _ c => absurd c (Nat.not_lt_zero _)⟩ ?_ ?_
      · intro j it it' s hj e ⟨h1, h2⟩
        have hj : j.val < 256 := by simpa using hj
        simp only [wide.long_loop0_loop0.body, e, bind_tc_ok, N_val]
        step with get_spec b p (by simpa using hp) as ⟨a, ha⟩
        step with get_spec a j (by simpa using hj) as ⟨x, hx⟩
        have vx : x.val = y p ⟨j.val, hj⟩ := by
          rw [hx, ha, ← at2, hb _ hp _ hj, atN]; congr 1; exact Fin.ext (by simp only [Fin.ofNat]; omega)
        have bx := abs_le.1 (vx ▸ hy p ⟨j.val, hj⟩)
        step as ⟨i1, e1⟩
        step as ⟨i2, e2⟩
        step as ⟨a1, back, ha1, hback⟩
        rw [← getElem!_pos s.val _ (by simpa using hp)] at ha1
        step with upd_spec a1 i2 x (by scalar_tac) as ⟨a2, ha2⟩
        step with get_spec b p (by simpa using hp) as ⟨a', ha'⟩
        rw [← ha] at ha'; subst ha'
        step with get_spec a' j (by simpa using hj) as ⟨x', hx'⟩
        rw [← hx] at hx'; subst hx'
        step as ⟨i4, e4⟩
        step as ⟨i5, e5⟩
        step as ⟨i6, e6⟩
        step as ⟨i7, e7⟩
        step as ⟨i8, e8⟩
        have v8 : i8.val = (384 + j.val) % 512 := by rw [e8, e7, e6, e5, e4]
        step as ⟨a4, back1, ha4, hback1⟩
        rw [← getElem!_pos (back a2).val _ (by simpa using hp), hback, set_get _ _ _ _ (by simpa using hp), if_pos rfl] at ha4
        step as ⟨z, hz⟩
        step with upd_spec a4 i8 z (by scalar_tac) as ⟨a5, ha5⟩
        refine ⟨_, rfl, fun q hq => ?_, fun n hn c => ?_⟩
        · rw [hback1, set_get _ _ _ _ (by simpa using hp), if_neg hq, hback, set_get _ _ _ _ (by simpa using hp), if_neg hq, h1 q hq]
        · rw [at2, hback1, set_get _ _ _ _ (by simpa using hp), if_pos rfl, ha5, set_get _ _ _ _ (by scalar_tac), ha4, ha2,
            set_get _ _ _ _ (by scalar_tac), ha1]
          split_ifs with c1 c2
          · rw [hz, vx, ext_neg _ ⟨j.val, hj⟩ _ (by dsimp only; omega)]
          · rw [vx, ext_pos _ ⟨j.val, hj⟩ _ (by dsimp only; omega)]
          · exact h2 n hn (by omega)
      · intro it it' s e h
        simp only [wide.long_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, h.1, fun n hn => h.2 n hn (by simp; omega)⟩
    step with inner as ⟨s, s1, s2⟩
    refine ⟨_, rfl, fun q hq n hn => ?_⟩
    by_cases c : q = p.val
    · rw [c, s2 n hn]
    · rw [at2, s1 q c, ← at2, hr q (by omega) n hn]
  · intro it it' r e hr
    simp only [wide.long_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩

theorem add128 (x y : I128) (h : |x.val + y.val| < 2 ^ 127) : (core.num.I128.wrapping_add x y).val = x.val + y.val := by
  rw [core.num.I128.wrapping_add_val_eq]; exact Glaze.Rotation.bmod_small (k := 127) h
theorem mul128 (x y : I128) (hx : |x.val| ≤ 2 ^ 58) (hy : |y.val| ≤ 2 ^ 59) :
    (core.num.I128.wrapping_mul x y).val = x.val * y.val ∧ |x.val * y.val| ≤ 2 ^ 117 := by
  have p : |x.val * y.val| ≤ 2 ^ 117 := by rw [abs_mul]; exact (mul_le_mul hx hy (abs_nonneg _) (by norm_num)).trans (by norm_num)
  exact ⟨by rw [core.num.I128.wrapping_mul_val_eq]; exact Glaze.Rotation.bmod_small (k := 127) (by omega), p⟩
/-- The three sums after n terms. -/
def Three (u : ℕ → ℕ → ℤ) (y : ℕ → Fin 256 → ℤ) (k : ℤ) (n : ℕ) (s : I128 × I128 × I128) : Prop :=
  s.1.val = fold (u 0) (y 0) k n ∧ s.2.1.val = fold (u 1) (y 1) k n ∧ s.2.2.val = fold (u 0) (y 1) k n + fold (u 1) (y 0) k n ∧
  |s.1.val| ≤ n * 2 ^ 118 ∧ |s.2.1.val| ≤ n * 2 ^ 118 ∧ |s.2.2.val| ≤ n * 2 ^ 118
theorem fold_succ (u v k) (n : ℕ) (h : 1 ≤ n) : fold u v k (n + 1) = fold u v k n + u n * (ext v (k - n) + ext v (k + n)) := by
  rw [fold, sum_Ico_succ_top h, fold, add_assoc]

theorem terms_spec (a : Two 256#usize) (low high : Slice I64) (u y) (k : ℤ) (ha : ∀ p < 2, ∀ i < 256, at2 a p i = u p i) (bu : ∀ p i, |u p i| ≤ 2 ^ 58)
    (hy : ∀ p i, |y p i| ≤ 2 ^ 58) (l0 : low.val.length = 256) (l1 : high.val.length = 256)
    (h0 : ∀ i : ℕ, i < 256 → (low.val[i]!).val = ext (y 0) (k + i - 128)) (h1 : ∀ i : ℕ, i < 256 → (high.val[i]!).val = ext (y 1) (k + i - 128))
    (s0 s2 s1) (h : Three u y k 1 (s0, s2, s1)) (m : Usize) (hm : m.val = 128) :
    wide.long_loop1_loop0 ⟨1#usize, m⟩ a low high s0 s2 s1 ⦃ Three u y k 128 ⦄ := by
  unfold wide.long_loop1_loop0
  refine index_loop _ (fun n s => 1 ≤ n ∧ Three u y k n s) _ _ _ _ (by simp [hm]) ⟨by simp, h⟩ ?_ ?_
  · rintro i it it' ⟨t0, t2, t1⟩ hi e ⟨i1, e0, e2, e1, b0, b2, b1⟩
    dsimp only at e0 e2 e1 b0 b2 b1
    simp only [wide.long_loop1_loop0.body, e, bind_tc_ok, N_val, lift]
    step with get_spec a 0#usize (by simp) as ⟨p0, hp0⟩
    step with get_spec p0 i (by simp; omega) as ⟨x0, hx0⟩
    step with get_spec a 1#usize (by simp) as ⟨p1, hp1⟩
    step with get_spec p1 i (by simp; omega) as ⟨x1, hx1⟩
    have v0 : (IScalar.cast .I128 x0).val = u 0 i := by rw [up128, hx0, hp0, ← ha 0 (by simp) i (by omega)]; rfl
    have v1 : (IScalar.cast .I128 x1).val = u 1 i := by rw [up128, hx1, hp1, ← ha 1 (by simp) i (by omega)]; rfl
    step as ⟨c, hc⟩
    step as ⟨j, hj⟩
    step as ⟨f, hf⟩
    step as ⟨c', hc'⟩
    step as ⟨j', hj'⟩
    step as ⟨f', hf'⟩
    step as ⟨d, hd⟩
    step as ⟨n, hn⟩
    step as ⟨g, hg⟩
    step as ⟨d', hd'⟩
    step as ⟨n', hn'⟩
    step as ⟨g', hg'⟩
    have pair (s : Slice I64) (v : Fin 256 → ℤ) (l : s.val.length = 256) (hs : ∀ i : ℕ, i < 256 → (s.val[i]!).val = ext v (k + i - 128))
        (bv : ∀ i, |v i| ≤ 2 ^ 58) (j1 j2 : ℕ) (q1 : j1 = 128 - i.val) (q2 : j2 = 128 + i.val) (f1 f2 : I64) (w1 : f1 = s.val[j1]!) (w2 : f2 = s.val[j2]!) :
        (IScalar.cast .I128 (core.num.I64.wrapping_add f1 f2)).val = ext v (k - i.val) + ext v (k + i.val) ∧
        |(IScalar.cast .I128 (core.num.I64.wrapping_add f1 f2)).val| ≤ 2 ^ 59 := by
      have a1 := hs j1 (by omega); have a2 := hs j2 (by omega)
      rw [← w1, show k + j1 - 128 = k - i.val by omega] at a1
      rw [← w2, show k + j2 - 128 = k + i.val by omega] at a2
      have := (abs_add_le _ _).trans (add_le_add (ext_le bv (k - i.val)) (ext_le bv (k + i.val)))
      have e : (IScalar.cast .I128 (core.num.I64.wrapping_add f1 f2)).val = ext v (k - i.val) + ext v (k + i.val) := by
        rw [up128, add64 _ _ (by rw [a1, a2]; omega), a1, a2]
      exact ⟨e, by rw [e]; omega⟩
    obtain ⟨w0, q0⟩ := pair low _ l0 h0 (hy 0) j j' (by omega) (by omega) f f' (by rw [hf, getElem!_pos]) (by rw [hf', getElem!_pos])
    obtain ⟨w1, q1⟩ := pair high _ l1 h1 (hy 1) n n' (by omega) (by omega) g g' (by rw [hg, getElem!_pos]) (by rw [hg', getElem!_pos])
    generalize IScalar.cast .I128 (core.num.I64.wrapping_add f f') = B0 at *
    generalize IScalar.cast .I128 (core.num.I64.wrapping_add g g') = B1 at *
    generalize IScalar.cast .I128 x0 = A0 at *
    generalize IScalar.cast .I128 x1 = A1 at *
    obtain ⟨m00, r00⟩ := mul128 A0 B0 (v0 ▸ bu _ _) q0
    obtain ⟨m01, r01⟩ := mul128 A0 B1 (v0 ▸ bu _ _) q1
    obtain ⟨m10, r10⟩ := mul128 A1 B0 (v1 ▸ bu _ _) q0
    obtain ⟨m11, r11⟩ := mul128 A1 B1 (v1 ▸ bu _ _) q1
    have : (i.val : ℤ) ≤ 127 := by omega
    rw [abs_le] at r00 r01 r10 r11 b0 b1 b2
    have z0 := add128 t0 _ (by rw [m00, abs_lt]; constructor <;> linarith)
    have z2 := add128 t2 _ (by rw [m11, abs_lt]; constructor <;> linarith)
    have z1' := add128 t1 _ (by rw [m01, abs_lt]; constructor <;> linarith)
    have z1 := add128 _ (core.num.I128.wrapping_mul A1 B0) (by rw [z1', m01, m10, abs_lt]; constructor <;> linarith)
    refine ⟨_, rfl, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · rw [z0, m00, fold_succ _ _ _ _ i1, e0, v0, w0]
    · rw [z2, m11, fold_succ _ _ _ _ i1, e2, v1, w1]
    · rw [z1, z1', m01, m10, fold_succ _ _ _ _ i1, fold_succ _ _ _ _ i1, e1, v0, v1, w0, w1]; ring
    · rw [z0, m00, abs_le]; push_cast; constructor <;> linarith
    · rw [z2, m11, abs_le]; push_cast; constructor <;> linarith
    · rw [z1, z1', m01, m10, abs_le]; push_cast; constructor <;> linarith
  · rintro it it' ⟨t0, t2, t1⟩ e ⟨-, h⟩
    simp only [wide.long_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hm ▸ h⟩
end Dr

end Refine.Pingo
