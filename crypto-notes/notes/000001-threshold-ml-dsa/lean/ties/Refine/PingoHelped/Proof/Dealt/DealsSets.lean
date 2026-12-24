import Refine.PingoHelped.Proof.Dealt.Hashes
/-! # choose, rank and next -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open dealt

theorem pascal_is : wedge.PASCAL ⦃ a => ∀ n < 32, ∀ k < 32, ((a.val[n]!).val[k]!).val = n.choose k ⦄ := by
  have inner (out : Std.Array (Std.Array U32 32#usize) 32#usize) (n : Usize) (hn : n.val < 32)
      (h0 : ∀ m < 32, ∀ k < 32, ((out.val[m]!).val[k]!).val = if m < n.val ∨ m = n.val ∧ k < 1 then m.choose k else 0) :
      wedge.pascal_loop0_loop0 out n 1#usize ⦃ r => ∀ m < 32, ∀ k < 32, ((r.val[m]!).val[k]!).val = if m < n.val + 1 then m.choose k else 0 ⦄ := by
    unfold wedge.pascal_loop0_loop0
    refine loop.spec_decr_nat (fun s => 33 - s.2.val) (fun s => 1 ≤ s.2.val ∧ s.2.val ≤ n.val + 1 ∧ ∀ m < 32, ∀ k < 32,
      ((s.1.val[m]!).val[k]!).val = if m < n.val ∨ m = n.val ∧ k < s.2.val then m.choose k else 0) _ _ _ ?_ ⟨by simp, by simp, h0⟩
    rintro ⟨o, j⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [wedge.pascal_loop0_loop0.body]
    split
    · rename_i c
      have c : j.val ≤ n.val := c
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step with Mldsa.read_spec o i (by simp; omega) as ⟨a, ha⟩
      step with Mldsa.read_spec a i1 (by simp; omega) as ⟨x, hx⟩
      step as ⟨i3, hi3⟩
      step with Mldsa.read_spec o i3 (by simp; omega) as ⟨a1, ha1⟩
      step with Mldsa.read_spec a1 j (by simp; omega) as ⟨y, hy⟩
      have vx : x.val = (n.val - 1).choose (j.val - 1) := by rw [hx, ha, h3 _ (by omega) _ (by omega), if_pos (by omega), hi, hi1]
      have vy : y.val = (n.val - 1).choose j.val := by rw [hy, ha1, h3 _ (by omega) _ (by omega), if_pos (by omega), hi3]
      have sum : x.val + y.val = n.val.choose j.val := by
        rw [vx, vy]
        obtain ⟨n', e⟩ : ∃ n', n.val = n' + 1 := ⟨n.val - 1, by omega⟩
        obtain ⟨j', e'⟩ : ∃ j', j.val = j' + 1 := ⟨j.val - 1, by omega⟩
        rw [e, e', Nat.choose_succ_succ']; rfl
      have bd : n.val.choose j.val ≤ 2 ^ 31 := (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      step as ⟨z, hz⟩
      step as ⟨a2, put, ha2, hp⟩
      step as ⟨a3, ha3⟩
      step as ⟨k1, hk1⟩
      refine ⟨by omega, by omega, fun m hm k hk => ?_, by omega⟩
      rw [hp, Mldsa.set_get _ _ _ _ (by simp; omega)]
      split_ifs with c1 c2 c3
      · subst c1
        rw [ha3, Mldsa.set_get _ _ _ _ (by simp; omega)]
        split_ifs with c4
        · rw [hz, sum, c4]
        · rw [ha2, Nm.bang_eq, h3 _ hm _ hk, if_pos (by omega)]
      · subst c1
        rw [ha3, Mldsa.set_get _ _ _ _ (by simp; omega), if_neg (by omega), ha2, Nm.bang_eq, h3 _ hm _ hk, if_neg (by omega)]
      · rw [h3 _ hm _ hk, if_pos (by omega)]
      · rw [h3 _ hm _ hk, if_neg (by omega)]
    · rename_i c
      have c : ¬ j.val ≤ n.val := c
      refine (spec_ok _).2 fun m hm k hk => ?_
      rw [h3 m hm k hk]
      split_ifs with c1 c2 c3
      · rfl
      · omega
      · exact (Nat.choose_eq_zero_of_lt (by omega)).symm
      · rfl
  unfold wedge.PASCAL wedge.pascal wedge.pascal_loop0
  refine loop.spec_decr_nat (fun s => 33 - s.2.val) (fun s => s.2.val ≤ 32 ∧ ∀ m < 32, ∀ k < 32,
    ((s.1.val[m]!).val[k]!).val = if m < s.2.val then m.choose k else 0) _ _ _ ?_ ⟨by simp, fun m hm k hk => by
      dsimp only
      rw [Array.repeat_val, getElem!_pos (List.replicate _ _) m (by simpa using hm), List.getElem_replicate, Array.repeat_val,
        getElem!_pos (List.replicate _ _) k (by simpa using hk), List.getElem_replicate]; rfl⟩
  rintro ⟨o, n⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  simp only [wedge.pascal_loop0.body]
  split
  · rename_i c
    have c : n.val < 32 := c
    step as ⟨a, put, ha, hp⟩
    step as ⟨a1, ha1⟩
    refine spec_bind (inner _ n c fun m hm k hk => ?_) fun r hr => ?_
    · rw [hp, Mldsa.set_get _ _ _ _ (by simp; omega)]
      split_ifs with c1 c2 c3
      · subst c1
        rw [ha1, Mldsa.set_get _ _ _ _ (by simp), if_pos (by simp; omega), show k = 0 by omega]; simp
      · subst c1
        rw [ha1, Mldsa.set_get _ _ _ _ (by simp), if_neg (by simp; omega), ha, Nm.bang_eq, h2 _ hm _ hk, if_neg (by omega)]
      · rw [h2 _ hm _ hk, if_pos (by omega)]
      · rw [h2 _ hm _ hk, if_neg (by omega)]
    · step as ⟨n1, hn1⟩
      exact ⟨by omega, by rw [hn1]; exact hr, by omega⟩
  · rename_i c
    have c : ¬ n.val < 32 := c
    exact (spec_ok _).2 fun m hm k hk => by rw [h2 m hm k hk, if_pos (by omega)]
theorem choose_is (n k : Usize) (hn : n.val < 32) (hk : k.val < 32) : wedge.choose n k ⦃ r => r.val = n.val.choose k.val ⦄ := by
  unfold wedge.choose
  step with pascal_is as ⟨a, ha⟩
  step with Mldsa.read_spec a n (by simpa using hn) as ⟨b, hb⟩
  step with Mldsa.read_spec b k (by simpa using hk) as ⟨c, hc⟩
  rw [← ha _ hn _ hk, ← hb, ← hc]; simp

/-- The place of the lowest set bit. -/
def low (n : ℕ) : ℕ := (List.range 32).findIdx n.testBit
theorem low_facts {n : ℕ} (h : n ≠ 0) {b : ℕ} (hb : b ≤ 32) (hn : n < 2 ^ b) : low n < b ∧ n.testBit (low n) ∧ ∀ v < low n, n.testBit v = false := by
  have top (v) (hv : n.testBit v) : v < b := by_contra fun c => by
    rw [Nat.testBit_lt_two_pow (hn.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hv
    exact absurd hv (by simp)
  have hlt : (List.range 32).findIdx n.testBit < (List.range 32).length := by
    obtain ⟨v, hv⟩ := Nat.exists_testBit_of_ne_zero h
    exact List.findIdx_lt_length_of_exists ⟨v, List.mem_range.2 ((top v hv).trans_le hb), hv⟩
  have t : n.testBit (low n) := by simpa [low] using List.findIdx_getElem (w := hlt)
  exact ⟨top _ t, t, fun v hv => by simpa using List.not_of_lt_findIdx hv⟩
theorem low_is (x : U32) : core.num.U32.trailing_zeros x ⦃ u => u.val = low x.val ⦄ := by
  have : low x.val ≤ 32 := by simpa [low] using List.findIdx_le_length (p := x.val.testBit) (xs := List.range 32)
  rw [core.num.U32.trailing_zeros, spec_ok]
  show (BitVec.ofNat 32 (low x.val)).toNat = _
  rw [BitVec.toNat_ofNat]; omega
theorem clear_low {n u : ℕ} (h1 : n.testBit u) (h0 : ∀ v < u, n.testBit v = false) : ∀ v < u + 1, (n &&& (n - 1)).testBit v = false := fun v c => by
  have e : n % 2 ^ (u + 1) = 2 ^ u := Nat.eq_of_testBit_eq fun w => by
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
    rcases Nat.lt_trichotomy w u with c | rfl | c
    · simp [h0 w c, c.ne']
    · simp [h1]
    · simp [c.ne, show ¬ w < u + 1 by omega]
  have p : 0 < 2 ^ u := Nat.two_pow_pos u
  have p2 : 2 ^ (u + 1) = 2 * 2 ^ u := by ring
  have e1 : n = 2 ^ (u + 1) * (n / 2 ^ (u + 1)) + 2 ^ u := by rw [← e, Nat.div_add_mod]
  have e2 : n - 1 = 2 ^ (u + 1) * (n / 2 ^ (u + 1)) + (2 ^ u - 1) := by omega
  rw [Nat.testBit_and, e2, Nat.testBit_two_pow_mul_add _ (by omega), Nat.testBit_two_pow_sub_one, if_pos c]
  rcases Nat.lt_succ_iff_lt_or_eq.1 c with c | rfl
  · simp [h0 v c]
  · simp

/-- The loop of rank, with fuel. -/
def rk : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f + 1, l, k => if l = 0 then 0 else (low l).choose k + rk f (l &&& (l - 1)) (k + 1)
theorem rank_loop_is (hw : Words64) (l : U32) (h : l.val < 2 ^ 31) :
    wedge.rank_loop l 0#usize 1#usize ⦃ r => r.val = rk 32 l.val 1 ∧ r.val ≤ 2 ^ 37 ⦄ := by
  have m := hw.max
  unfold wedge.rank_loop
  refine loop.spec_decr_nat (fun s => 33 - s.2.2.val) (fun s => s.1.val < 2 ^ 31 ∧ (∀ v < s.2.2.val - 1, s.1.val.testBit v = false) ∧ 1 ≤ s.2.2.val ∧
    s.2.2.val ≤ 32 ∧ s.2.1.val ≤ s.2.2.val * 2 ^ 31 ∧ s.2.1.val + rk (33 - s.2.2.val) s.1.val s.2.2.val = rk 32 l.val 1) _ _ _ ?_
    ⟨h, by simp, by simp, by simp, by simp, by simp⟩
  rintro ⟨x, out, k⟩ ⟨h1, h2, h3, h4, h5, h6⟩
  dsimp only at h1 h2 h3 h4 h5 h6
  rw [show 33 - k.val = (32 - k.val) + 1 by omega, rk] at h6
  simp only [wedge.rank_loop.body]
  split
  · rename_i c
    have z : x.val ≠ 0 := fun e => by rw [UScalar.eq_of_val_eq (show x.val = (0#u32).val from e)] at c; simp at c
    obtain ⟨a, b, c⟩ := low_facts z (by norm_num) h1
    have kl : k.val - 1 ≤ low x.val := by_contra fun d => by rw [h2 _ (by omega)] at b; cases b
    step with low_is x as ⟨u, hu⟩
    simp only [lift, bind_tc_ok]
    have vu : (UScalar.cast .Usize u).val = low x.val := by rw [← hu]; simp
    step with choose_is (UScalar.cast .Usize u) k (by omega) (by omega) as ⟨y, hy⟩
    have : y.val ≤ 2 ^ 31 := hy ▸ (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    step as ⟨o, ho⟩
    step as ⟨d, hd⟩
    step as ⟨k1, hk⟩
    have e : (x &&& d).val = x.val &&& (x.val - 1) := by rw [UScalar.val_and, hd]
    refine ⟨e ▸ Nat.and_le_left.trans_lt h1, fun v hv => e ▸ clear_low b c v (by omega), by omega, by omega, by rw [hk, Nat.succ_mul]; omega, ?_, by omega⟩
    rw [← h6, if_neg z, e, ho, hy, vu, hk, Nat.add_assoc, show 33 - (k.val + 1) = 32 - k.val by omega]
  · rename_i c
    have z : x.val = 0 := by_contra fun e => c (by simpa using fun e' => e (by rw [e']))
    rw [if_pos z] at h6
    exact (spec_ok _).2 ⟨h6, by omega⟩
theorem rank_is (hw : Words64) (l : U32) (h : l.val < 2 ^ 31) : wedge.rank l ⦃ r => r.val = rk 32 l.val 1 ∧ r.val ≤ 2 ^ 37 ⦄ := rank_loop_is hw l h

/-- next, on numbers. -/
def nx (s : ℕ) : ℕ := if s = 0 then 0 else let up := s + (s &&& (2 ^ 32 - s) % 2 ^ 32); up ||| ((s ^^^ up) >>> (low s + 2))
theorem next_is (s : U32) (h : s.val < 2 ^ 29) : wedge.next s ⦃ r => r.val = nx s.val ⦄ := by
  unfold wedge.next nx
  split
  · rename_i c; subst c; simp
  · rename_i c
    have z : s.val ≠ 0 := fun e => c (UScalar.eq_of_val_eq e)
    obtain ⟨a, -⟩ := low_facts z (by norm_num) h
    have nb : UScalarTy.U32.numBits = 32 := rfl
    step with low_is s as ⟨u, hu⟩
    step as ⟨i, hi⟩
    simp only [lift, bind_tc_ok]
    have : (s &&& i).val ≤ s.val := by rw [UScalar.val_and]; exact Nat.and_le_left
    step as ⟨up, hup⟩
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    rw [if_neg z, UScalar.val_or, hk, UScalar.val_xor, hup, UScalar.val_and, hi, hj, hu]
theorem ones_is (x : U32) : core.num.U32.count_ones x ⦃ r => r.val = size x.val ∧ r.val ≤ 32 ⦄ := by
  have l : ((List.range 32).filter x.val.testBit).length ≤ 32 := (List.length_filter_le _ _).trans (by simp)
  have e : size x.val = ((List.range 32).filter x.val.testBit).length := by
    rw [size, members, show 64 = 32 + 32 from rfl, List.range_add, List.filter_append, List.length_append,
      List.filter_eq_nil_iff (l := List.map _ _) |>.2 fun v hv => ?_]
    · rfl
    · obtain ⟨w, -, rfl⟩ := List.mem_map.1 hv
      rw [Nat.testBit_lt_two_pow (x.hBounds.trans_le (Nat.pow_le_pow_right (by norm_num) (by simp [UScalarTy.numBits])))]; simp
  rw [core.num.U32.count_ones, spec_ok]
  show (BitVec.ofNat 32 _).toNat = _ ∧ (BitVec.ofNat 32 _).toNat ≤ _
  rw [BitVec.toNat_ofNat, e]; omega


end Refine.PingoHelped.Dealt
