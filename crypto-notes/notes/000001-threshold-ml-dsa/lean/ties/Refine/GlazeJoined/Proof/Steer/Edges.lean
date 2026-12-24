import Refine.GlazeJoined.Proof.Steer.Base
/-! # The score of offsets -/
noncomputable section
namespace Refine.GlazeJoined.Steers
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical ControlFlow Finset
open Common (Bytes Fq q modpm)
open Fips204 (R Rq real decompose w1Encode)
open Mldsa (par ri rq vi used Red AllRed AllUnder IsMatrix ballLoop Poly intProduct read_spec set_get Gives Took)
open Glaze (Vec Ints Small ip setOf cellsOf Q_val N_val)
open Glaze.Steering (Key File FileIs grid sign turn product centring centredScore near commitment challenge Admits keyOf spreadOf)
open Glaze.Steer (lay Has u32 i64 k_le FirstIs slice_read rows_spec clone_array)
open Glaze.Ans (q_eq get_set)
open Glaze.Comb (vec_read format_set)

open Glaze.Steer.Tab (cost sum_range_le)
theorem cost_le {r : ℤ} (h0 : 0 ≤ r) (h : r < 64) (u : ℤ) : 0 ≤ cost r (u % 256) ∧ cost r (u % 256) ≤ 63 ^ 2 := by
  have a : 0 ≤ max (r - min (u % 256) (256 - u % 256)) 0 := le_max_right _ _
  have b : max (r - min (u % 256) (256 - u % 256)) 0 ≤ 63 := by omega
  exact ⟨by unfold cost; positivity, pow_le_pow_left₀ a b 2⟩
theorem abs16 (u : I16) : core.num.I16.unsigned_abs u ⦃ a => (a.val : ℤ) = |u.val| ⦄ := by
  have := u.hBounds
  simp only [IScalarTy.numBits] at this
  rw [core.num.I16.unsigned_abs, spec_ok]
  show ((BitVec.ofNat 16 _).toNat : ℤ) = _
  rw [BitVec.toNat_ofNat, Int.abs_eq_natAbs]; omega
theorem range_sixteen (f : ℕ → ℤ) (n : ℕ) : ∑ p ∈ range (16 * n), f p = ∑ i ∈ range 16, ∑ a ∈ range n, f (16 * a + i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_add, ih, ← sum_add_distrib]; exact sum_congr rfl fun i _ => (sum_range_succ _ _).symm

variable (r : U16) (hr : r.val < 64)
include hr
theorem lanes_spec (c1 : Std.Array U16 256#usize) (c0 : Slice U16) (a b : ℕ → ℤ) (l0 : c0.val.length = 256)
    (h1 : ∀ p < 256, ((c1.val[p]!).val : ℤ) = 256 * a p) (h0 : ∀ p < 256, ((c0.val[p]!).val : ℤ) = 256 * b p) :
    steer.near_edges_loop0_loop0 ⟨0#usize, 16#usize⟩ r c1 c0 (Array.repeat 16#usize 0#u16) ⦃ l =>
      ∀ i < 16, ((l.val[i]!).val : ℤ) = ∑ t ∈ range 16, cost r.val ((a (16 * t + i) + b (16 * t + i)) % 256) ⦄ := by
  have cl := cost_le (r := r.val) (by positivity) (by exact_mod_cast hr)
  unfold steer.near_edges_loop0_loop0
  refine index_loop _ (fun n (l : Std.Array U16 16#usize) => ∀ i < 16, ((l.val[i]!).val : ℤ) =
    ∑ t ∈ range n, cost r.val ((a (16 * t + i) + b (16 * t + i)) % 256)) _ _ _ _ (by simp)
    (fun i hi => by rw [Mldsa.Sample.repeat_get (n := 16#usize) _ hi]; rfl) ?_ ?_
  · intro t it it' l ht e h
    have ht : t.val < 16 := ht
    simp only [steer.near_edges_loop0_loop0.body, e, bind_tc_ok]
    unfold steer.near_edges_loop0_loop0_loop0
    refine spec_bind (fill_loop _ (fun i (v : U16) => (v.val : ℤ) = ∑ t ∈ range (t.val + 1), cost r.val ((a (16 * t + i) + b (16 * t + i)) % 256))
      _ _ _ (by simp) (by simp) ?_ ?_) fun l' g => (spec_ok _).2 ⟨_, rfl, fun i hi => g.1 i (Nat.zero_le _) hi⟩
    · intro i it it' x _ hi e _ same
      have hi : i.val < 16 := hi
      simp only [steer.near_edges_loop0_loop0_loop0.body, e, bind_tc_ok, lift]
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step with read_spec c1 i2 (by omega : i2.val < 256) as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      step with slice_read c0 i5 (by omega) as ⟨i6, e6⟩
      have p1 := h1 _ (by omega : 16 * t.val + i.val < 256)
      have p0 := h0 _ (by omega : 16 * t.val + i.val < 256)
      rw [← e1, ← e2, ← e3] at p1; rw [← e4, ← e5, ← e6] at p0
      rw [show i2.val = 16 * t.val + i.val by omega] at p1; rw [show i5.val = 16 * t.val + i.val by omega] at p0
      generalize hu : (a (16 * t.val + i.val) + b (16 * t.val + i.val)) % 256 = u
      have ur : 0 ≤ u ∧ u < 256 := by omega
      have e7 : ((core.num.U16.wrapping_add i3 i6).val : ℤ) = 256 * u := by rw [Glaze.Steer.Tab.add16, p1, p0]; omega
      have e8 : |(UScalar.hcast .I16 (core.num.U16.wrapping_add i3 i6)).val| = 256 * min u (256 - u) := by
        rw [UScalar.hcast_val_eq, e7, Int.bmod]; simp only [IScalarTy.numBits]
        rw [Int.abs_eq_natAbs]; omega
      step as ⟨i8, e9⟩
      have e9' : i8.val = r.val * 256 := by rw [e9, Nat.shiftLeft_eq]; simp only [U16.size, U16.numBits, UScalarTy.numBits]; omega
      step with abs16 _ as ⟨i9, e10⟩
      rw [e8] at e10
      obtain ⟨m, em⟩ : ∃ m : ℕ, (m : ℤ) = max (r.val - min u (256 - u)) 0 := ⟨_, Int.toNat_of_nonneg (le_max_right _ _)⟩
      have m63 : m ≤ 63 := by omega
      have e11 : (UScalar.cast .U32 (core.num.U16.saturating_sub i8 i9)).val = 256 * m := by
        have : (core.num.U16.saturating_sub i8 i9).val = i8.val - i9.val := by
          have := i8.hBounds
          show (BitVec.ofNat 16 _).toNat = _
          rw [BitVec.toNat_ofNat]; simp only [UScalarTy.numBits] at *; omega
        rw [UScalar.cast_val_eq, this]; simp only [UScalarTy.numBits]; omega
      generalize UScalar.cast .U32 (core.num.U16.saturating_sub i8 i9) = w at e11
      have mm : m * m ≤ 63 * 63 := Nat.mul_le_mul m63 m63
      have e12 : (core.num.U32.wrapping_mul w w).val = m * m * 2 ^ 16 := by
        rw [core.num.U32.wrapping_mul_val_eq, e11, show 256 * m * (256 * m) = m * m * 2 ^ 16 by ring]
        simp only [UScalar.size, UScalarTy.numBits]; omega
      step with read_spec x i hi as ⟨i11, e13⟩
      step as ⟨i13, e14⟩
      have e15 : (UScalar.cast .U16 i13).val = m * m := by
        rw [UScalar.cast_val_eq, e14, e12, Nat.shiftRight_eq_div_pow]; simp only [UScalarTy.numBits]; omega
      step as ⟨y, ey⟩
      refine ⟨_, ?_, by rw [ey]⟩
      have old := h i.val hi
      have bd := sum_range_le t.val fun s => cl (a (16 * s + i.val) + b (16 * s + i.val))
      rw [← same i.val (.inr le_rfl), ← e13] at old
      rw [Glaze.Steer.Tab.add16, e15, sum_range_succ, hu, ← old, cost, ← em]
      rw [← old] at bd
      have : (t.val : ℤ) * 63 ^ 2 ≤ 15 * 63 ^ 2 := by omega
      push_cast
      rw [_root_.sq]
      have : (m : ℤ) * m ≤ 63 * 63 := by exact_mod_cast mm
      have : 0 ≤ (m : ℤ) * m := by positivity
      omega
    · intro it it' x e; simp [steer.near_edges_loop0_loop0_loop0.body, e]
  · intro it it' l e h
    simp only [steer.near_edges_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem near_edges_spec (c1 : Slice (Std.Array U16 256#usize)) (c0 : Slice (Std.Array U16 768#usize)) (o : Usize) (ho : o.val ≤ 512)
    (a b : ℕ → ℕ → ℤ) (n : ℕ) (hn : c1.val.length = n ∧ c0.val.length = n ∧ n ≤ 8)
    (h1 : ∀ k < n, ∀ p < 256, (((c1.val[k]!).val[p]!).val : ℤ) = 256 * a k p)
    (h0 : ∀ k < n, ∀ p < 256, (((c0.val[k]!).val[o.val + p]!).val : ℤ) = 256 * b k p) :
    steer.near_edges c1 c0 o r ⦃ s => (s.val : ℤ) = ∑ k ∈ range n, ∑ p ∈ range 256, cost r.val ((a k p + b k p) % 256) ⦄ := by
  have cl := cost_le (r := r.val) (by positivity) (by exact_mod_cast hr)
  let lane (k i : ℕ) := ∑ t ∈ range 16, cost r.val ((a k (16 * t + i) + b k (16 * t + i)) % 256)
  have ll (k i) : 0 ≤ lane k i ∧ lane k i ≤ 2 ^ 16 := by
    have := sum_range_le 16 fun s => cl (a k (16 * s + i) + b k (16 * s + i))
    exact ⟨this.1, this.2.trans (by norm_num)⟩
  unfold steer.near_edges steer.near_edges_loop0
  refine spec_bind (index_loop _ (fun m (w : Std.Array U32 16#usize) => ∀ i < 16, ((w.val[i]!).val : ℤ) = ∑ k ∈ range m, lane k i)
    (fun w => ∀ i < 16, ((w.val[i]!).val : ℤ) = ∑ k ∈ range n, lane k i) _ _ _ (by simp)
    (fun i hi => by rw [Mldsa.Sample.repeat_get (n := 16#usize) _ hi]; rfl) ?_ ?_) fun w hw => ?_
  · intro k it it' w hk e h
    have hk : k.val < n := by simpa [hn.1] using hk
    simp only [steer.near_edges_loop0.body, e, bind_tc_ok]
    step with slice_read c1 k (by omega) as ⟨x1, e1⟩
    step with slice_read c0 k (by omega) as ⟨x0, e0⟩
    step as ⟨i, ei⟩
    have l0 : x0.val.length = 768 := x0.property
    step as ⟨s, es, ls⟩
    have ls : s.val.length = 256 := by simp at ls; omega
    step with lanes_spec r hr x1 s (a k.val) (b k.val) ls (e1 ▸ h1 _ hk) (fun p hp => by
      rw [← h0 _ hk p hp, ← e0, getElem!_pos s.val p (by omega), getElem!_pos x0.val _ (by omega)]
      simp only [es, List.slice, Array.val_to_slice, List.getElem_take, List.getElem_drop]) as ⟨l, hl⟩
    unfold steer.near_edges_loop0_loop1
    refine spec_bind (fill_loop _ (fun i (v : U32) => (v.val : ℤ) = ∑ k ∈ range (k.val + 1), lane k i) _ _ _ (by simp) (by simp) ?_ ?_)
      fun l' g => (spec_ok _).2 ⟨_, rfl, fun i hi => g.1 i (Nat.zero_le _) hi⟩
    · intro i it it' x _ hi e _ same
      have hi : i.val < 16 := hi
      simp only [steer.near_edges_loop0_loop1.body, e, bind_tc_ok, lift]
      step with read_spec x i hi as ⟨i1, e1⟩
      step with read_spec l i hi as ⟨i2, e2⟩
      step as ⟨y, ey⟩
      refine ⟨_, ?_, by rw [ey]⟩
      have old := h i.val hi
      have new := hl i.val hi
      have bd := sum_range_le k.val fun s => ll s i.val
      have := ll k.val i.val
      rw [← same i.val (.inr le_rfl), ← e1] at old
      rw [← e2] at new
      have c : (UScalar.cast .U32 i2).val = i2.val := by scalar_tac
      rw [core.num.U32.wrapping_add_val_eq, c, sum_range_succ, ← old]
      rw [← old] at bd
      change _ = lane _ _ at new
      simp only [UScalar.size, UScalarTy.numBits]
      omega
    · intro it it' x e; simp [steer.near_edges_loop0_loop1.body, e]
  · intro it it' w e h
    simp only [steer.near_edges_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hn.1] using h⟩
  have wl (i) : 0 ≤ ∑ k ∈ range n, lane k i ∧ ∑ k ∈ range n, lane k i ≤ 2 ^ 19 := by
    have := sum_range_le n fun s => ll s i
    omega
  unfold steer.near_edges_loop1
  refine index_loop _ (fun m (s : U32) => (s.val : ℤ) = ∑ i ∈ range m, ∑ k ∈ range n, lane k i) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' s hi e h
    have hi : i.val < 16 := hi
    simp only [steer.near_edges_loop1.body, e, bind_tc_ok, lift]
    step with read_spec w i hi as ⟨i1, e1⟩
    refine ⟨_, rfl, ?_⟩
    have new := hw i.val hi
    have bd := sum_range_le i.val wl
    have := wl i.val
    rw [← e1] at new
    rw [core.num.U32.wrapping_add_val_eq, sum_range_succ, ← h, ← new]
    rw [← h] at bd; rw [← new] at this
    simp only [UScalar.size, UScalarTy.numBits]
    omega
  · intro it it' s e h
    simp only [steer.near_edges_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h.trans ?_⟩
    rw [sum_comm]
    exact sum_congr rfl fun k _ => (range_sixteen (fun p => cost r.val ((a k p + b k p) % 256)) 16).symm

end Refine.GlazeJoined.Steers
