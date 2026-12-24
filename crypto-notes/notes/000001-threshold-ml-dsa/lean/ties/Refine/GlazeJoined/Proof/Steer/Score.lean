import Refine.GlazeJoined.Proof.Steer.Hints
import Refine.GlazeJoined.Proof.Steer.Moves
/-! # The score of a choice, row by row -/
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

open Glaze.Steer.Tab (sum_range_le)
variable {T : steer.Table} {S : Key} {Φ : File} {n : ℕ} {lo : ℕ → ℕ → ℤ} {L : List ℕ}
/-- The moves stand at the places L, toward the nearer edge. -/
def MovesAre (v : List (Usize × I16)) (lo : ℕ → ℕ → ℤ) (L : List ℕ) : Prop := v.length = 10 ∧
  ∀ n < 10, (v[n]!).1.val = L[n]! ∧ (v[n]!).2.val = -8184 * if 0 ≤ lo (L[n]! / 256) (L[n]! % 256) then 1 else -1
theorem row_spec (moves : Slice (Usize × I16)) (hm : MovesAre moves.val lo L) (hL : L.Nodup ∧ L.length = 10) (hl : ∀ k i, |lo k i| ≤ 261888) (ch r : Usize)
    (row : Std.Array I16 256#usize) (hr : ∀ i < 256, (row.val[i]!).val = lo r.val i / 64) :
    steer.score_loop0_loop0 ⟨0#usize, moves.len⟩ moves ch r row ⦃ y => ∀ i < 256, (y.val[i]!).val = lo r.val i / 64 - 8184 * moveTo lo L ch.val 10 r.val i ⦄ := by
  unfold steer.score_loop0_loop0
  refine index_loop _ (fun m (y : Std.Array I16 256#usize) => ∀ i < 256, (y.val[i]!).val = lo r.val i / 64 - 8184 * moveTo lo L ch.val m r.val i) _ _ _ _
    (by simp) (fun i hi => by rw [hr i hi, moveTo, if_neg (by simp)]; simp) ?_ ?_
  · intro m it it' y hn e h
    have hn : m.val < 10 := by simpa [hm.1] using hn
    obtain ⟨m1, m2⟩ := hm.2 _ hn
    simp only [steer.score_loop0_loop0.body, e, bind_tc_ok, lift, moveTo_succ]
    step with slice_read moves m (hm.1 ▸ hn) as ⟨p, d, ep⟩
    rw [← ep] at m1 m2
    dsimp only at m1 m2
    step as ⟨i1, e1⟩
    split
    · rename_i c
      have c : L[m.val]! / 256 = r.val := by rw [← m1, ← e1, c]
      step with bit_spec ch m (by omega) as ⟨i2, e2⟩
      split
      · rename_i b
        step with slice_read moves m (hm.1 ▸ hn) as ⟨p', d', ep'⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ep.trans ep'.symm)
        step with slice_read moves m (hm.1 ▸ hn) as ⟨p', d', ep'⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ep.trans ep'.symm)
        step as ⟨i6, e6⟩
        step with read_spec y i6 (by omega : i6.val < 256) as ⟨i7, e7⟩
        have pl : place L[m.val]! = (r.val, i6.val) := by rw [place, c, e6, m1]
        have g := h i6.val (by omega)
        have b := abs_le.1 (hl r.val i6.val)
        rw [moveTo_fresh lo L _ hL.1 (by omega) pl, ← e7] at g
        rw [c, ← m1, ← e6] at m2
        have : -8184 ≤ d.val ∧ d.val ≤ 8184 := by rw [m2]; split <;> omega
        step as ⟨i8, e8⟩
        step as ⟨a, ea⟩
        refine ⟨_, rfl, fun i hi => ?_⟩
        rw [ea, set_get _ _ _ _ (by omega : i6.val < 256)]
        by_cases z : i = i6.val
        · rw [if_pos z, z, if_pos ⟨e2.1 ‹_›, pl⟩, e8, g, m2]; ring
        · rw [if_neg z, if_neg fun w => z (Prod.mk.inj (pl.symm.trans w.2)).2.symm]; exact h i hi
      · rename_i b
        exact (spec_ok _).2 ⟨_, rfl, fun i hi => by rw [if_neg fun w => b (e2.2 w.1)]; exact h i hi⟩
    · rename_i c
      exact (spec_ok _).2 ⟨_, rfl, fun i hi => by
        rw [if_neg fun w => c (UScalar.eq_of_val_eq (by rw [e1, m1]; exact (Prod.mk.inj w.2).1))]; exact h i hi⟩
  · intro it it' y e h
    simp only [steer.score_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hm.1] using h⟩
variable (S lo L) in
def rowCost (ch : ℕ) (a : R) (k : ℕ) : ℤ := ∑ i ∈ range 256,
  cost (S.dev * 24 / 10 / 64) (lo k i / 64 - 8184 * moveTo lo L ch 10 k i + (intProduct (cutLow S.t0[k]!) a)[i]!)
theorem hints_eq (h : near S lo 10 = L.map place) (hl : L.length = 10) (ch a) : hints S lo ch a = ∑ k ∈ range S.P.k, rowCost S lo L ch a k := by
  rw [hints, move_eq lo L ch h hl]; rfl
theorem rowCost_le (h : Frame T S Φ n) (ch a k) : 0 ≤ rowCost S lo L ch a k ∧ rowCost S lo L ch a k ≤ 2 ^ 31 := by
  obtain ⟨-, -, r1, r2, r3⟩ := h.reach
  have := sum_range_le 256 fun i => cost_range (r1 ▸ r2) (r1 ▸ r3) (lo k i / 64 - 8184 * moveTo lo L ch 10 k i + (intProduct (cutLow S.t0[k]!) a)[i]!)
  exact ⟨this.1, this.2.trans (by norm_num)⟩
theorem score_spec (h : TableIs T S Φ n) (low : Slice (Std.Array I16 256#usize)) (hw : Has (·.val) low.val S.P.k fun k i => lo k i / 64)
    (moves : Slice (Usize × I16)) (hm : MovesAre moves.val lo L) (hL : L.Nodup ∧ L.length = 10) (hl : ∀ k i, |lo k i| ≤ 261888) (ch : Usize)
    (b : steer.Ball) (a : R) (hb : BallIs b fun p => a[p]!) (bound : U64) : steer.score T low moves ch b bound ⦃ s =>
      (s.val < bound.val ↔ ∑ k ∈ range S.P.k, rowCost S lo L ch.val a k < bound.val) ∧
      (s.val < bound.val → (s.val : ℤ) = ∑ k ∈ range S.P.k, rowCost S lo L ch.val a k) ⦄ := by
  obtain ⟨h, ht⟩ := h
  have k8 := h.k.2
  obtain ⟨-, -, r1, r2, r3⟩ := h.reach
  have rl := rowCost_le (lo := lo) (L := L) h ch.val a
  unfold steer.score steer.score_loop0
  refine loop.spec_decr_nat (fun s => S.P.k - s.2.val) (fun s => s.2.val ≤ S.P.k ∧ (s.1.val : ℤ) = ∑ k ∈ range s.2.val, rowCost S lo L ch.val a k) _ _ _ ?_
    ⟨Nat.zero_le _, rfl⟩
  rintro ⟨s, r⟩ ⟨a1, a2⟩
  dsimp only at a1 a2 ⊢
  have ll : low.len.val = S.P.k := by simpa using hw.1
  simp only [steer.score_loop0.body, lift]
  split
  swap
  · rename_i c
    have c : r.val = S.P.k := by have : ¬ r.val < low.len.val := c; omega
    rw [c] at a2
    exact (spec_ok _).2 (by omega)
  rename_i c
  have c : r.val < S.P.k := ll ▸ c
  split
  swap
  · rename_i d
    have d : ¬ s.val < bound.val := d
    have := sum_le_sum_of_subset_of_nonneg (f := rowCost S lo L ch.val a) (range_subset_range.2 a1) fun i _ _ => (rl i).1
    exact (spec_ok _).2 (by omega)
  step with slice_read low r (hw.1 ▸ c) as ⟨row, er⟩
  step with row_spec moves hm hL hl ch r row (er ▸ hw.2 _ c) as ⟨y, hy⟩
  have H := fun o ho => hints_spec y.to_slice (fun i => lo r.val i / 64 - 8184 * moveTo lo L ch.val 10 r.val i) ⟨by simp, fun i hi => ⟨by rw [to_slice_val]; exact hy i hi, by
    have := abs_le.1 (hl r.val i)
    rw [abs_le, moveTo]; split_ifs <;> omega⟩⟩ _ _ (ht.2 _ c) b a hb o ho T.reach.2 r2 r3
  rw [r1] at H
  generalize T.reach = rr at H ⊢
  obtain ⟨_, rr⟩ := rr
  step with vec_read T.t0 r (ht.1 ▸ c) as ⟨t, et⟩
  subst et
  step with H 0#usize (by decide) as ⟨i3, e3⟩
  have bd := sum_range_le r.val rl
  have b3 : i3.val < 2 ^ 32 := i3.hBounds
  have c3 : (UScalar.cast .U64 i3).val = i3.val := by rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; omega
  step as ⟨s1, e1⟩
  step with vec_read T.t0 r (ht.1 ▸ c) as ⟨t, et⟩
  subst et
  step with H 128#usize (by decide) as ⟨i5, e5⟩
  have b5 : i5.val < 2 ^ 32 := i5.hBounds
  have c5 : (UScalar.cast .U64 i5).val = i5.val := by rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; omega
  step as ⟨s2, e2⟩
  step as ⟨r', e4⟩
  refine ⟨by omega, ?_, by omega⟩
  rw [e4, sum_range_succ, ← a2, rowCost, sum_range_add _ 128 128, e2, e1, c3, c5]
  push_cast
  rw [e3, e5, add_assoc]
  simp only [show (0#usize : Usize).val = 0 from rfl, show (128#usize : Usize).val = 128 from rfl, Nat.zero_add]

end Refine.GlazeJoined.Steers
