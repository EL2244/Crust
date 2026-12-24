import Refine.NunatakCores.Proof.Layout.Runs.Shape
import Refine.SeedEngine.Proof.Plan.Calls
/-! # Pieces of masks -/
noncomputable section
namespace Refine.NunatakCores.Proof.Lay
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Family Form Factors Kind)
open Refine.SeedEngine.Batch (Ring listed)
open Refine.SeedEngine.Batch.Build (word word_val set_val word_eq set_eq word_of_val)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Fresh Piece Masks Ties Slot Layout)
open Build
open Refine.SeedEngine.Batch.Build (vec)

theorem zeros_spec (W : Words64) (x : Usize) : core.num.Usize.trailing_zeros x ⦃ r => r.val = twos x.val ⦄ := by
  have h : twos x.val ≤ 64 := List.findIdx_le_length.trans (by simp)
  have e : System.Platform.numBits = 64 := W
  simp only [core.num.Usize.trailing_zeros, spec_ok, e]
  exact u32_mk_val _ (by unfold twos at h; omega)
def widths : List ℕ := [288, 180, 126, 72, 144, 18, 27, 9]
theorem widths_small : ∀ w ∈ widths, twos w ≤ 5 ∧ 9 ≤ w / 2 ^ twos w ∧ w / 2 ^ twos w ≤ 63 := by decide +kernel
theorem clog_le {x : ℕ} (h : x ≤ 63) : Nat.clog 2 x ≤ 6 := (Nat.clog_le_iff_le_pow (by norm_num)).2 (by omega)

theorem piece_sized {owner width count c c' x} (hw : width ∈ widths) (e : piece owner width count c = ok (x, c')) : Sized' x := by
  obtain ⟨h1, h2, h3⟩ := widths_small _ hw
  obtain ⟨random, c1, e1, e⟩ := run_bind_ok e
  obtain ⟨inputs, c2, e2, e⟩ := run_bind_ok e
  obtain ⟨rfl, rfl⟩ := pure_ok e
  have a := times_length e1
  have b := times_length e2
  have := clog_le h3
  have o : (word32 (width / 2 ^ twos width)).val = width / 2 ^ twos width := set_val (by omega)
  simp only [Sized', o]
  rw [vec_val (by omega), vec_val (by omega)]
  omega

theorem piece_runs (W : Words64) {owner width count : Usize} {c c' x} (hw : width.val ∈ widths)
    (e : piece owner.val width.val count.val c = ok (x, c')) : layout.Piece.new c owner width count ⦃ y d => y = x ∧ d = c' ⦄ := by
  obtain ⟨h1, h2, h3⟩ := widths_small _ hw
  obtain ⟨random, c1, e1, e⟩ := run_bind_ok e
  obtain ⟨inputs, c2, e2, e⟩ := run_bind_ok e
  obtain ⟨rfl, rfl⟩ := pure_ok e
  have hc := clog_le h3
  have M : Usize.max = 2 ^ 64 - 1 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, W]
  have N : System.Platform.numBits = 64 := W
  unfold layout.Piece.new
  step with zeros_spec W as ⟨a, ha⟩
  step as ⟨i, hi⟩
  have hi' : i.val = width.val / 2 ^ twos width.val := by rw [hi, ha, Nat.shiftRight_eq_div_pow]
  step as ⟨odd, ho⟩
  have ho' : odd.val = width.val / 2 ^ twos width.val := by rw [ho, UScalar.cast_val_eq, hi']; exact Nat.mod_eq_of_lt (by simp; omega)
  have l0 : layout.Piece.new_loop0 ⟨0#u32, a⟩ c owner count (alloc.vec.Vec.new _) ⦃ d v => d = c1 ∧ v.val = random ⦄ := by
    unfold layout.Piece.new_loop0
    refine sim_mapM steps32 _ _ _ _ _ e1 (fun pre c s => ∃ v, s = (c, v) ∧ v.val = pre) (by simp [ha]) ⟨_, rfl, rfl⟩ ?_ ?_
    · rintro i it it' _ _ hk c y d - n ⟨v, rfl, rfl⟩ e
      obtain ⟨x, e1, rfl⟩ := call_ok e
      simp only [own, word_of_val] at e1
      simp only [layout.Piece.new_loop0.body, n, bind_tc_ok, e1]
      simp at hk
      step*
    · rintro it it' _ n ⟨v, rfl, rfl⟩
      simp [layout.Piece.new_loop0.body, n]
  step with l0 as ⟨d1, v1, hd1, hv1⟩
  step as ⟨j, hj⟩
  have hj' : j.val = width.val / 2 ^ twos width.val := by rw [hj, wide_cast W, ho']
  have hp : (if j.val ≤ 1 then 1 else 2 ^ ((j.val - 1).log2 + 1)) = 2 ^ Nat.clog 2 (width.val / 2 ^ twos width.val) := by
    rw [if_neg (by omega), ← clog_eq (by omega), hj']
  have hq : 2 ^ Nat.clog 2 (width.val / 2 ^ twos width.val) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hc
  step with core.num.Usize.next_power_of_two_spec as ⟨k, hk⟩
  step with zeros_pow W k _ (by omega) (hk.trans hp) as ⟨b, hb⟩
  have l1 : layout.Piece.new_loop1 ⟨0#u32, b⟩ d1 owner count (alloc.vec.Vec.new _) ⦃ d v => d = c2 ∧ v.val = inputs ⦄ := by
    unfold layout.Piece.new_loop1
    subst hd1
    refine sim_mapM steps32 _ _ _ _ _ e2 (fun pre c s => ∃ v, s = (c, v) ∧ v.val = pre) (by simp [hb]) ⟨_, rfl, rfl⟩ ?_ ?_
    · rintro i it it' _ _ hk c y d - n ⟨v, rfl, rfl⟩ e
      obtain ⟨x, e1, rfl⟩ := call_ok e
      simp only [word_of_val] at e1
      simp only [layout.Piece.new_loop1.body, n, bind_tc_ok, e1]
      simp at hk
      step*
    · rintro it it' _ n ⟨v, rfl, rfl⟩
      simp [layout.Piece.new_loop1.body, n]
  step with l1 as ⟨d2, v2, hd2, hv2⟩
  exact ⟨by rw [vec_eq' hv1, vec_eq' hv2, ← ho', set_of_val], hd2⟩

/-- The wires with their weights as numbers. -/
def weights (v : List (Wire × U32)) : List (Wire × ℕ) := v.map fun x => (x.1, x.2.val)
theorem weighed_scale (x : Piece) (a : ℕ) : weighed x a = (weighed x 1).map fun y => (y.1, a * y.2) := by
  simp [weighed, List.mapIdx_eq_zipIdx_map, Function.comp_def]
theorem weighed_small {x : Piece} (h : Sized' x) : (weighed x 1).length ≤ 11 ∧ ∀ y ∈ weighed x 1, y.2 < 2 ^ 12 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have := clog_le h2
  refine ⟨by simp [weighed]; omega, fun y hy => ?_⟩
  rcases List.mem_append.1 hy with hy | hy <;> obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hy <;> dsimp only
  · have : 2 ^ i ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
    generalize 2 ^ i = t at *
    split <;> omega
  · have : 2 ^ i ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.mul_le_mul h2 this
    omega
theorem weighed_runs {x : Piece} (h : Sized' x) : layout.Piece.weighed x ⦃ v => weights v.val = weighed x 1 ⦄ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hc := clog_le h2
  unfold layout.Piece.weighed
  have l0 : layout.Piece.weighed_loop0 ⟨0#usize, x.inputs.len⟩ x.inputs x.odd (alloc.vec.Vec.new _) x.inputs.len ⦃ v => weights v.val =
      x.inputs.val.mapIdx fun i w => (w, 1 * if i + 1 < x.inputs.val.length then 2 ^ i else x.odd.val - 2 ^ i) ⦄ := by
    unfold layout.Piece.weighed_loop0
    refine index_loop _ (fun k (v : alloc.vec.Vec (Wire × U32)) => weights v.val = (x.inputs.val.mapIdx fun i w =>
      (w, 1 * if i + 1 < x.inputs.val.length then 2 ^ i else x.odd.val - 2 ^ i)).take k) _ _ _ _ (by simp) (by simp [weights]) ?_ ?_
    · intro i it it' v hi n hv
      have hl : v.val.length = i.val := by simpa [weights] using (congrArg List.length hv).trans (by simp; scalar_tac)
      have hi' : i.val < x.inputs.val.length := by scalar_tac
      have p5 : 2 ^ i.val ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have lt : 2 ^ i.val < x.odd.val := (Nat.lt_clog_iff_pow_lt (by norm_num)).1 (by omega)
      have sh (y : U32) (e : y.val = 1 <<< i.val % U32.size) : y.val = 2 ^ i.val := by
        rw [e, Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)
      simp only [layout.Piece.weighed_loop0.body, n, bind_tc_ok]
      rw [List.take_succ_eq_append_getElem (by simpa using hi'), ← hv]
      step as ⟨w, hw⟩
      step as ⟨j, hj⟩
      split
      · step as ⟨y, hy⟩
        step as ⟨v', hv'⟩
        simp [weights, hv', hw, sh y hy, show i.val + 1 < x.inputs.val.length by scalar_tac]
      · step as ⟨y, hy⟩
        have := sh y hy
        step as ⟨z, hz⟩
        step as ⟨v', hv'⟩
        simp [weights, hv', hw, hz, this, show ¬ i.val + 1 < x.inputs.val.length by scalar_tac]
    · intro it it' v n hv
      simp only [layout.Piece.weighed_loop0.body, n, bind_tc_ok]
      exact ⟨_, rfl, by rw [hv, List.take_of_length_le (by simp)]⟩
  step with l0 as ⟨v0, hv0⟩
  unfold layout.Piece.weighed_loop1
  have hl0 : v0.val.length = x.inputs.val.length := by simpa [weights] using congrArg List.length hv0
  refine index_loop _ (fun k (v : alloc.vec.Vec (Wire × U32)) => weights v.val = weights v0.val ++ (x.random.val.mapIdx fun i w =>
    (w, 1 * (x.odd.val * 2 ^ i))).take k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' v hi n hv
    have hi' : i.val < x.random.val.length := by scalar_tac
    have hl : v.val.length = v0.val.length + i.val := by simpa [weights] using (congrArg List.length hv).trans (by simp [weights]; omega)
    have p5 : 2 ^ i.val ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.mul_le_mul h2 p5
    simp only [layout.Piece.weighed_loop1.body, n, bind_tc_ok]
    rw [List.take_succ_eq_append_getElem (by simpa using hi'), ← List.append_assoc, ← hv]
    step as ⟨w, hw⟩
    step as ⟨y, hy⟩
    have : y.val = x.odd.val * 2 ^ i.val := by
      rw [hy, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)
    step as ⟨v', hv'⟩
    simp [weights, hv', hw, this]
  · intro it it' v n hv
    simp only [layout.Piece.weighed_loop1.body, n, bind_tc_ok]
    exact ⟨_, rfl, by rw [hv, hv0]; simp [weighed]⟩

end Refine.NunatakCores.Proof.Lay
