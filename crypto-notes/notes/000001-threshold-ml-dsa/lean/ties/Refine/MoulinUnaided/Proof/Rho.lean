import Refine.MoulinUnaided.Statement.Keying
import Refine.MoulinUnaided.Proof.Scalar
/-! # src/convert.rs: the seed of the matrix -/
noncomputable section
namespace Refine.MoulinUnaided
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Finset

/-- The 32 bytes are the low digits of V in base 256. -/
def DigitsOf (a : Array U8 32#usize) (V : ℕ) : Prop := ∀ j < 32, (a.val[j]!).val = V / 256 ^ j % 256

/-- Digit i of V M + c reads the digits of V up to i alone. -/
theorem low_digit (V M c i : ℕ) : (V % 256 ^ (i + 1) * M + c) / 256 ^ i % 256 = (V * M + c) / 256 ^ i % 256 := by
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, ← pow_succ, Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]
theorem carry_step (V M c i : ℕ) :
    (V % 256 ^ i * M + c) / 256 ^ i + V / 256 ^ i % 256 * M = (V % 256 ^ (i + 1) * M + c) / 256 ^ i := by
  rw [Nat.mod_pow_succ, ← Nat.add_mul_div_left _ _ (by positivity : 0 < 256 ^ i)]
  congr 1; ring
theorem carry_le (V M c i : ℕ) : (V % 256 ^ i * M + c) / 256 ^ i ≤ M + c := by
  have h : 0 < 256 ^ i := by positivity
  refine Nat.div_le_of_le_mul ?_
  have := Nat.mul_le_mul_right M (Nat.mod_lt V h).le
  have := Nat.le_mul_of_pos_left c h
  rw [Nat.mul_add]; omega

theorem times_p_spec {a : Array U8 32#usize} {V : ℕ} (ha : DigitsOf a V) {c : U128} (hc : c.val < Moulin.P) :
    convert.rho_loop0_loop0 ⟨0#usize, 32#usize⟩ a c ⦃ r => DigitsOf r (V * Moulin.P + c.val) ⦄ := by
  unfold convert.rho_loop0_loop0
  refine index_loop _ (fun i (s : Array U8 32#usize × U128) => s.2.val = (V % 256 ^ i * Moulin.P + c.val) / 256 ^ i ∧
    ∀ j < 32, (s.1.val[j]!).val = if j < i then (V * Moulin.P + c.val) / 256 ^ j % 256 else V / 256 ^ j % 256) _ _ _ _
    (by simp) ⟨by simp [Nat.mod_one], fun j hj => by simpa using ha j hj⟩ ?_ ?_
  · rintro i it it' ⟨b, k⟩ lt e ⟨h1, h2⟩
    dsimp only at h1 h2
    replace lt : i.val < 32 := lt
    simp only [convert.rho_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    have hu' : u.val = V / 256 ^ i.val % 256 := by
      rw [hu, ← getElem!_pos b.val i.val (by simpa using lt), h2 i lt, if_neg (lt_irrefl _)]
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind p_spec fun p hp => ?_
    have c1 : (UScalar.cast .U128 u).val = u.val := by scalar_tac
    have c2 : (UScalar.cast .U128 p).val = Moulin.P := by rw [← hp]; scalar_tac
    have ub : u.val < 256 := by scalar_tac
    have pv : Moulin.P = 16476570255361 := rfl
    have kb := carry_le V Moulin.P c.val i.val
    refine spec_bind (U128.mul_spec (by rw [c1, c2, pv]; scalar_tac)) fun x hx => ?_
    rw [c1, c2] at hx
    refine spec_bind (U128.add_spec (by rw [hx, h1, pv] at *; scalar_tac)) fun y hy => ?_
    rw [hx, h1, hu', carry_step] at hy
    refine spec_bind (Array.update_spec _ i _ (by simpa using lt)) fun b' hb' => ?_
    refine spec_bind (U128.ShiftRight_IScalar_spec y 8#i32 (by decide) (by decide)) fun z hz => ?_
    refine (spec_ok _).2 ⟨(b', z), rfl, ?_, fun j hj => ?_⟩
    · rw [hz.1, hy, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_succ 256]; rfl
    · dsimp only
      rw [hb', Array.set_val_eq, getElem!_pos _ j (by simpa using hj), List.getElem_set]
      by_cases ej : i.val = j
      · subst ej
        rw [if_pos rfl, if_pos (Nat.lt_succ_self _), UScalar.cast_val_eq, hy, ← low_digit]; rfl
      · rw [if_neg ej, ← getElem!_pos b.val j (by simpa using hj), h2 j hj]
        by_cases l : j < i.val
        · rw [if_pos l, if_pos (by omega)]
        · rw [if_neg l, if_neg (by omega)]
  · rintro it it' ⟨b, k⟩ e ⟨-, h2⟩
    simp only [convert.rho_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨b, rfl, fun j hj => (h2 j hj).trans (if_pos hj)⟩

theorem rho_spec {s : Slice U64} {sd : LateSeed} (h : Below P s.val sd) :
    convert.rho s ⦃ r => Rust.fixed 32 r.val = sd.rho ⦄ := by
  let digit (j : ℕ) : ℕ := if h : j < 12 then (sd ⟨j, h⟩).val else 0
  let V (d : ℕ) : ℕ := ∑ j ∈ range (10 - d), digit (d + j) * Moulin.P ^ j
  unfold convert.rho convert.rho_loop0
  refine loop.spec_decr_nat (fun x => x.2.val) (fun x => x.2.val ≤ 10 ∧ DigitsOf x.1 (V x.2.val)) _ _ _ ?_
    ⟨le_rfl, fun j hj => ?_⟩
  · rintro ⟨b, d⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    simp only [convert.rho_loop0.body]
    split
    · rename_i pos
      replace pos : 0 < d.val := by scalar_tac
      refine spec_bind (Usize.sub_spec (by simp; omega)) fun d1 hd => ?_
      replace hd : d1.val = d.val - 1 := by simpa using hd.1
      refine spec_bind (h.upto.slice_index (i := d1) (by omega)) fun f hf => ?_
      simp only [fp_value, Std.lift, bind_tc_ok]
      have c1 : (UScalar.cast .U128 f).val = f.val := by scalar_tac
      refine spec_bind (times_p_spec h2 (c1 ▸ hf.lt)) fun b' hb' => (spec_ok _).2 ⟨⟨by dsimp only; omega, ?_⟩, by dsimp only; omega⟩
      have : V d1.val = V d.val * Moulin.P + f.val := by
        simp only [V]
        rw [show 10 - d1.val = 10 - d.val + 1 by omega, sum_range_succ', sum_mul, pow_zero, mul_one, add_zero, hf]
        congr 1
        · exact sum_congr rfl fun j _ => by rw [show d1.val + (j + 1) = d.val + j by omega, pow_succ, mul_assoc]
        · exact dif_pos _
      rw [this, ← c1]; exact hb'
    · rename_i neg
      have d0 : d.val = 0 := by scalar_tac
      refine (spec_ok _).2 (funext fun i => Fin.ext ?_)
      have lt : i.val < b.val.length := by simp
      rw [Rust.fixed, fix, bytes_getD lt, ← getElem!_pos b.val i.val lt, h2 i i.isLt, d0]
      simp only [V, LateSeed.rho, Fin.ofNat, Nat.sub_zero, zero_add, sum_range]
      congr 2
  · show _ = V 10 / _ % _
    rw [show V 10 = 0 from rfl, getElem!_pos _ j (by simpa using hj), Nat.zero_div]
    simp only [Array.repeat_val, List.getElem_replicate]; rfl
end Refine.MoulinUnaided
