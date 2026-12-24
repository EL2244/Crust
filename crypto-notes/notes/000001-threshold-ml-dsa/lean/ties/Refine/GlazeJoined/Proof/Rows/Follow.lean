import Refine.GlazeJoined.Proof.Base.RowSizes
import Refine.Glaze.Proof.Parts.Derive
import Refine.Glaze.Proof.Rotation.Loops
/-! # rows::follows computes the numbers of a row -/
noncomputable section
namespace Refine.GlazeJoined.RowsProof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical ControlFlow
open Glaze (rounded roundedUp ln2 ln2Wide units pairs cast_up cast_down bmod128 tdiv_nonneg_le rounded_nonneg rounded_le abs_mul_le)

def turn (t : ℤ) : ℤ × ℤ → ℕ → ℤ × ℤ := fun (s, p) i => (if i % 2 = 1 then s + p / i else s - p / i, rounded (p * t) 120)
def logs (t : ℤ) (n : ℕ) : ℤ × ℤ := (List.range' 1 n).foldl (turn t) (0, t)
theorem logs_succ (t : ℤ) (n : ℕ) : logs t (n + 1) = turn t (logs t n) (n + 1) := by
  rw [logs, List.range'_concat, List.foldl_append]; simp [logs, add_comm]
theorem fine_val : rows.FINE.val = 120 := by simp [rows.FINE]
theorem shl (x : I128) (y : U32) (n : ℕ) (e : y.val = n) (hy : n < 128) (h : |x.val * 2 ^ n| < 2 ^ 127) : x <<< y ⦃ z => z.val = x.val * 2 ^ n ⦄ := by
  step as ⟨z, ez⟩
  rw [ez, e, Glaze.shl_eq]; exact bmod128 h
theorem shl' (x : I128) (y : I32) (n : ℕ) (e : y.val = n) (hy : n < 128) (h : |x.val * 2 ^ n| < 2 ^ 127) : x <<< y ⦃ z => z.val = x.val * 2 ^ n ⦄ := by
  step as ⟨z, ez⟩
  rw [ez, e, Int.toNat_natCast, Glaze.shl_eq]; exact bmod128 h
theorem shr (x : I128) (y : U32) (n : ℕ) (e : y.val = n) (hy : n < 128) : x >>> y ⦃ z => z.val = x.val / 2 ^ n ⦄ := by
  step as ⟨z, ez⟩
  rw [ez, e, Scalar.shr_eq]
theorem down_spec (x : I128) (s : U32) (n : ℕ) (e : s.val = n) (hn : 1 ≤ n ∧ n ≤ 100) (h : |x.val| < 2 ^ 126) : rows.down x s ⦃ r => r.val = roundedUp x.val n ⦄ := by
  have := abs_lt.1 h
  have p : (2 : ℤ) ^ (n - 1) ≤ 2 ^ 99 := pow_le_pow_right₀ (by norm_num) (by omega)
  have p0 : (0 : ℤ) < 2 ^ (n - 1) := by positivity
  unfold rows.down
  step as ⟨i, ei⟩
  step with shl 1#i128 i (n - 1) (by omega) (by omega) (by rw [abs_lt]; simp only [IScalar.ofInt_val_eq]; omega) as ⟨j, ej⟩
  simp only [IScalar.ofInt_val_eq, one_mul] at ej
  step as ⟨k, ek⟩
  step with shr k s n e (by omega) as ⟨r, er⟩
  rw [er, ek, ej, roundedUp]

theorem log_spec (t : I128) (h : 0 ≤ t.val ∧ t.val ≤ 2 ^ 111) : rows.log_one_plus t ⦃ r => r.val = (logs t.val 16).1 ⦄ := by
  unfold rows.log_one_plus rows.log_one_plus_loop
  refine Glaze.Rotation.loop128 (σ := I128 × I128) _ (fun k x => (x.1.val, x.2.val) = logs t.val (k - 1) ∧ |x.1.val| ≤ k * 2 ^ 111 ∧ 0 ≤ x.2.val ∧ x.2.val ≤ 2 ^ 111)
    _ _ _ 1 17 _ rfl rfl (by omega) ⟨rfl, by simp, h⟩ ?_ ?_
  · rintro i k it it' ⟨s, p⟩ ei k1 k2 e ⟨h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4
    have h2 := abs_le.1 h2
    obtain ⟨q0, q1, q2⟩ := tdiv_nonneg_le (x := p.val) (y := i.val) (B := 2 ^ 111) h3 (by omega) (by nlinarith)
    have m : |rounded (p.val * t.val) 120| ≤ 2 ^ 102 := rounded_le (by norm_num)
      ((abs_mul_le (A := 2 ^ 111) (B := 2 ^ 111) (abs_le.2 ⟨by omega, h4⟩) (abs_le.2 ⟨by omega, h.2⟩)).trans (by norm_num))
    have m0 := rounded_nonneg 120 (mul_nonneg h3 h.1)
    have step' : ∀ d : I128, d.val = (if k % 2 = 1 then p.val / k else -(p.val / k)) →
        (do let s1 ← s + d; let p1 ← glaze.fixed.mul_shift p t rows.FINE; ok (cont (it', s1, p1)) : Result (ControlFlow _ I128)) ⦃ r =>
          ∃ x : I128 × I128, r = cont (it', x) ∧ (x.1.val, x.2.val) = logs t.val (k + 1 - 1) ∧ |x.1.val| ≤ ((k + 1 : ℕ) : ℤ) * 2 ^ 111 ∧ 0 ≤ x.2.val ∧ x.2.val ≤ 2 ^ 111 ⦄ := by
      intro d ed
      rw [ei] at q0 q1 q2
      have : -2 ^ 111 ≤ d.val ∧ d.val ≤ 2 ^ 111 := by rw [ed]; split_ifs <;> omega
      step as ⟨s1, es⟩
      step with Glaze.mul_shift_spec p t rows.FINE (by rw [fine_val]; omega) (by rw [fine_val]; omega) (by rw [fine_val]; exact m.trans_lt (by norm_num)) as ⟨p1, ep⟩
      rw [fine_val] at ep
      have m := abs_le.1 m
      refine ⟨(s1, p1), rfl, ?_, by push_cast; rw [abs_le]; constructor <;> omega, by simp only; omega, by simp only; omega⟩
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel] at h1 ⊢
      rw [logs_succ, ← h1, turn]
      simp only [es, ep, ed]
      split_ifs <;> simp [sub_eq_add_neg]
    simp only [rows.log_one_plus_loop.body, e, bind_tc_ok]
    step as ⟨r, er⟩
    have er : r.val = k % 2 := by rw [er, ei]; exact Int.tmod_eq_emod_of_nonneg (by omega)
    split_ifs with c
    · have c : k % 2 = 1 := by have := congrArg IScalar.val c; simp only [IScalar.ofInt_val_eq] at this; omega
      step as ⟨d, ed⟩
      exact step' d (by rw [if_pos c, ed, q2, ei])
    · have c : ¬ k % 2 = 1 := fun q => c (IScalar.eq_of_val_eq (by simp only [IScalar.ofInt_val_eq]; omega))
      simp only [bind_assoc_eq]
      step as ⟨d0, e0⟩
      step as ⟨d, ed⟩
      exact step' d (by rw [if_neg c, ed, e0, q2, ei])
  · rintro it it' ⟨s, p⟩ e ⟨h1, -⟩
    simp only [rows.log_one_plus_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, congrArg Prod.fst h1⟩

/-- Bounds on the values that the program forms. -/
def Fit (B m1 D0 : ℤ) : Prop := let f := follow B m1 D0; let g := (logs f.t 16).1
  (100 ≤ B ∧ B ≤ 2 ^ 14 ∧ 0 ≤ m1 ∧ m1 ≤ 2 ^ 9 ∧ 0 ≤ D0 ∧ D0 ≤ 2 ^ 9) ∧ (1 ≤ f.m0 ∧ f.m0 ≤ 2 ^ 7 ∧ 0 ≤ f.scale ∧ f.scale ≤ 2 ^ 85) ∧
  (0 ≤ f.inverse ∧ f.inverse ≤ 2 ^ 108 ∧ 0 ≤ f.b ∧ f.b ≤ 2 ^ 16 ∧ 0 ≤ f.t ∧ f.t ≤ 2 ^ 111) ∧ (2 ^ 120 ≤ f.root ∧ f.root ≤ 2 ^ 121) ∧
  (2 ^ 120 * D0 ^ 2 / 10 ^ 8 ≤ f.square ∧ f.square ≤ 2 ^ 115) ∧ (0 ≤ g ∧ g ≤ 2 ^ 111 ∧ 0 ≤ f.Ct ∧ f.Ct ≤ 2 ^ 118) ∧
  |rounded (f.scale * f.root) 120| < 2 ^ 100
instance (B m1 D0 : ℤ) : Decidable (Fit B m1 D0) := by unfold Fit; infer_instance
theorem fit_all : ∀ y ∈ allRows, Fit y.1[11]! y.1[12]! y.1[13]! ∧ (0 : ℤ) ≤ y.1[15]! ∧ y.1[15]! ≤ 2 ^ 13 := by decide +kernel
theorem fit {r} (h : IsRow r) : Fit r.b5.val r.m1.val r.d0.val ∧ 0 ≤ r.core.level.val ∧ r.core.level.val ≤ 2 ^ 13 := by
  have g := fit_all _ h.1
  obtain ⟨a, b, e⟩ : ∃ a b, ints r.core.widths.val = [a, b] := List.length_eq_two.1 (by simp [ints])
  simpa only [columns, e, List.cons_append, List.nil_append, List.getElem!_cons_zero, List.getElem!_cons_succ] using g
theorem far_spec (a w : I64) (h : 0 ≤ a.val ∧ 0 ≤ w.val ∧ a.val + w.val < 2 ^ 43) :
    glaze.comb.far a w ⦃ x => x.val = ((a.val + w.val / 2).toNat + Moulin.P / 2) % Moulin.P ⦄ := by
  have : Moulin.P < 2 ^ 44 ∧ 0 < Moulin.P := by decide
  unfold glaze.comb.far
  step as ⟨a', ea⟩
  have ea' : a'.val = w.val / 2 := by rw [ea]; exact Int.tdiv_eq_ediv_of_nonneg h.2.1
  step as ⟨b, eb⟩
  step as ⟨c, ec⟩
  have ec' : (c.val : ℤ) = b.val := by
    rw [ec, IScalar.hcast_val_eq]; simp only [UScalarTy.numBits]; omega
  step as ⟨p, ep⟩
  step as ⟨x, ex⟩
  step as ⟨e, ee⟩
  step as ⟨p', ep'⟩
  step as ⟨y, ey⟩
  rw [ey, ee, ex, ep, ep', ← ea', ← eb, ← ec', Int.toNat_natCast]
theorem root_eq (x : I128) (h : 0 ≤ x.val ∧ x.val < 2 ^ 122) (hi : I128) (e : hi.val = x.val / 2 ^ 8) (lo : U128)
    (el : lo.val = ((IScalar.hcast .U128 x).val <<< 120) % U128.size) :
    (((IScalar.hcast .U128 hi).val * 2 ^ 128 + lo.val : ℕ) : ℤ) = x.val * 2 ^ 120 := by
  have a : ((IScalar.hcast .U128 hi).val : ℤ) = hi.val := by rw [IScalar.hcast_val_eq]; simp only [UScalarTy.numBits]; omega
  have b : ((IScalar.hcast .U128 x).val : ℤ) = x.val := by rw [IScalar.hcast_val_eq]; simp only [UScalarTy.numBits]; omega
  rw [el, Nat.shiftLeft_eq, show U128.size = 2 ^ 128 by simp [U128.size, U128.numBits]]
  push_cast
  omega

end Refine.GlazeJoined.RowsProof
