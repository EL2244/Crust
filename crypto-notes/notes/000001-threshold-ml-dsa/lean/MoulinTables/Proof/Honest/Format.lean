import MoulinTables.Statement.Honest
import MoulinCores.Proof.Honest.Format
import Moulin.Proof.Lift
import Common.Tools.RingRot

/-! # The digits of the commitment, and the format of a signature -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly Function Classical
open Finset hiding image
open MoulinCores (Chal commitment Valid signature)
open Moulin (Digits phase bucket offsetBy column)

namespace Honest
theorem sum_cast (i : Fin (6 * 256)) (d : List (Vec 6 Fq)) : d.sum i = (((d.map fun x => (x i).val).sum : ℕ) : Fq) := by
  induction d with
  | nil => simp
  | cons x d ih => simp only [List.sum_cons, List.map_cons, Pi.add_apply, ih, Nat.cast_add, ZMod.natCast_zmod_val]
theorem digit_bounds (g : ℕ) (i : Fin (6 * 256)) (d : List (Vec 6 Fq)) :
    q * (d.map fun x => g * (x i).val / q).sum ≤ g * (d.map fun x => (x i).val).sum ∧
    g * (d.map fun x => (x i).val).sum ≤ q * (d.map fun x => g * (x i).val / q).sum + q * d.length := by
  induction d with
  | nil => simp
  | cons x d ih =>
    have a := Nat.mul_div_le (g * (x i).val) q
    have b := Nat.lt_mul_div_succ (g * (x i).val) (show 0 < q by norm_num [q])
    simp only [List.sum_cons, List.map_cons, List.length_cons, mul_add, mul_one] at *
    omega
/-- The number that the digits give is the sum of the terms, up to a small error. -/
theorem digits_near (r : ℕ) (i : Fin (6 * 256)) (d : List (Vec 6 Fq)) : ∃ ε : ℤ, |ε| ≤ (q * d.length / 2 ^ (r + 1) : ℕ) + 1 ∧
    (((q * (2 * (d.map fun x => 2 ^ r * (x i).val / q).sum + d.length) + 2 ^ r) / 2 ^ (r + 1) : ℕ) : Fq) = d.sum i + ε := by
  obtain ⟨a, b⟩ := digit_bounds (2 ^ r) i d
  rw [sum_cast, pow_succ]
  have g0 : 0 < 2 ^ r := by positivity
  generalize 2 ^ r = g at *
  generalize (d.map fun x => g * (x i).val / q).sum = J at *
  generalize (d.map fun x => (x i).val).sum = S at *
  generalize d.length = T at *
  have c := Nat.mul_div_le (q * (2 * J + T) + g) (g * 2)
  have c' := Nat.lt_mul_div_succ (q * (2 * J + T) + g) (show 0 < g * 2 by omega)
  have e := Nat.lt_mul_div_succ (q * T) (show 0 < g * 2 by omega)
  generalize (q * (2 * J + T) + g) / (g * 2) = N at *
  generalize q * T / (g * 2) = B at *
  refine ⟨N - S, ?_, by push_cast; ring⟩
  zify at a b c c' e g0
  rw [abs_le]; constructor
  · by_contra h
    have : (g : ℤ) * (N + B + 2) ≤ g * S := mul_le_mul_of_nonneg_left (by omega) g0.le
    nlinarith
  · by_contra h
    have : (g : ℤ) * (S + B + 2) ≤ g * N := mul_le_mul_of_nonneg_left (by omega) g0.le
    nlinarith

theorem app_single (A : Mat) (j : Fin 5) (k : Fin (5 * 256)) (h : k = finProdFinEquiv (j, 0)) : A.app (Pi.single k 1) = column A j := by
  subst h; funext c
  simp only [Mat.app, ringMul, column, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, mul_ite, mul_one, mul_zero, ite_and]
  simp
theorem app_offset (A : Mat) (k : Fin 8192) :
    A.app (offset k) = rot (k.val : ZMod 512) (column A 0) + rot (k.val / 512 : ℕ) (column A 1) := by
  rw [offset, app_add, app_rot, app_rot, app_single A 0 0 (by decide), app_single A 1 256 (by decide)]

/-- The candidate at the offset `k` is the high part of `∑ d + A e + A y⁺ + A o`, up to half a bucket and the error of the digits. -/
theorem candidate_near (r : ℕ) (A : Mat) (e y : Vec 5 Fq) (d : List (Vec 6 Fq)) (k : Fin 8192) (i : Fin (6 * 256)) :
    ∃ δ : ℤ, |δ| ≤ 261888 + digitError r d.length ∧ (d.sum + A.app e + A.app y + A.app (offset k)) i =
      523776 * (bucket (offsetBy A (committed r A e d + phase (A.app y)) k) i).val + δ := by
  obtain ⟨ε, hε, e1⟩ := digits_near r i d
  obtain ⟨δ, hδ, e2⟩ := Moulin.Correct.buckets (Fin 4) ![fun i => ((q * (2 * (d.map fun x => 2 ^ r * (x i).val / q).sum + d.length) + 2 ^ r) /
    2 ^ (r + 1) : ℕ) + A.app e i, A.app y, rot (k.val : ZMod 512) (column A 0), rot (k.val / 512 : ℕ) (column A 1)] i
  simp only [Fin.sum_univ_four, Matrix.cons_val, Fintype.card_fin, Pi.add_apply] at e2 hδ
  refine ⟨δ - ε, ?_, ?_⟩
  · rw [abs_le] at *; rw [digitError]; push_cast at *; omega
  · rw [e1] at e2
    rw [app_offset]; simp only [Pi.add_apply]; push_cast
    rw [offsetBy, committed]
    linear_combination e2

theorem point (key : Key) (c : Chal) (μ e y o : Vec 5 Fq) (W : Vec 6 Fq) :
    key.1.2.app (μ + modq (scale c key.2.1) + e + y + o) - scale c (scaleUp (high key.pub.2)) =
      (W + key.1.2.app e + key.1.2.app y + key.1.2.app o) + (modq (scale c (low key.pub.2) - scale c key.2.2) - (W - key.1.2.app μ)) := by
  rw [verifier_point, modq_sub, modq_scale, modq_scale, modq_scale]
  generalize scale c (modq (low key.pub.2)) = u
  simp only [app_add, app_scale, Key.pub, Common.image, scale_add]
  abel

end Honest
open Honest in
theorem completes : Completes := by
  intro p H key V l x y j s r d hd hx ⟨hz, hg, hh⟩
  set w := p.candidate key.1.2 x.commit y j with hw
  set c := chalAt H key l x y j with hc
  set σ := sigAt H key V l x y j s with hσ
  set gap := modq (scale c (low key.pub.2) - scale c key.2.2) - (s.2 - key.1.2.app (V.nonces x.attempt).mask) with hgap
  have near : size (centred ((key.1.2.app σ.z - scale c (scaleUp (high key.pub.2))) - fun i => 523776 * ((w i).val : Fq))) < 523776 := by
    refine (size_lt_iff (by norm_num)).2 fun i => ?_
    obtain ⟨δ, hδ, e⟩ := candidate_near r key.1.2 s.1 (modq y.int) d (p.chosen key.1.2 x.commit y j) i
    have e1 : key.1.2.app σ.z - scale c (scaleUp (high key.pub.2)) = _ := point key c _ s.1 (modq y.int) (offset (p.chosen key.1.2 x.commit y j)) s.2
    have b := natAbs_le_size (centred gap) i
    rw [hd, ← hx] at e
    refine lt_of_le_of_lt (size_le_of_int (e := δ + centred gap i) (B := 523775) ?_ (by rw [abs_le] at hδ; omega)) (by norm_num)
    rw [Pi.sub_apply, e1, Pi.add_apply, e, ← hgap]
    simp only [centred, Int.cast_add, ZMod.coe_valMinAbs]
    show _ - 523776 * ((bucket _ i).val : Fq) = _
    rw [Profile.chosen]; ring
  have hw1 : w1At key.pub.pk σ (H σ.ct) = w :=
    (MoulinCores.Honest.w1At_signature key.pub (hashAt H key l x y j) (H (hashAt H key l x y j)) w σ.z).trans (useHint_of_near near)
  have hv := verify_fixed (Q := Bytes) (R := fun _ => Out) H key.pub.pk l.msg σ
  rw [hw1] at hv
  unfold Valid accepts
  rw [hv]
  have ct : σ.ct = commitment H key.pub.pk l.msg w := by rw [hσ, hw, sigAt, Profile.assemble, signature, hashAt]
  exact congrArg Prog.ret (eq_true ⟨⟨hz, ct.trans (by rw [commitment])⟩, hh⟩)

end MoulinTables
