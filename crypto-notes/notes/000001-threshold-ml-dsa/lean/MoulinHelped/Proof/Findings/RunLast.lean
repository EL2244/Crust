import Quantum.Proof.BaseServe
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import MoulinHelped.Proof.Check.Fit
import MoulinHelped.Proof.Redraw.Quad
open Moulin.Engine MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Find
open Classical Finset
open Moulin (Fp)

theorem twin_pow_fst (e k : ℕ) : ((e : Twin) ^ k).1 = (e : Fp) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, Prod.fst_mul, ih, pow_succ]; rfl

theorem curve_of_pw (f : ℕ) (Φ : ℕ → Vals) (h1 : ∀ n, Quad.Pw f (fun e => (Φ e n).1)) (h2 : ∀ e n, (Φ e n).2 = 0) :
    ∃ cv : ℕ → Vals, ∀ e, Φ e = curve f cv e := by
  choose p hp he using h1
  refine ⟨fun k n => ((p n).coeff k, 0), fun e => ?_⟩
  funext n
  ext
  · simp only [curve, Finset.sum_apply, Prod.fst_sum, Pi.smul_apply, smul_eq_mul, Prod.fst_mul]
    rw [show (Φ e n).1 = (p n).eval (e : Fp) from he n e,
      Polynomial.eval_eq_sum_range' (by have := hp n; omega : (p n).natDegree < f + 1)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm]
    rw [twin_pow_fst]
  · simp only [curve, Finset.sum_apply, Prod.snd_sum, Pi.smul_apply, smul_eq_mul, Prod.snd_mul, mul_zero, Finset.sum_const_zero,
      h2]

def fourOf (φ : Fin 4 → Dealt → Kp) (v : Dealt) : Vals := MoulinMajority.cut (32, 0) (ofP (flatten (nth fun k => φ k v)))

theorem fourOf_pw (φ : Fin 4 → Dealt → Kp) (hφ : ∀ k, Check.Affine (φ k)) (f : ℕ)
    (c : Bool → ℕ → Vals) (n : ℕ) : Quad.Pw f (fun e => (fourOf φ (Quad.onCurve f c e) n).1) := by
  by_cases hn : n < 32
  · have hk : n / 8 < 4 := by omega
    have e1 : (fun e => (fourOf φ (Quad.onCurve f c e) n).1) =
        fun e => ((LinearMap.proj (Fin.ofNat 8 n) ∘ₗ coords.toLinearMap)
          (φ ⟨n / 8, hk⟩ (Quad.onCurve f c e))) := by
      funext e
      simp [fourOf, MoulinMajority.cut, hn, ofP, flatten, nth, hk]
    rw [e1]
    exact Quad.affine (Aff.map (hφ _) _) f c
  · have e1 : (fun e => (fourOf φ (Quad.onCurve f c e) n).1) = fun _ => 0 := by
      funext e
      simp [fourOf, MoulinMajority.cut, hn]
    rw [e1]
    exact Quad.Pw.const f 0

theorem fourOf_curve (φ : Fin 4 → Dealt → Kp) (hφ : ∀ k, Check.Affine (φ k)) (f : ℕ)
    (c : Bool → ℕ → Vals) : ∃ cv : ℕ → Vals, ∀ e, fourOf φ (Quad.onCurve f c e) = curve f cv e :=
  curve_of_pw f _ (fourOf_pw φ hφ f c) (fun e n => by simp [fourOf, MoulinMajority.cut])

theorem fourOf_wide (φ : Fin 4 → Dealt → Kp) (v : Dealt) (k : Fin 3) :
    (wide (skip (8 * k.val, 0) (fourOf φ v))).1 = φ ⟨k.val, by omega⟩ v := by
  simp only [wide, skip, fourOf, MoulinMajority.cut]
  rw [← LinearEquiv.symm_apply_apply coords (φ ⟨k.val, by omega⟩ v)]
  congr 1
  funext c
  have h1 : 8 * k.val + c.val < 32 := by omega
  have h2 : (8 * k.val + c.val) / 8 = k.val := by omega
  have h3 : (Fin.ofNat 8 (8 * k.val + c.val) : Fin 8) = c := by ext; simp
  simp only [if_pos h1, ofP, flatten, h2, h3, nth]
  rw [dif_pos (by omega : k.val < 4)]

theorem skip_cat (x y : Vals) : skip (8, 16) (cat (8, 16) x y) = y := by
  funext i; simp [skip, cat]

theorem cut_cat (x y : Vals) : MoulinMajority.cut (8, 16) (cat (8, 16) x y) = MoulinMajority.cut (8, 16) x := by
  funext i; simp only [MoulinMajority.cut, cat]; ext <;> split_ifs <;> simp_all

theorem plain_eq (n : ℕ) (r : Kp × Kq) (v : Vals) : (wide (fitSum (n, 0) r v)).1 = sumP n r (fun k => (v k).1) := by
  rw [sumP, fitSum, fitSum, wide_narrow, wide_narrow, Prod.fst_add, Prod.fst_add]
  simp [wide, skip, ofP]

theorem fourOf_wide0 (φ : Fin 4 → Dealt → Kp) (v : Dealt) : (wide (fourOf φ v)).1 = φ 0 v := by
  have := fourOf_wide φ v 0
  have e : skip (8 * (0 : Fin 3).val, 0) (fourOf φ v) = fourOf φ v := by funext i; simp [skip]
  rw [e] at this; exact this

theorem fourOf_wide4 (φ : Fin 4 → Dealt → Kp) (v : Dealt) : (wide (skip (8, 0) (fourOf φ v))).1 = φ 1 v :=
  fourOf_wide φ v 1

theorem fourOf_wide8 (φ : Fin 4 → Dealt → Kp) (v : Dealt) : (wide (skip (16, 0) (fourOf φ v))).1 = φ 2 v :=
  fourOf_wide φ v 2

theorem wide_smul (a : Twin) (v : Vals) : wide (a • v) = (a.1 • (wide v).1, a.2 • (wide v).2) := by
  simp only [wide, Pi.smul_apply, smul_eq_mul, Prod.fst_mul, Prod.snd_mul]
  ext
  · rw [← map_smul]; rfl
  · show coordsq.symm _ = a.2 • coordsq.symm _
    rw [← map_smul]; rfl

theorem narrow_smul (a : Twin) (x : Kp × Kq) : narrow (a.1 • x.1, a.2 • x.2) = a • narrow x := by
  funext k
  simp only [narrow, Pi.smul_apply, smul_eq_mul, map_smul]
  ext <;> simp [nth]

theorem fitSum_smul (n : ℕ × ℕ) (r : Kp × Kq) (a : Twin) (v : Vals) : fitSum n r (a • v) = a • fitSum n r v := by
  have hs : skip n (a • v) = a • skip n v := by funext i; rfl
  simp only [fitSum, hs, wide_smul, Pi.smul_apply, smul_eq_mul, Prod.fst_mul, Prod.snd_mul, mul_smul, ← Finset.smul_sum]
  rw [← narrow_smul]
  congr 1
  ext <;> simp [smul_add]

theorem fitSum_add (n : ℕ × ℕ) (r : Kp × Kq) (v w : Vals) : fitSum n r (v + w) = fitSum n r v + fitSum n r w := by
  simp only [fitSum, skip_add, wide_add, ← narrow_add]
  congr 1
  ext <;> simp [add_smul, Finset.sum_add_distrib] <;> abel

def fitCut (n : ℕ × ℕ) (r : Kp × Kq) : Vals →+ Vals where
  toFun v := MoulinMajority.cut (8, 16) (fitSum n r v)
  map_zero' := by
    have := fitSum_smul n r 0 0
    simp only [zero_smul] at this
    rw [this]; funext i; simp [MoulinMajority.cut]
  map_add' v w := by
    rw [fitSum_add]; funext i; simp only [MoulinMajority.cut, Pi.add_apply]; ext <;> split_ifs <;> simp

theorem fitCut_smul (n : ℕ × ℕ) (r : Kp × Kq) (a : Twin) (v : Vals) : fitCut n r (a • v) = a • fitCut n r v := by
  show MoulinMajority.cut (8, 16) (fitSum n r (a • v)) = a • MoulinMajority.cut (8, 16) (fitSum n r v)
  rw [fitSum_smul]; funext i; simp only [MoulinMajority.cut, Pi.smul_apply, smul_eq_mul]; ext <;> split_ifs <;> simp

end MoulinHelped.Find
