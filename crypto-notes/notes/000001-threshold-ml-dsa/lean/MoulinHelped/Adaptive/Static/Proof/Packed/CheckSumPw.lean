-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.CheckSumPw`.
import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinMajority.Proof.AlgFit
import MoulinHelped.Adaptive.Static.Model.CheckTerms
import MoulinHelped.Adaptive.Static.Proof.Packed.Base
open Moulin MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed.Check
open Classical Finset Moulin.Proof Polynomial
open MoulinMajority.Check (Affine)
variable {ι κ : Type}

def Pw (n : ℕ) (g : ℕ → Kp) : Prop := ∃ p : Kp[X], p.natDegree ≤ n ∧ ∀ e, g e = p.eval (e : Kp)
theorem Pw.const (n : ℕ) (a : Kp) : Pw n fun _ => a := ⟨C a, by simp, fun _ => by simp⟩
theorem Pw.mono {m n : ℕ} (h : m ≤ n) {g : ℕ → Kp} (hg : Pw m g) : Pw n g :=
  let ⟨p, hp, e⟩ := hg; ⟨p, hp.trans h, e⟩
theorem Pw.add {n : ℕ} {g g' : ℕ → Kp} (h : Pw n g) (h' : Pw n g') : Pw n fun e => g e + g' e := by
  obtain ⟨p, hp, e⟩ := h; obtain ⟨p', hp', e'⟩ := h'
  exact ⟨p + p', natDegree_add_le_of_degree_le hp hp', fun x => by simp [e, e']⟩
theorem Pw.neg {n : ℕ} {g : ℕ → Kp} (h : Pw n g) : Pw n fun e => -g e := by
  obtain ⟨p, hp, e⟩ := h
  exact ⟨-p, by rwa [natDegree_neg], fun x => by simp [e]⟩
theorem Pw.sub {n : ℕ} {g g' : ℕ → Kp} (h : Pw n g) (h' : Pw n g') : Pw n fun e => g e - g' e := by
  simpa only [sub_eq_add_neg] using h.add h'.neg
theorem Pw.cmul {n : ℕ} (a : Kp) {g : ℕ → Kp} (h : Pw n g) : Pw n fun e => a * g e := by
  obtain ⟨p, hp, e⟩ := h
  exact ⟨C a * p, (natDegree_C_mul_le a p).trans hp, fun x => by simp [e]⟩
theorem Pw.mul {m n : ℕ} {g g' : ℕ → Kp} (h : Pw m g) (h' : Pw n g') : Pw (m + n) fun e => g e * g' e := by
  obtain ⟨p, hp, e⟩ := h; obtain ⟨p', hp', e'⟩ := h'
  exact ⟨p * p', natDegree_mul_le.trans (add_le_add hp hp'), fun x => by simp [e, e']⟩
theorem Pw.sum (t : Finset κ) {n : ℕ} {g : κ → ℕ → Kp} (h : ∀ k ∈ t, Pw n (g k)) : Pw n fun e => ∑ k ∈ t, g k e := by
  induction t using Finset.induction_on with
  | empty => simpa using Pw.const n 0
  | insert k t hk ih =>
    simpa only [sum_insert hk] using (h k (mem_insert_self k t)).add (ih fun j hj => h j (mem_insert_of_mem hj))
theorem Pw.prod (t : Finset κ) {g : κ → ℕ → Kp} (h : ∀ k ∈ t, Pw 1 (g k)) : Pw #t fun e => ∏ k ∈ t, g k e := by
  induction t using Finset.induction_on with
  | empty => simpa using Pw.const 0 1
  | insert k t hk ih =>
    rw [card_insert_of_notMem hk, add_comm]
    simpa only [prod_insert hk] using (h k (mem_insert_self k t)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

abbrev onCurve (f : ℕ) (c : Bool → ℕ → Vals) (e : ℕ) : Dealt := fun b n => (curve f (c b) e n).1
theorem onCurve_eq (f : ℕ) (c : Bool → ℕ → Vals) (e : ℕ) :
    onCurve f c e = ∑ k ∈ range (f + 1), (e : Fp) ^ k • fun b n => (c b k n).1 := by
  funext b n
  simp [onCurve, curve, Finset.sum_apply, Prod.fst_sum]
theorem Pw.affine {φ : Dealt → Kp} (h : Check.Affine φ) (f : ℕ) (c : Bool → ℕ → Vals) : Pw f fun e => φ (onCurve f c e) := by
  obtain ⟨L, a, h⟩ := h
  refine ⟨∑ k ∈ range (f + 1), C (L fun b n => (c b k n).1) * X ^ k + C a, natDegree_add_le_of_degree_le
    (natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_C_mul_X_pow_le _ _).trans (by simp at hk; omega)) (by simp),
    fun e => ?_⟩
  show φ _ = _
  rw [h, onCurve_eq, map_sum, eval_add, eval_C, eval_finsetSum]
  refine congrArg (· + a) (sum_congr rfl fun k _ => ?_)
  rw [map_smul, eval_mul, eval_C, eval_pow, eval_X, Algebra.smul_def, map_pow, map_natCast, mul_comm]
theorem Pw.weight (x : ι → ℕ) (s : Finset ι) (a : ι) :
    Pw #(s.erase a) fun e => algebraMap Fp Kp (MoulinMajority.weight x s a e).1 := by
  have h : ∀ b ∈ s.erase a, Pw 1 fun e => algebraMap Fp Kp (((e : Twin) - x b) * ((x a : Twin) - x b)⁻¹).1 := fun b _ =>
    ⟨(X - C (algebraMap Fp Kp (x b : Fp))) * C (algebraMap Fp Kp ((x a : Fp) - x b)⁻¹),
      natDegree_mul_le.trans (by rw [natDegree_C, add_zero]; exact natDegree_sub_C.le.trans natDegree_X_le),
      fun e => by simp [map_natCast]⟩
  refine (Pw.prod _ h).mono le_rfl |> fun hp => ?_
  obtain ⟨p, hp, he⟩ := hp
  exact ⟨p, hp, fun e => by rw [← he]; unfold MoulinMajority.weight; beta_reduce; rw [Prod.fst_prod, map_prod]⟩

theorem Pw.interp {x : ι → ℕ} {s : Finset ι} (hx : Set.InjOn x s) (h128 : ∀ a ∈ s, x a ≤ 128) {n : ℕ} (hn : n + 1 ≤ #s)
    {g : ℕ → Kp} (h : Pw n g) (e : ℕ) : ∑ i ∈ s, (MoulinMajority.weight x s i e).1 • g (x i) = g e := by
  obtain ⟨p, hp, he⟩ := h
  have pow (a m : ℕ) : p.coeff m * (a : Kp) ^ m = (a : Fp) ^ m • p.coeff m := by
    rw [Algebra.smul_def, map_pow, map_natCast, mul_comm]
  simp only [he, eval_eq_sum_range' (by omega : p.natDegree < n + 1), pow, smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  have := congrArg Prod.fst (sum_weight_pow hx h128 (m := m) (by simp at hm; omega) e)
  simp only [Prod.fst_sum, Prod.fst_mul, Prod.pow_fst, Prod.fst_natCast] at this
  rw [← sum_smul, this]

theorem Pw.ext (R : Fold) {v : ℕ → ℕ → Kp} {n : ℕ} (h : ∀ j, Pw n fun e => v e j) (r : Kp) (m : ℕ) :
    Pw n fun e => R.ext (v e) r m := by
  simp only [Fold.ext, Check.through, smul_eq_mul]
  exact Pw.sum _ fun j _ => (h _).cmul _
theorem Pw.masked (R : Fold) {C : ℕ → InnerProduct} {n : ℕ} (hx : ∀ j, Pw n fun e => (C e).x j)
    (hy : ∀ j, Pw n fun e => (C e).y j) (m : ℕ) : Pw (2 * n) fun e => R.masked (C e) 0 m := by
  simp only [Fold.masked, Fold.H, Pi.zero_apply, sub_zero]
  exact Pw.sum _ fun j _ => (by simpa only [two_mul] using (Pw.ext R hx _ j).mul (Pw.ext R hy _ j))
theorem Pw.folded_x (R : Fold) {C : ℕ → InnerProduct} {n : ℕ} (hx : ∀ j, Pw n fun e => (C e).x j)
    (ρ : ℕ → Kp) (τ) (r : Kp) (j : ℕ) : Pw n fun e => (R.folded (C e) ρ τ r).x j := by
  simp only [Fold.folded]
  split_ifs
  · exact Pw.ext R hx r j
  · exact Pw.const n 0
theorem Pw.folded_y (R : Fold) {C : ℕ → InnerProduct} {n : ℕ} (hy : ∀ j, Pw n fun e => (C e).y j)
    (ρ : ℕ → Kp) (τ) (r : Kp) (j : ℕ) : Pw n fun e => (R.folded (C e) ρ τ r).y j := by
  simp only [Fold.folded]
  split_ifs
  · exact Pw.ext R hy r j
  · exact Pw.const n 0
end MoulinHelped.Adaptive.Packed.Check
