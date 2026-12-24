-- Counterpart under static corruption: `MoulinHelped.Proof.Redraw.Quad`.
import MoulinHelped.Adaptive.Static.Proof.Check.Affine
import MoulinHelped.Adaptive.Static.Proof.Redraw.Plan
open Moulin MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Moulin.Proof Polynomial
open MoulinMajority.Check (Affine)
variable {ι K : Type} [CommRing K] [Algebra Fp K]
namespace Quad

def Pw (n : ℕ) (g : ℕ → K) : Prop := ∃ p : K[X], p.natDegree ≤ n ∧ ∀ e, g e = p.eval (e : K)
omit [Algebra Fp K] in
theorem Pw.const (n : ℕ) (a : K) : Pw n fun _ => a := ⟨C a, by simp, fun _ => by simp⟩
omit [Algebra Fp K] in
theorem Pw.add {n : ℕ} {g g' : ℕ → K} (h : Pw n g) (h' : Pw n g') : Pw n fun e => g e + g' e := by
  obtain ⟨p, hp, e⟩ := h; obtain ⟨p', hp', e'⟩ := h'
  exact ⟨p + p', natDegree_add_le_of_degree_le hp hp', fun x => by simp [e, e']⟩
omit [Algebra Fp K] in
theorem Pw.sub {n : ℕ} {g g' : ℕ → K} (h : Pw n g) (h' : Pw n g') : Pw n fun e => g e - g' e := by
  obtain ⟨p, hp, e⟩ := h; obtain ⟨p', hp', e'⟩ := h'
  exact ⟨p - p', (natDegree_sub_le _ _).trans (max_le hp hp'), fun x => by simp [e, e']⟩
omit [Algebra Fp K] in
theorem Pw.mul {f : ℕ} {g g' : ℕ → K} (h : Pw f g) (h' : Pw f g') : Pw (2 * f) fun e => g e * g' e := by
  obtain ⟨p, hp, e⟩ := h; obtain ⟨p', hp', e'⟩ := h'
  exact ⟨p * p', natDegree_mul_le.trans (by omega), fun x => by simp [e, e']⟩
omit [Algebra Fp K] in
theorem Pw.twice {f : ℕ} {g : ℕ → K} (h : Pw f g) : Pw (2 * f) g :=
  let ⟨p, hp, e⟩ := h; ⟨p, hp.trans (by omega), e⟩
omit [Algebra Fp K] in
theorem Pw.sum {κ : Type} (t : Finset κ) {n : ℕ} {g : κ → ℕ → K} (h : ∀ k, Pw n (g k)) : Pw n fun e => ∑ k ∈ t, g k e := by
  induction t using Finset.induction_on with
  | empty => simpa using Pw.const n 0
  | insert k t hk ih => simpa only [sum_insert hk] using (h k).add ih
omit [Algebra Fp K] in
theorem Pw.list {κ : Type} (l : List κ) {n : ℕ} {g : κ → ℕ → K} (h : ∀ k, Pw n (g k)) : Pw n fun e => (l.map (g · e)).sum := by
  induction l with
  | nil => simpa using Pw.const n 0
  | cons k l ih => simpa only [List.map_cons, List.sum_cons] using (h k).add ih

abbrev onCurve (f : ℕ) (c : Bool → ℕ → Vals) (e : ℕ) : Dealt := fun b n => (curve f (c b) e n).1
theorem onCurve_eq (f : ℕ) (c : Bool → ℕ → Vals) (e : ℕ) :
    onCurve f c e = ∑ k ∈ range (f + 1), (e : Fp) ^ k • fun b n => (c b k n).1 := by
  funext b n
  simp [onCurve, curve, Finset.sum_apply, Prod.fst_sum]
theorem onCurve_zero (f : ℕ) (c : Bool → ℕ → Vals) : onCurve f c 0 = fun b n => (c b 0 n).1 := by
  rw [onCurve_eq, sum_range_succ']; simp
theorem affine {φ : Dealt → K} (h : Check.Affine φ) (f : ℕ) (c : Bool → ℕ → Vals) : Pw f fun e => φ (onCurve f c e) := by
  obtain ⟨L, a, h⟩ := h
  refine ⟨∑ k ∈ range (f + 1), C (L fun b n => (c b k n).1) * X ^ k + C a, natDegree_add_le_of_degree_le
    (natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_C_mul_X_pow_le _ _).trans (by simp at hk; omega)) (by simp),
    fun e => ?_⟩
  show φ _ = _
  rw [h, onCurve_eq, map_sum, eval_add, eval_C, eval_finsetSum]
  refine congrArg (· + a) (sum_congr rfl fun k _ => ?_)
  rw [map_smul, eval_mul, eval_C, eval_pow, eval_X, Algebra.smul_def, map_pow, map_natCast, mul_comm]
theorem Pw.at_zero {x : ι → ℕ} {s : Finset ι} (hx : Set.InjOn x s) (h128 : ∀ a ∈ s, x a ≤ 128) {n : ℕ} (hn : n + 1 ≤ #s)
    {g : ℕ → K} (h : Pw n g) : ∑ i ∈ s, (weight x s i 0).1 • g (x i) = g 0 := by
  obtain ⟨p, hp, e⟩ := h
  have pow (a m : ℕ) : p.coeff m * (a : K) ^ m = (a : Fp) ^ m • p.coeff m := by
    rw [Algebra.smul_def, map_pow, map_natCast, mul_comm]
  simp only [e, eval_eq_sum_range' (by omega : p.natDegree < n + 1), pow, smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  have := congrArg Prod.fst (sum_weight_pow hx h128 (m := m) (by simp at hm; omega) 0)
  simp only [Prod.fst_sum, Prod.fst_mul, Prod.pow_fst, Prod.fst_natCast] at this
  rw [← sum_smul, this]
theorem masked (R : Fold) {Cl : Dealt → InnerProduct} (hC : ClaimAffine Cl) {ρ : Dealt → ℕ → Kp}
    (hρ : ∀ m, Check.Affine fun v => ρ v m) (m f : ℕ) (c : Bool → ℕ → Vals) :
    Pw (2 * f) fun e => R.masked (Cl (onCurve f c e)) (ρ (onCurve f c e)) m :=
  Pw.sub (Pw.sum _ fun _ => Pw.mul (affine (Aff.thru _ _ (fun _ => hC.1 _) _) f c)
    (affine (Aff.thru _ _ (fun _ => hC.2.1 _) _) f c)) (affine (hρ m) f c).twice
theorem claim (z : List (Affine × Affine) × Affine) (f : ℕ) (c : Bool → ℕ → Vals) :
    Pw (2 * f) fun e => onPoints (read (onCurve f c e)) z :=
  Pw.add (Pw.list _ fun _ => Pw.mul (affine (read_affine _) f c) (affine (read_affine _) f c)) (affine (read_affine _) f c).twice
theorem sum_quads {s : Finset ι} (w : ι → Fp) (g : ι → ℕ → Kp) (g₀ : ℕ → Kp) (k : ℕ) (h : ∑ i ∈ s, w i • g i (k / 8) = g₀ (k / 8)) :
    ∑ i ∈ s, w i * flatten (g i) k = flatten g₀ k := by
  simp only [flatten, ← h, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
end Quad
open MoulinHelped.Adaptive.Quad

theorem Course.term_sum (y : Course) (P : Plan) {x : ι → ℕ} {s : Finset ι} (hx : Set.InjOn x s) (h128 : ∀ a ∈ s, x a ≤ 128)
    {f : ℕ} (hf : 2 * f + 1 ≤ #s) (c : Bool → ℕ → Vals) (m k : ℕ) :
    ∑ i ∈ s, (weight x s i 0).1 * y.term P m (fun b n => (curve f (c b) (x i) n).1) k = y.term P m (fun b n => (c b 0 n).1) k := by
  rw [← onCurve_zero f c]
  simp only [Course.term]
  split_ifs
  · exact sum_quads _ _ _ k ((Quad.masked P.second (claim1_affine y.seen y.r₀.1) P.mask2_affine (k / 8) f c).at_zero hx h128 hf)
  · simp
  · exact sum_quads _ _ _ k
      ((Quad.masked P.fourth (P.claim3_affine y.seen y.r₀.1 y.τ₂ y.r₁) P.mask4_affine (k / 8) f c).at_zero hx h128 hf)
  · simp
  · rcases (y.flights.getD (m - 3) [])[k]? with _ | z
    · simp
    · exact (claim z f c).at_zero hx h128 hf
end MoulinHelped.Adaptive
