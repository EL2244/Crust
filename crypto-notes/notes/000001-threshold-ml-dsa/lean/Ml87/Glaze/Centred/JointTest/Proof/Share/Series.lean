import Ml87.Glaze.Centred.JointTest.Proof.Share.Plan
-- A copy of `Glaze.Centred.JointTest.Proof.Share.Series` at the constants of ML-DSA-87.
/-! # Series in ten variables: the ring, and exponentials up to degree 20 -/
noncomputable section
namespace JointTest.Share
open Finset Classical Polynomial
variable {R : Type} [CommRing R] {α β : Deg}

theorem size_add (α β : Deg) : size (α + β) = size α + size β := by
  simp only [size, Pi.add_apply, Prod.fst_add, Prod.snd_add, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring
theorem size_zero : size 0 = 0 := by simp [size]
theorem size_zero_iff : size α = 0 ↔ α = 0 := ⟨fun h => funext fun i => by
  have := (sum_eq_zero_iff.1 h) i (mem_univ i)
  exact Prod.ext (by simp only [Pi.zero_apply, Prod.fst_zero]; omega) (by simp only [Pi.zero_apply, Prod.snd_zero]; omega), fun h => h ▸ size_zero⟩
theorem size_split (h : β ≤ α) : size β + size (α - β) = size α := by rw [← size_add, add_tsub_cancel_of_le h]
theorem size_mono (h : β ≤ α) : size β ≤ size α := by have := size_split h; omega
theorem fact_pos (α : Deg) : 0 < fact α := prod_pos fun _ _ => by positivity

theorem conv_comm (f g : Deg → R) : conv f g = conv g f := funext fun α =>
  sum_nbij' (α - ·) (α - ·) (fun _ _ => mem_Iic.2 tsub_le_self) (fun _ _ => mem_Iic.2 tsub_le_self)
    (fun _ h => tsub_tsub_cancel_of_le (mem_Iic.1 h)) (fun _ h => tsub_tsub_cancel_of_le (mem_Iic.1 h))
    fun _ h => by rw [tsub_tsub_cancel_of_le (mem_Iic.1 h), mul_comm]
theorem conv_assoc (f g h : Deg → R) : conv (conv f g) h = conv f (conv g h) := funext fun α => by
  simp only [conv, sum_mul, mul_sum, sum_sigma']
  refine sum_nbij' (fun x => ⟨x.2, x.1 - x.2⟩) (fun x => ⟨x.1 + x.2, x.1⟩) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
    fun x hx => ?_ <;> simp only [mem_sigma, mem_Iic] at hx ⊢
  · exact ⟨hx.2.trans hx.1, tsub_le_tsub_right hx.1 _⟩
  · exact ⟨add_le_of_le_tsub_left_of_le hx.1 hx.2, le_self_add⟩
  · rw [add_tsub_cancel_of_le hx.2]
  · rw [add_tsub_cancel_left]
  · rw [tsub_tsub, add_tsub_cancel_of_le hx.2, mul_assoc]

/-- Series with the product `conv`. -/
def Ser (R : Type) := Deg → R
instance : AddCommGroup (Ser R) := Pi.addCommGroup
instance {S : Type} [Semiring S] [Module S R] : Module S (Ser R) := Pi.module ..
instance : Mul (Ser R) := ⟨conv⟩
instance : One (Ser R) := ⟨fun α => if α = 0 then 1 else 0⟩
namespace Ser
variable (f g : Ser R)
theorem mul_apply (α : Deg) : (f * g) α = ∑ β ∈ Iic α, f β * g (α - β) := rfl
theorem one_apply (α : Deg) : (1 : Ser R) α = if α = 0 then 1 else 0 := rfl
theorem zero_apply (α : Deg) : (0 : Ser R) α = 0 := rfl
theorem add_apply (α : Deg) : (f + g) α = f α + g α := rfl
theorem sub_apply (α : Deg) : (f - g) α = f α - g α := rfl
theorem smul_apply {S : Type} [Semiring S] [Module S R] (s : S) (α : Deg) : (s • f) α = s • f α := rfl
theorem sum_apply {ι : Type} (s : Finset ι) (F : ι → Ser R) (α : Deg) : (∑ i ∈ s, F i) α = ∑ i ∈ s, F i α := Finset.sum_apply ..
protected theorem one_mul : 1 * f = f := funext fun α => by
  rw [mul_apply, sum_eq_single_of_mem 0 (mem_Iic.2 zero_le) fun b _ h => by rw [one_apply, if_neg h, zero_mul]]
  rw [one_apply, if_pos rfl, one_mul, tsub_zero]
protected theorem mul_add (f g h : Ser R) : f * (g + h) = f * g + f * h := funext fun α => by
  simp only [mul_apply, add_apply, mul_add, sum_add_distrib]
instance : CommRing (Ser R) :=
  { (inferInstance : AddCommGroup (Ser R)) with
    mul_assoc := conv_assoc, mul_comm := conv_comm, one_mul := Ser.one_mul
    mul_one f := (conv_comm ..).trans f.one_mul
    left_distrib := Ser.mul_add
    right_distrib f g h := (conv_comm ..).trans ((Ser.mul_add ..).trans (congrArg₂ _ (conv_comm ..) (conv_comm ..)))
    zero_mul f := funext fun α => by simp only [mul_apply, zero_apply, zero_mul, sum_const_zero]
    mul_zero f := funext fun α => by simp only [mul_apply, zero_apply, mul_zero, sum_const_zero] }
instance {S : Type} [CommSemiring S] [Algebra S R] : Algebra S (Ser R) := Algebra.ofModule
  (fun s f g => funext fun α => by simp only [mul_apply, smul_apply, smul_mul_assoc, smul_sum])
  fun s f g => funext fun α => by simp only [mul_apply, smul_apply, mul_smul_comm, smul_sum]
theorem mul_zero_apply : (f * g) 0 = f 0 * g 0 := by
  rw [mul_apply, show Iic (0 : Deg) = {0} from Iic_bot, sum_singleton, tsub_zero]

/-- The total degree, as a derivation. -/
def θ : Ser R := fun α => (size α : R) * f α
theorem θ_add : (f + g).θ = f.θ + g.θ := funext fun _ => mul_add ..
theorem θ_mul : (f * g).θ = f.θ * g + f * g.θ := funext fun α => by
  simp only [θ, mul_apply, add_apply, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun β h => ?_
  rw [← size_split (mem_Iic.1 h)]; push_cast; ring
theorem θ_one : (1 : Ser R).θ = 0 := funext fun α => by
  rw [θ, one_apply, zero_apply]; split_ifs with h
  · simp [h, size_zero]
  · exact mul_zero _
theorem θ_pow (r : ℕ) : (f ^ (r + 1)).θ = (r + 1) • (f.θ * f ^ r) := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, θ_mul, ih, succ_nsmul _ (r + 1), smul_mul_assoc, pow_succ]; ring
/-- Equal up to degree 20. -/
def Agree : Prop := ∀ α, size α ≤ 20 → f α = g α
variable {f g} {f' g' k k' z z' : Ser R}
theorem Agree.refl (f : Ser R) : f.Agree f := fun _ _ => rfl
theorem Agree.trans (h : f.Agree g) (h' : g.Agree g') : f.Agree g' := fun α a => (h α a).trans (h' α a)
theorem Agree.add (h : f.Agree f') (h' : g.Agree g') : (f + g).Agree (f' + g') := fun α a => congrArg₂ _ (h α a) (h' α a)
theorem Agree.mul (h : f.Agree f') (h' : g.Agree g') : (f * g).Agree (f' * g') := fun _ a => sum_congr rfl fun β hβ =>
  congrArg₂ _ (h β ((size_mono (mem_Iic.1 hβ)).trans a)) (h' _ ((size_mono tsub_le_self).trans a))
theorem Agree.θ (h : f.Agree f') : f.θ.Agree f'.θ := fun α a => congrArg _ (h α a)
theorem isExp_iff : IsExp k z ↔ z 0 = 1 ∧ z.θ.Agree (k.θ * z) := Iff.rfl
/-- A product has no terms below the sum of the orders. -/
theorem mul_low {m n : ℕ} (hf : ∀ α, size α < m → f α = 0) (hg : ∀ α, size α < n → g α = 0) (α : Deg) (h : size α < m + n) : (f * g) α = 0 :=
  sum_eq_zero fun β hβ => by
    have := size_split (mem_Iic.1 hβ)
    by_cases c : size β < m
    · rw [hf β c, zero_mul]
    · rw [hg _ (by omega), mul_zero]
theorem pow_low (h : k 0 = 0) (r : ℕ) : ∀ α, size α < r → (k ^ r) α = 0 := by
  induction r with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ r ih => rw [pow_succ]; exact mul_low ih fun α a => by rw [size_zero_iff.1 (Nat.lt_one_iff.1 a), h]
end Ser
open Ser

variable {k k' z z' : Ser R}
theorem IsExp.congr (h : IsExp k z) (a : k.Agree k') : IsExp k' z := isExp_iff.2 ⟨h.1, (isExp_iff.1 h).2.trans (a.θ.mul (.refl _))⟩
theorem isExp_one : IsExp (0 : Ser R) (1 : Ser R) := isExp_iff.2 ⟨if_pos rfl, by
  rw [θ_one, show (0 : Ser R).θ = 0 from funext fun _ => mul_zero _, zero_mul]; exact .refl _⟩
theorem IsExp.mul (h : IsExp k z) (h' : IsExp k' z') : IsExp (k + k' : Ser R) (z * z' : Ser R) := isExp_iff.2 ⟨by rw [mul_zero_apply, h.1, h'.1, one_mul], by
  rw [θ_mul, θ_add, show (k.θ + k'.θ) * (z * z') = k.θ * z * z' + z * (k'.θ * z') by ring]
  exact ((isExp_iff.1 h).2.mul (.refl _)).add ((Agree.refl _).mul (isExp_iff.1 h').2)⟩
theorem IsExp.prod {ι : Type} (s : Finset ι) {k z : ι → Ser R} (h : ∀ i ∈ s, IsExp (k i) (z i)) :
    IsExp (∑ i ∈ s, k i : Ser R) (∏ i ∈ s, z i : Ser R) := by
  induction s using Finset.cons_induction with
  | empty => exact isExp_one
  | cons i s _ ih => rw [sum_cons, prod_cons]; exact (h i (mem_cons_self ..)).mul (ih fun j hj => h j (mem_cons_of_mem hj))
variable [Algebra ℚ R]
theorem IsExp.unique (h : IsExp k z) (h' : IsExp k z') : z.Agree z' := by
  intro α
  induction hn : size α using Nat.strong_induction_on generalizing α with
  | _ n ih =>
  intro a
  subst hn
  by_cases e : α = 0
  · rw [e, h.1, h'.1]
  have u : IsUnit (size α : R) := by
    rw [← map_natCast (algebraMap ℚ R)]; exact (IsUnit.mk0 _ (by exact_mod_cast mt size_zero_iff.1 e)).map _
  refine u.mul_left_cancel ((h.2 α a).trans ((sum_congr rfl fun β hβ => ?_).trans (h'.2 α a).symm))
  have s := size_split (mem_Iic.1 hβ)
  by_cases b : size β = 0
  · simp [b]
  · rw [ih _ (by omega) _ rfl (by omega)]
/-- The exponential series, cut at the power 20. -/
def expo (k : Ser R) : Ser R := ∑ r ∈ range 21, (r.factorial : ℚ)⁻¹ • k ^ r
theorem isExp_expo (h : k 0 = 0) : IsExp k (expo k) := isExp_iff.2 ⟨by
  rw [expo, sum_range_succ', Ser.add_apply, Ser.sum_apply, sum_eq_zero fun r _ => by
    rw [Ser.smul_apply, pow_low h _ _ (by rw [size_zero]; omega), smul_zero]]
  simp [Ser.one_apply], fun α a => by
  have e (r : ℕ) : (((r + 1).factorial : ℚ)⁻¹ • k ^ (r + 1)).θ = k.θ * ((r.factorial : ℚ)⁻¹ • k ^ r) := by
    rw [show ∀ (q : ℚ) (f : Ser R), (q • f).θ = q • f.θ from fun q f => funext fun _ => mul_smul_comm .., θ_pow, mul_smul_comm,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    congr 1
    rw [Nat.factorial_succ]; push_cast; field_simp
  have s : (expo k).θ = k.θ * ∑ r ∈ range 20, (r.factorial : ℚ)⁻¹ • k ^ r := by
    rw [expo, sum_range_succ', θ_add, mul_sum, ← sum_congr rfl fun r _ => e r]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, θ_one, add_zero]
    exact funext fun β => by simp only [Ser.θ, Ser.sum_apply, mul_sum]
  rw [s, expo, sum_range_succ _ 20, mul_add, Ser.add_apply, mul_smul_comm, Ser.smul_apply,
    mul_low (m := 1) (n := 20) (fun β b => by simp [Ser.θ, Nat.lt_one_iff.1 b]) (pow_low h 20) α (by omega), smul_zero, add_zero]⟩
theorem exists_exp (k : Deg → R) : ∃ z, IsExp k z := by
  obtain ⟨a, b⟩ := isExp_expo (k := Function.update k 0 0) (Function.update_self ..)
  refine ⟨_, a, fun α h => (b α h).trans (congrArg (conv · _ α) (funext fun β => ?_))⟩
  by_cases e : β = 0
  · simp [e, size_zero]
  · rw [Function.update_of_ne e]
theorem hasExp : HasExp := ⟨exists_exp, exists_exp⟩

end JointTest.Share
