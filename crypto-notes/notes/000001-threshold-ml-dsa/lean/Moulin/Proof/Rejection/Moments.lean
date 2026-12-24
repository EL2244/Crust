import Moulin.Model.Nonce
import Moulin.Statement.Rejection
open Finset
namespace Moulin.Rejection.Bridge
open Moulin.Proof.Nonce

theorem sum_pair {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] (t : Ω → ℤ) (h0 : ∑ ω, t ω = 0) (h h' : ι) :
    Fintype.card Ω * ∑ om : ι → Ω, t (om h) * t (om h') =
      if h = h' then (∑ ω, t ω ^ 2) * Fintype.card (ι → Ω) else 0 := by
  have e (om : ι → Ω) : t (om h) * t (om h') = ∏ i, (if i = h then t (om i) else 1) * if i = h' then t (om i) else 1 := by
    rw [prod_mul_distrib]; simp
  simp only [e]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ)
    fun i ω => (if i = h then t ω else 1) * if i = h' then t ω else 1, ← mul_prod_erase _ _ (mem_univ h)]
  by_cases hh : h = h'
  · subst hh
    have r : ∏ i ∈ univ.erase h, ∑ ω, (if i = h then t ω else 1) * (if i = h then t ω else 1) =
        ∏ _i ∈ univ.erase h, (Fintype.card Ω : ℤ) := prod_congr rfl fun i hi => by simp [ne_of_mem_erase hi]
    have c : (Fintype.card (ι → Ω) : ℤ) = Fintype.card Ω * ∏ _i ∈ univ.erase h, (Fintype.card Ω : ℤ) := by
      rw [mul_prod_erase univ (fun _ => (Fintype.card Ω : ℤ)) (mem_univ h)]; simp
    rw [r, c]
    simp only [if_true, pow_two]
    ring
  · simp [hh, h0]
theorem sum_square {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] (t : Ω → ℤ) (h0 : ∑ ω, t ω = 0) (a : ι → ℤ)
    (ha : ∀ h, a h ^ 2 = 1) : Fintype.card Ω * ∑ om : ι → Ω, (∑ h, a h * t (om h)) ^ 2 =
      Fintype.card ι * ((∑ ω, t ω ^ 2) * Fintype.card (ι → Ω)) := by
  have e (om : ι → Ω) : (∑ h, a h * t (om h)) ^ 2 = ∑ h, ∑ h', a h * a h' * (t (om h) * t (om h')) := by
    rw [pow_two, sum_mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [e]
  rw [sum_comm, mul_sum, ← card_univ (α := ι), ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_comm, mul_sum, sum_eq_single h (fun h' _ n => ?_) (by simp)]
  · rw [← mul_sum, mul_left_comm, sum_pair t h0, if_pos rfl, ← pow_two, ha, one_mul]
  · rw [← mul_sum, mul_left_comm, sum_pair t h0, if_neg n.symm, mul_zero]
theorem sum_sign {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι) : ∑ ε : ι → Bool, sign (ε g) = 0 := by
  refine sum_involution (fun ε _ i => !ε i) (fun ε _ => ?_) (fun ε _ _ e => ?_) (fun _ _ => mem_univ _) fun ε _ => ?_
  · cases h : ε g <;> simp [sign, h]
  · have := congrFun e g; simp at this
  · funext i; simp
theorem sum_tv : ∑ ω : Om, tv ω = 0 := by
  have h := Equiv.sum_comp (Equiv.prodCongr flipE (Equiv.refl (Fin 7 → Bool))) tv
  have e (ω : Om) : tv (Equiv.prodCongr flipE (Equiv.refl _) ω) = -tv ω := tv_flip ω.1 ω.2
  simp only [e, sum_neg_distrib] at h
  linarith
theorem mixer_sq (r c : Fin 11264) : Moulin.mixer r c ^ 2 = 1 := by
  unfold Moulin.mixer paley
  split_ifs <;> norm_num
theorem blocks_sum {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] (g : ι) (f : (ι → Ω) → ℤ) :
    ∑ β : (ι → Bool) × (ι → Ω), sign (β.1 g) * f β.2 = 0 ∧
    ∑ β : (ι → Bool) × (ι → Ω), (sign (β.1 g) * f β.2) ^ 2 = Fintype.card (ι → Bool) * ∑ om, f om ^ 2 := by
  have s (b : Bool) : sign b ^ 2 = 1 := by cases b <;> rfl
  constructor
  · rw [Fintype.sum_prod_type]
    dsimp only
    rw [← sum_mul_sum, sum_sign, zero_mul]
  · simp only [mul_pow, s, one_mul]
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [sum_const, card_univ, nsmul_eq_mul]
theorem moments : Moments := fun g => by
  obtain ⟨m1, m2⟩ := blocks_sum g fun om : Fin 11264 → Om => ∑ h, Moulin.mixer g h * tv (om h)
  refine ⟨m1, m2.trans ?_⟩
  have h := sum_square tv sum_tv (Moulin.mixer g) (mixer_sq g)
  have v := sum_four_tv_sq
  simp only [mul_pow, ← mul_sum] at v
  have c : (Fintype.card Om : ℤ) = 2 ^ 21 := by simp [Fintype.card_prod]
  rewrite [c, Fintype.card_fin] at h
  rewrite [Fintype.card_prod (Fin 11264 → Bool) (Fin 11264 → Source), Nat.cast_mul]
  generalize (Fintype.card (Fin 11264 → Om) : ℤ) = N at h ⊢
  generalize (Fintype.card (Fin 11264 → Bool) : ℤ) = M
  generalize ∑ om : Fin 11264 → Om, (∑ h, Moulin.mixer g h * tv (om h)) ^ 2 = S at h ⊢
  generalize ∑ ω : Om, tv ω ^ 2 = V at h v
  have hV : V = 2 ^ 19 * 167767695 := by simp only [V4] at v; push_cast at v; omega
  have hS : S = variance * N := by
    subst hV
    simp only [variance]
    push_cast at h ⊢
    omega
  rw [hS]; ring
end Moulin.Rejection.Bridge
