import Rime.Proof.Figures.Samp
open Common Shared
noncomputable section
namespace Rime.Constants
open Classical Finset Function Shared.Games Shared.GamesRime Real
open scoped ENNReal
variable {α β γ : Type} {K n m : ℕ}

theorem ite_eq_prod (u v : Fin K → α) {_ : Decidable (u = v)} (c : ℝ≥0∞) : (if u = v then c else 0) = c * ∏ k, if u k = v k then 1 else 0 := by
  rw [prod_ite_zero, prod_const_one]
  simp only [mem_univ, forall_const, ← funext_iff]
  split_ifs <;> simp

theorem each_restrict (p : PMF α) {e : Fin K → Fin n} (he : Injective e) :
    (each n fun _ => p).map (· ∘ e) = each K fun _ => p := by
  ext v
  let g (j : Fin n) (a : α) : ℝ≥0∞ := p a * ∏ k ∈ univ.filter (e · = j), if v k = a then 1 else 0
  have h1 : ∀ ω : Fin n → α, (if v = ω ∘ e then each n (fun _ => p) ω else 0) = ∏ j, g j (ω j) := fun ω => by
    rw [ite_eq_prod, each_apply, prod_mul_distrib, ← prod_fiberwise univ e]
    exact congrArg _ (prod_congr rfl fun j _ => prod_congr rfl fun k hk => by rw [comp_apply, (mem_filter.1 hk).2])
  have h2 : ∀ j, ∑' a, g j a = ∏ k ∈ univ.filter (e · = j), p (v k) := fun j => by
    by_cases h : ∃ k, e k = j
    · obtain ⟨k, rfl⟩ := h
      have : univ.filter (e · = e k) = {k} := by ext i; simp [he.eq_iff]
      simp only [g, this, prod_singleton]
      rw [tsum_eq_single (v k) fun a ha => by rw [if_neg (Ne.symm ha), mul_zero], if_pos rfl, mul_one]
    · have : univ.filter (e · = j) = ∅ := filter_eq_empty_iff.2 fun k _ hk => h ⟨k, hk⟩
      simp only [g, this, prod_empty, mul_one, PMF.tsum_coe]
  rw [PMF.map_apply]
  refine (tsum_congr fun ω => (ite_eq_prod _ _ _).trans ((ite_eq_prod _ _ _).symm.trans (h1 ω))).trans ?_
  rw [Join.tsum_prod_pi g, prod_congr rfl fun j _ => h2 j, prod_fiberwise, each_apply]

theorem each_zip (p : PMF α) (q : PMF β) (f : α → β → γ) :
    ((each K fun _ => p).bind fun a => (each K fun _ => q).map fun b k => f (a k) (b k)) =
      each K fun _ => p.bind fun a => q.map (f a) := by
  ext v
  simp only [PMF.bind_apply, PMF.map_apply, each_apply, ite_eq_prod, ← prod_mul_distrib]
  rw [← Join.tsum_prod_pi]
  refine tsum_congr fun a => ?_
  rw [Join.tsum_prod_pi fun k b => q b * if v k = f (a k) b then 1 else 0, ← prod_mul_distrib]
  simp only [mul_ite, mul_one, mul_zero]

theorem dithers : Dithers := fun K i hi h => by
  let e₁ (k : Fin K) : Fin (5 * 256) := ⟨i k % 1280, by omega⟩
  let e₂ (k : Fin K) : Fin (6 * 256) := ⟨i k % 1280, by omega⟩
  have h₁ : Injective e₁ := fun a b e => hi (by have := congrArg Fin.val e; have := h a; have := h b; simp only [e₁] at *; omega)
  have h₂ : Injective e₂ := fun a b e => hi (by have := congrArg Fin.val e; have := h a; have := h b; simp only [e₂] at *; omega)
  have := each_zip (K := K) (gauss √(2 ^ 32 - 16)) (gauss √(2 ^ 28)) fun a b => 2 ^ 12 * a + b
  rw [← each_restrict _ h₁, ← each_restrict (gauss √(2 ^ 28)) h₂, PMF.bind_map] at this
  refine Eq.trans ?_ this
  show (PMF.bind _ fun a => PMF.bind _ fun b => PMF.pure (a, b)).map _ = _
  rw [PMF.map_bind]
  refine congrArg _ (funext fun a => ?_)
  rw [comp_apply, PMF.map_comp, PMF.map_bind]
  simp only [PMF.pure_map]
  rfl

theorem lines_K : ∀ ℓ ∈ lines, ℓ.K + 4 ≤ 1280 := by decide
theorem dithered : Dithered := fun ℓ hℓ pick => by
  have h := (samples.1 _ _ (.inr (.inr rfl))).2
  have e₁ : (((2 ^ 32 - 16 : ℕ) : ℝ) / (1 : ℕ)) = 2 ^ 32 - 16 := by norm_num
  have e₂ : (((2 ^ 28 : ℕ) : ℝ) / (1 : ℕ)) = 2 ^ 28 := by norm_num
  rw [e₁, e₂] at h
  rw [← dithers ℓ.K (fun k => live ℓ.K pick k) (fun a b e => live_injective _ _ (Fin.ext e))
    fun k => (live ℓ.K pick k).2.trans_le (lines_K ℓ hℓ)]
  exact (moment_map_le (by norm_num) _ _ _).trans h
end Rime.Constants
