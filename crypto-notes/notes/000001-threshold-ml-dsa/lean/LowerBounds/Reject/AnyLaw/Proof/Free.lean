import LowerBounds.Reject.AnyLaw.Proof.FreeParty
import LowerBounds.Reject.Proof.Chain
/-! # The chain over all parties, for pieces of any distribution

The parties turn corrupt one after another, each redrawing its state to raise the chance of a pass. The bounds for one
party multiply. -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw
open MeasureTheory ProbabilityTheory Real Set Function
open scoped ENNReal NNReal

namespace Free
variable {T : ℕ} {D U G : Type} [MeasurableSpace D] [MeasurableSpace U] [MeasurableSpace G] [AddCommGroup G]
  {M : Test T D U G}

/-- The play in which the first `k` parties follow `x` and the others are honest. -/
def upto {X : Type} (k : ℕ) (x : Fin T → D → Set X) : Fin T → D → Set X :=
  fun i => if i.val < k then x i else fun _ => univ

omit [MeasurableSpace D] in
theorem upto_succ {X : Type} (j : Fin T) (x : Fin T → D → Set X) (y : D → Set X) :
    upto (j + 1) (update x j y) = update (upto j x) j y := by
  funext i
  by_cases h : i = j
  · subst h; simp [upto]
  · have : i.val ≠ j.val := fun e => h (Fin.ext e)
    simp only [upto, update_of_ne h, show i.val < j.val + 1 ↔ i.val < j.val by omega]

theorem allowed_upto (h : M.Ok) {x : Fin T → D → Set (U × G)} (hx : ∀ i, M.Allowed i (x i)) (k : ℕ) (i : Fin T) :
    M.Allowed i (upto k x i) := by
  unfold upto; split_ifs
  exacts [hx i, allowed_honest h i]

omit [AddCommGroup G] in
theorem allowed_update {x : Fin T → D → Set (U × G)} (hx : ∀ i, M.Allowed i (x i)) {j : Fin T} {y : D → Set (U × G)}
    (hy : M.Allowed j y) (i : Fin T) : M.Allowed i (update x j y i) := by
  by_cases h : i = j
  · subst h; rwa [update_self]
  · rw [update_of_ne h]; exact hx i

/-- Bounds for one party, with an error, multiply along the chain. -/
theorem pass_le_prod [MeasurableAdd₂ G] (ht : M.Ok) {ρ : Fin T → ℝ} {lam ε : ℝ} (hρ : ∀ j, 0 ≤ ρ j) (hlam : 0 ≤ lam)
    (hε : 0 ≤ ε) (hlt : lam * ε < 1) (hk : M.KeyFree ε)
    (hstep : ∀ j B S, (∀ i, M.Allowed i (B i)) → (B j = fun _ => univ) → Measurable S →
      M.pass B ≤ ENNReal.ofReal (ρ j) * ∫⁻ d, best M B j d ∂M.data + ENNReal.ofReal lam * M.simError j B S) :
    M.passHonest ≤ ENNReal.ofReal (∏ j, ρ j / (1 - lam * ε)) := by
  classical
  let P : ℕ → (Fin T → D → Set (U × G)) → ℝ := fun k x =>
    if (∀ i, M.Allowed i (x i)) ∧ M.passHonest ≤ M.pass (upto k x) then (M.pass (upto k x)).toReal else 0
  have hP : ∀ k x, 0 ≤ P k x ∧ P k x ≤ 1 := fun k x => by
    simp only [P]; split_ifs with h
    · exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using pass_le_one ht (allowed_upto ht h.1 k))⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have fin : ∀ {B}, (∀ i, M.Allowed i (B i)) → M.pass B ≠ ∞ := fun hB =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (pass_le_one ht hB)
  have main := chain_holds T (D → Set (U × G)) (fun j => {y | M.Allowed j y}) P ρ (fun j x => ε * P j x) lam ε
    (fun j => ⟨fun _ => univ, allowed_honest ht j⟩) hP hρ hlam hlt ?_ (fun _ _ _ => le_rfl) (fun _ _ => univ) (allowed_honest ht)
  · have e : upto 0 (fun (_ : Fin T) (_ : D) => (univ : Set (U × G))) = fun _ _ => univ := by funext i; simp [upto]
    simp only [P, e] at main
    rw [if_pos ⟨allowed_honest ht, le_rfl⟩] at main
    rw [Test.passHonest, ← ENNReal.ofReal_toReal (fin (allowed_honest ht))]
    exact ENNReal.ofReal_le_ofReal main
  intro j x hx
  set S := ⨆ y : {y | M.Allowed j y}, P (j + 1) (update x j y)
  have hS : 0 ≤ S := Real.iSup_nonneg fun y => (hP _ _).1
  by_cases h0 : M.passHonest ≤ M.pass (upto j x)
  swap
  · have : P j x = 0 := if_neg fun h => h0 h.2
    rw [this]; have := hρ j; positivity
  have hB := allowed_upto ht hx j
  have hj : upto j x j = fun _ => univ := by simp [upto]
  have key : ∀ y, M.Allowed j y → M.passHonest ≤ M.pass (update (upto j x) j y) →
      M.pass (update (upto j x) j y) ≤ ENNReal.ofReal S := fun y hy h => by
    have h1 : P (j + 1) (update x j y) ≤ S :=
      le_ciSup (f := fun y : {y | M.Allowed j y} => P (j + 1) (update x j y))
        ⟨1, by rintro _ ⟨y, rfl⟩; exact (hP _ _).2⟩ ⟨y, hy⟩
    simp only [P, upto_succ] at h1
    rw [if_pos ⟨allowed_update hx hy, h⟩] at h1
    rw [← ENNReal.ofReal_toReal (fin (allowed_update hB hy))]
    exact ENNReal.ofReal_le_ofReal h1
  have hbest : ∫⁻ d, best M (upto j x) j d ∂M.data ≤ ENNReal.ofReal S := by
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    obtain ⟨y, hy, h⟩ := reach_best ht hB j (η := η) (by exact_mod_cast hη.ne')
    refine h.trans (add_le_add_left ?_ _)
    rcases le_total M.passHonest (M.pass (update (upto j x) j y)) with h1 | h1
    · exact key y hy h1
    · have := key _ (allowed_honest ht j) (by rwa [← hj, update_eq_self])
      rw [← hj, update_eq_self] at this
      exact h1.trans (h0.trans this)
  obtain ⟨S', hS', herr⟩ := hk j _ hB hj
  rw [max_eq_right h0] at herr
  have h := (hstep j _ S' hB hj hS').trans (add_le_add (mul_le_mul_right hbest _) (mul_le_mul_right herr _))
  have e : P j x = (M.pass (upto j x)).toReal := if_pos ⟨hx, h0⟩
  have hp := (hP j x).1
  have := hρ j
  rw [← ENNReal.ofReal_toReal (fin hB), ← e, ← ENNReal.ofReal_mul hε, ← ENNReal.ofReal_mul hlam,
    ← ENNReal.ofReal_mul (hρ j), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  exact h

end Free

theorem free_of (h1 : WeightedMean) (h2 : Reached) : FreeInputs := by
  intro T D U G _ _ _ _ _ _ M ε δ b ht hε hk hδ hδ1 hx hb
  set x := gain ε δ with hxd
  have hx0 : 0 < x := mul_pos (sqrt_pos.2 hε) (by positivity)
  have hx1 : 0 < 1 - x := sub_pos.2 hx
  have fin : ∀ j, min (b j) 1 ≠ ∞ := fun j => ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hl : (1 + 1 / √δ) ^ 2 / x * ε = x := by
    have : (1 + 1 / √δ) ^ 2 * ε = x ^ 2 := by rw [hxd, gain, mul_pow, sq_sqrt hε.le]; ring
    rw [div_mul_eq_mul_div, this]; field_simp
  have main := Free.pass_le_prod ht (ρ := fun j => 1 / (1 - x) * (min (b j) 1).toReal) (fun j => by positivity)
    (by positivity) hε.le (hl.trans_lt hx) hk fun j B S hB hj hS => Free.step h1 h2 ht hB hj hδ hδ1 hx0 hx
      (fun d => by rw [ENNReal.ofReal_toReal (fin j)]; exact le_min (hb j d) (Free.low_le_one ht.1 j d hδ hδ1)) hS
  refine (mul_le_mul_right main _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), hl, pow_mul, ← Fin.prod_const, ← Finset.prod_mul_distrib,
    ENNReal.ofReal_prod_of_nonneg fun j _ => by positivity]
  refine Finset.prod_le_prod' fun j _ => ?_
  rw [show (1 - x) ^ 2 * (1 / (1 - x) * (min (b j) 1).toReal / (1 - x)) = (min (b j) 1).toReal by field_simp,
    ENNReal.ofReal_toReal (fin j)]
  exact min_le_left _ _

end LowerBounds.Reject.AnyLaw
