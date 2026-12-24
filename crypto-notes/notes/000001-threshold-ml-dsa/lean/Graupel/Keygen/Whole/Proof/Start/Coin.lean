import Graupel.Keygen.Whole.Statement.Claim
import Common.Tools.Given
/-! # Key generation: the coin that gives the two seeds -/
noncomputable section
namespace Graupel.Keygen.Whole.Start
open Classical Finset Function Common
open Checks (P')
open scoped ENNReal

section
variable {Ω K : Type} (p : PMF Ω) (f : Ω → K)
theorem map_apply_event (k : K) : p.map f k = p.toOuterMeasure {x | f x = k} := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]; rfl
/-- A draw splits into its image under f and a draw given the image. -/
theorem mean_split (G : K → Ω → ℝ≥0∞) :
    mean p (fun x => G (f x) x) = mean (p.map f) fun k => mean (given p fun x => f x = k) (G k) := by
  have e (k : K) : p.map f k * mean (given p fun x => f x = k) (G k) = mean p fun x => if f x = k then G k x else 0 := by
    rw [map_apply_event]
    convert mul_mean_given p (fun x => f x = k) (G k)
  rw [mean, mean, tsum_congr e]
  simp only [mean]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun x => ?_
  rw [ENNReal.tsum_mul_left, tsum_eq_single (f x) fun k hk => if_neg hk.symm, if_pos rfl]
theorem given_given {A B : Ω → Prop} (h : ∃ x ∈ p.support, A x ∧ B x) : given (given p A) B = given p fun x => A x ∧ B x := by
  obtain ⟨x, m, a, b⟩ := h
  have hA : p.toOuterMeasure {x | A x} ≠ 0 := event_ne_zero_iff.2 ⟨x, a, m⟩
  have hAB : p.toOuterMeasure {x | A x ∧ B x} ≠ 0 := event_ne_zero_iff.2 ⟨x, ⟨a, b⟩, m⟩
  have e : p.toOuterMeasure {x | A x} * (given p A).toOuterMeasure {x | B x} = p.toOuterMeasure {x | A x ∧ B x} := by
    rw [← mean_ind (given p A), mul_mean_given, ← mean_ind]
    exact congrArg _ (funext fun y => by by_cases A y <;> simp [*])
  have hB : (given p A).toOuterMeasure {x | B x} ≠ 0 := fun z => hAB (by rw [← e, z, mul_zero])
  refine PMF.ext fun y => ?_
  rw [given_apply hB, given_apply hA, given_apply hAB, ← e,
    ENNReal.mul_inv (.inl hA) (.inl (event_ne_top _ _))]
  by_cases A y <;> by_cases B y <;> simp [*, mul_assoc]
/-- Two images in turn, and a draw given both. -/
theorem mean_split₂ {K' : Type} (f' : Ω → K') (G : K → K' → Ω → ℝ≥0∞) :
    mean p (fun x => G (f x) (f' x) x) = mean (p.map f) fun k => mean ((given p fun x => f x = k).map f') fun k' =>
      mean (given p fun x => f x = k ∧ f' x = k') (G k k') := by
  rw [mean_split p f fun k x => G k (f' x) x]
  refine mean_congr _ fun k hk => ?_
  rw [mean_split _ f' (G k)]
  refine mean_congr _ fun k' hk' => ?_
  obtain ⟨x, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 hk'
  have hA : p.toOuterMeasure {x | f x = k} ≠ 0 := map_apply_event p f k ▸ hk
  rw [given_given p (B := fun y => f' y = f' x) ⟨x, support_given_subset m, given_passes hA m, rfl⟩]
end

/-- Equal digits in base b give equal residues. -/
theorem mod_pow_eq {b x y : ℕ} (n : ℕ) (h : ∀ i < n, x / b ^ i % b = y / b ^ i % b) : x % b ^ n = y % b ^ n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih => rw [Nat.mod_pow_succ, Nat.mod_pow_succ, ih fun i l => h i (by omega), h n (by omega)]

/-- Values that a number below B and a value of γ name, with the number's residue modulo M fixed. -/
theorem encard_residue {Ω γ : Type} [Fintype γ] {B M : ℕ} (n : Ω → Fin B) (g : Ω → γ) (inj : ∀ x y, n x = n y → g x = g y → x = y)
    (S : Set Ω) (h : ∀ x ∈ S, ∀ y ∈ S, (n x).val % M = (n y).val % M) : S.encard ≤ ((B / M + 1) * Fintype.card γ : ℕ) := by
  let f (x : Ω) : Fin (B / M + 1) × γ := (⟨(n x).val / M, Nat.lt_succ_of_le (Nat.div_le_div_right (n x).isLt.le)⟩, g x)
  refine (Set.encard_le_encard_of_injOn (t := Set.univ) (f := f) (fun _ _ => trivial) fun x m y m' e => ?_).trans_eq ?_
  · have e₀ : (n x).val / M = (n y).val / M := congrArg (·.1.val) e
    exact inj x y (Fin.ext (by rw [← Nat.div_add_mod (n x).val M, e₀, h x m y m', Nat.div_add_mod])) (congrArg Prod.snd e)
  · rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_fin]

section
variable {β : Type} {b : ℕ} (v : β → Fin b)
/-- The first ten values of four rows of three, as one number in base b. -/
def number (ω : Fin 4 → Fin 3 → β) : Fin (b ^ 10) :=
  finFunctionFinEquiv fun j : Fin 10 => v (ω ⟨j / 3, by omega⟩ ⟨j % 3, by omega⟩)
theorem number_val (ω : Fin 4 → Fin 3 → β) : (number v ω).val =
    ∑ k : Fin 4, ∑ a : Fin 3, if 3 * k.val + a < 10 then (v (ω k a)).val * b ^ (3 * k.val + a) else 0 := by
  rw [number, finFunctionFinEquiv_apply]
  simp [Fin.sum_univ_succ, add_assoc]
theorem number_inj (hv : Injective v) (ω ω' : Fin 4 → Fin 3 → β) (same : number v ω = number v ω')
    (e : (ω 3 1, ω 3 2) = (ω' 3 1, ω' 3 2)) : ω = ω' := by
  have digit (j : Fin 10) : ω ⟨j / 3, by omega⟩ ⟨j % 3, by omega⟩ = ω' ⟨j / 3, by omega⟩ ⟨j % 3, by omega⟩ :=
    hv (congrFun (finFunctionFinEquiv.injective same) j)
  funext k a
  by_cases l : 3 * k.val + a < 10
  · have := digit ⟨3 * k + a, l⟩
    have ek : (3 * k.val + a) / 3 = k := by omega
    have ea : (3 * k.val + a) % 3 = a := by omega
    simpa only [ek, ea] using this
  · obtain rfl : k = 3 := Fin.ext (by have := k.isLt; have := a.isLt; show k.val = 3; omega)
    have : a = 1 ∨ a = 2 := by
      rw [Fin.ext_iff, Fin.ext_iff]; have := a.isLt; change ¬ 3 * 3 + a.val < 10 at l; show a.val = 1 ∨ a.val = 2; omega
    rcases this with rfl | rfl
    exacts [congrArg Prod.fst e, congrArg Prod.snd e]
end

theorem card_field : Fintype.card Moulin.Fp = P' := ZMod.card _
def digit (x : Moulin.Fp) : Fin P' := ⟨x.val, ZMod.val_lt x⟩
theorem card_fibre (ρ : Key) : {ω : Coin | ω.bytes 10 = ρ}.encard ≤ ((P' ^ 10 / 256 ^ 32 + 1) * (P' * P') : ℕ) := by
  have := encard_residue (M := 256 ^ 32) (number digit) (fun ω : Coin => (ω 3 1, ω 3 2))
    (number_inj digit fun _ _ e => ZMod.val_injective _ (congrArg Fin.val e)) {ω : Coin | ω.bytes 10 = ρ}
    fun ω m ω' m' => mod_pow_eq 32 fun i l => by
      rw [number_val, number_val]
      exact congrArg Fin.val (congrFun (m.trans m'.symm) ⟨i, l⟩)
  rwa [Fintype.card_prod, card_field] at this

theorem ratio_le : (((P' ^ 10 / 256 ^ 32 + 1) * (P' * P') : ℕ) : ℝ≥0∞) / (P' ^ 12 : ℕ) ≤
    .ofReal (1 + 2 ^ (-182 : ℝ)) * ((256 ^ 32 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (P' ^ 12), ← ENNReal.ofReal_natCast (256 ^ 32),
    ← ENNReal.ofReal_div_of_pos (by norm_num [P']), ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), Real.rpow_neg (by norm_num), show (182 : ℝ) = (182 : ℕ) by norm_num, Real.rpow_natCast]
  exact ENNReal.ofReal_le_ofReal (by norm_num [P'])

theorem mass_le (ρ : Key) : (unif Coin).map (·.bytes 10) ρ ≤ .ofReal (1 + 2 ^ (-182 : ℝ)) * unif Key ρ := by
  have c : Fintype.card Coin = P' ^ 12 := by
    rw [Fintype.card_fun, Fintype.card_fun, card_field, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
  have k : Fintype.card Key = 256 ^ 32 := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rw [map_apply_event, ← mean_ind, unif_apply, k]
  exact (mean_unif_set _ _ (card_fibre ρ)).trans (c ▸ ratio_le)

/-- A uniform coin against a uniform ρ, the seed given ρ, and the coin given both. -/
theorem coin_le (G : Key → Key → Coin → ℝ≥0∞) :
    mean (unif Coin) (fun ω => G (ω.bytes 10) (ω.bytes 12) ω) ≤ .ofReal (1 + 2 ^ (-182 : ℝ)) *
      mean (unif Key) fun ρ => mean (seeds ρ) fun s => mean (given (unif Coin) fun ω => ω.bytes 10 = ρ ∧ ω.bytes 12 = s) (G ρ s) :=
  (mean_split₂ (unif Coin) (·.bytes 10) (·.bytes 12) G).trans_le (mean_law_le mass_le _)
end Graupel.Keygen.Whole.Start
