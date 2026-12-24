import LowerBounds.Joint.Main

/-! # The bounds on shares and votes are met, and their hypotheses are needed

* `replicated_tight`: replicated sharing has exactly `C(N, T-1)` pieces.
* `slack_tight`: a key that is a sum of two signs meets the bound in variance; `wrap_hides`: uniform shares that wrap
  hide the key in full.
* `uniform_pair_tight`: uniform pieces have an exact key-free simulation and pass with the share of the box in the group.
* `additive_no_slack`: at `T = N` one share each needs no slack, so `T < N` is needed.
* `three_shares_slack_two`: 2 of 3 with one share each over `ℤ`, at slack 2; `three_shares_leak`: at slack 1, with a leak.
* `repeat_hides`: two answers to one challenge on one nonce never give the key, so spread challenges are needed.
* `blame_ranges`: at `N = 3 f + 1`, `T = 2 f + 1`, blame fails from `f = 2` on.

`Witness/Limits.lean` holds the cases that lie just outside the claims. -/

open Finset Function

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint.Witness

/-- One piece for each set `J` of `T - 1` parties, held by all others: both hypotheses of `ClaimPieces` hold. -/
theorem replicated_tight (N T : ℕ) (hT : 1 ≤ T) :
    (∀ S : Finset (Fin N), #S = T → ∀ J : {J : Finset (Fin N) // #J = T - 1}, (S ∩ J.1ᶜ).Nonempty) ∧
    (∀ J : Finset (Fin N), #J = T - 1 → ∃ p : {J : Finset (Fin N) // #J = T - 1}, Disjoint J p.1ᶜ) ∧
    Fintype.card {J : Finset (Fin N) // #J = T - 1} = N.choose (T - 1) := by
  refine ⟨fun S c J => ?_, fun J c => ⟨⟨J, c⟩, disjoint_compl_right⟩, by simp⟩
  obtain ⟨i, hi, hn⟩ := exists_mem_notMem_of_card_lt_card (s := J.1) (t := S) (by rw [J.2, c]; omega)
  exact ⟨i, mem_inter.2 ⟨hi, mem_compl.2 hn⟩⟩

/-- A fair sign. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- The key `x₀ + x₁` keeps half of its variance 2 under any estimate from one sign, and each sign has variance 1:
`√2 = √(1/2) (1 + 1)`. -/
theorem slack_tight : let w : Bool × Bool → ℝ := fun _ => 1 / 4
    IsProb w ∧ variance w (fun ω => sgn ω.1 + sgn ω.2) = 2 ∧
    (∀ a b : ℝ, (1 - 1 / 2) * 2 ≤ ∑ ω, w ω * (sgn ω.1 + sgn ω.2 - (a + b * sgn ω.1)) ^ 2) ∧
    (∀ a b : ℝ, (1 - 1 / 2) * 2 ≤ ∑ ω, w ω * (sgn ω.1 + sgn ω.2 - (a + b * sgn ω.2)) ^ 2) ∧
    variance w (fun ω => sgn ω.1) = 1 ∧ variance w (fun ω => sgn ω.2) = 1 := by
  refine ⟨⟨fun _ => by norm_num, by simp⟩, ?_, fun a b => ?_, fun a b => ?_, ?_, ?_⟩ <;>
    simp only [variance, Fintype.sum_prod_type, Fintype.sum_bool, sgn, if_true, Bool.false_eq_true, if_false]
  · norm_num
  · nlinarith [sq_nonneg a, sq_nonneg (b - 1)]
  · nlinarith [sq_nonneg a, sq_nonneg (b - 1)]
  · norm_num
  · norm_num

/-- Two shares modulo 3 of the key 0 or 1, each uniform: no test on one share tells the keys apart, though the widths are
2 and the keys differ by 1. The shares wrap, and the conclusion of `ClaimSlackTest` fails. -/
theorem wrap_hides : let p : ℕ → Fin 3 × Fin 3 → ℝ := fun s ω => if (ω.1.1 + ω.2.1) % 3 = s then 1 / 3 else 0
    IsProb (p 0) ∧ IsProb (p 1) ∧ Close 0 (p 0) (p 1) (fun ω => ω.1.1) ∧ Close 0 (p 0) (p 1) (fun ω => ω.2.1) ∧
    ∀ s < 2, ∀ ω, 0 < p s ω → ∃ k : ℤ, ((ω.1.1 : ℝ) + ω.2.1) = s + 3 * k := by
  refine ⟨⟨fun ω => by positivity, ?_⟩, ⟨fun ω => by positivity, ?_⟩, fun φ _ => ?_, fun φ _ => ?_, fun s _ ω h => ?_⟩
  · simp [Fintype.sum_prod_type, Fin.sum_univ_three]; norm_num
  · simp [Fintype.sum_prod_type, Fin.sum_univ_three]; norm_num
  · simp [Fintype.sum_prod_type, Fin.sum_univ_three]
  · simp [Fintype.sum_prod_type, Fin.sum_univ_three]; ring
  · have e : (ω.1.1 + ω.2.1) % 3 = s := by by_contra c; simp [c] at h
    refine ⟨((ω.1.1 + ω.2.1) / 3 : ℕ), ?_⟩
    exact_mod_cast (show ω.1.1 + ω.2.1 = s + 3 * ((ω.1.1 + ω.2.1) / 3) by omega)

/-- The shares `ρ₁` and `ρ₀ - ρ₁` over `ℤ`: a sharing for 2 of 2 with slack 1. -/
theorem additive_no_slack : let row : Fin 2 → Fin 2 → ℤ := ![![0, 1], ![1, -1]]
    (∀ S : Finset (Fin 2), #S = 2 → ∃ lam : Fin 2 → ℤ, ∑ i ∈ S, lam i • row i = Pi.single 0 1) ∧
    ∀ J : Finset (Fin 2), #J = 2 - 1 → ∃ κ : Fin 2 → ℤ, κ 0 = 1 ∧ ∀ i ∈ J, row i ⬝ᵥ κ = 0 := by
  refine ⟨fun S c => ⟨1, ?_⟩, fun J c => ?_⟩
  · revert S; decide
  · refine ⟨![1, if 0 ∈ J then 0 else 1], rfl, ?_⟩
    revert J; decide

/-- The shares `ρ₀ + ρ₁`, `ρ₀ - ρ₁` and `ρ₁` over `ℤ`, for 2 of 3, meet the hypotheses of `ClaimRingOneShare` with slack 2. -/
theorem three_shares_slack_two : let row : Fin 3 → Fin 2 → ℤ := ![![1, 1], ![1, -1], ![0, 1]]
    (∀ S : Finset (Fin 3), #S = 2 → ∃ lam : Fin 3 → ℤ, ∑ i ∈ S, lam i • row i = Pi.single 0 2) ∧
    ∀ J : Finset (Fin 3), #J = 2 - 1 → ∃ κ : Fin 2 → ℤ, κ 0 = 1 ∧ ∀ i ∈ J, row i ⬝ᵥ κ = 0 := by
  refine ⟨fun S c => ⟨if 2 ∉ S then ![1, 1, 0] else if 1 ∉ S then ![2, 0, -2] else ![0, 2, 2], ?_⟩, fun J c => ?_⟩
  · revert S; decide
  · refine ⟨![1, if 0 ∈ J then -1 else if 1 ∈ J then 1 else 0], rfl, ?_⟩
    revert J; decide

/-- The shares `ρ₁`, `ρ₀ + ρ₁` and `ρ₀ + 2 ρ₁` over `ℤ` give 2 of 3 with slack 1, and the third share shows `ρ₀` modulo 2. -/
theorem three_shares_leak : let row : Fin 3 → Fin 2 → ℤ := ![![0, 1], ![1, 1], ![1, 2]]
    (∀ S : Finset (Fin 3), #S = 2 → ∃ lam : Fin 3 → ℤ, ∑ i ∈ S, lam i • row i = Pi.single 0 1) ∧
    ∀ ρ : Fin 2 → ℤ, row 2 ⬝ᵥ ρ ≡ ρ 0 [ZMOD 2] := by
  refine ⟨fun S c => ⟨if 2 ∉ S then ![-1, 1, 0] else if 1 ∉ S then ![-2, 0, 1] else ![0, 2, -1], ?_⟩, fun ρ => ?_⟩
  · revert S; decide
  · exact Int.modEq_iff_dvd.2 ⟨-ρ 1, by simp [dotProduct, Fin.sum_univ_two]⟩

/-- Two answers `Y + c s` with one nonce and one challenge: no weights give the key. -/
theorem repeat_hides {F : Type} [Field F] (c : F) :
    ¬ ∃ wt : Fin 2 → F, ∀ (Y : Fin 1 → F) (s : F), ∑ j, wt j • (∑ k, (1 : F) • Y k + c • s) = s := by
  rintro ⟨wt, h⟩
  simpa using h (fun _ => -c) 1

/-- At `N = 3 f + 1` and `T = 2 f + 1`, blame works for `f = 1` and fails for `f ≥ 2`. -/
theorem blame_ranges (f : ℕ) : (2 * f + 1) + 2 * f ≤ (3 * f + 1) + 1 ↔ f ≤ 1 := by omega

/-- At 67 of 100, a leader with 66 shares completes 34 messages in one slot. -/
theorem slots_100 : (100 - 66) / (67 - 66) = 34 := by norm_num

/-- Uniform pieces, and a test that passes every response in the box. -/
noncomputable def uniformPair {G K : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype K] (key : K → ℝ)
    (hk : IsProb key) (shift : K → G) (box : Finset G) : LocalPair G K Unit where
  key := key
  key_prob := hk
  shift := shift
  rest _ := 0
  box := box
  pass a ω := if ω.1 + ω.2.1 + 0 + shift a ∈ box then 1 / Fintype.card G * (1 / Fintype.card G) else 0
  pass_nonneg _ _ := by split_ifs <;> positivity
  indep _ := ⟨fun _ => 1, fun _ _ => 1 / Fintype.card G, fun _ _ => 1 / Fintype.card G, ⟨by simp, by simp⟩,
    fun _ => ⟨⟨fun _ => by positivity, by simp⟩, ⟨fun _ => by positivity, by simp⟩⟩,
    fun _ _ _ => by rw [one_mul]; split_ifs; exacts [le_rfl, by positivity]⟩
  short _ _ _ _ h := by by_contra c; exact h (if_neg c)

/-- Both coalitions are simulated exactly, and the pass rate is the share of the box in the group: `ClaimNoKeyFreeExact` is
met with equality when the shifts generate the group. -/
theorem uniform_pair_tight {G K : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype K] (key : K → ℝ)
    (hk : IsProb key) (shift : K → G) (box : Finset G) (see : G × G × Unit → G) :
    (uniformPair key hk shift box).err see
      (fun _ _ u => if u ∈ box then 1 / Fintype.card G * (1 / Fintype.card G) else 0) = 0 ∧
    (uniformPair key hk shift box).rate * Fintype.card G = box.card := by
  refine ⟨by simp [LocalPair.err, LocalPair.resp, uniformPair], ?_⟩
  have c : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e : ∀ a, ∑ ω, (uniformPair key hk shift box).pass a ω = box.card / Fintype.card G := fun a => by
    simp only [uniformPair, Fintype.sum_prod_type, Fintype.sum_unique]
    rw [sum_congr rfl fun x _ => (Equiv.sum_comp (Equiv.subRight (x + shift a)) _).symm]
    simp only [Equiv.subRight_apply, show ∀ x y : G, x + (y - (x + shift a)) + 0 + shift a = y from
      fun x y => by abel, sum_ite_mem, univ_inter, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  rw [LocalPair.rate, sum_congr rfl fun a _ => by rw [e], ← sum_mul]
  simp only [uniformPair, hk.2]; field_simp

end LowerBounds.Joint.Witness
