import LowerBounds.Votes.Statement.Tuple
import LowerBounds.Votes.Statement.OneHop
/-! The union over peers, calls and strings, and the product of independent calls. -/
noncomputable section
namespace LowerBounds.Votes.Tuple
open Classical Finset Common Function MeasureTheory
open scoped ENNReal

variable {X : Type}

theorem each_succ_eq {n : ℕ} (ρ : Fin (n + 1) → PMF X) :
    each (n + 1) ρ = (ρ 0).bind fun a => (each n fun i => ρ i.succ).map (Fin.cons a) := rfl

/-- Independent draws fall in a box with the product of the chances. -/
theorem each_box (n : ℕ) (ρ : Fin n → PMF X) (A : Fin n → Set X) :
    (each n ρ).toOuterMeasure {v | ∀ i, v i ∈ A i} = ∏ i, (ρ i).toOuterMeasure (A i) := by
  induction n with
  | zero =>
    show (PMF.pure Fin.elim0 : PMF (Fin 0 → X)).toOuterMeasure _ = _
    rw [PMF.toOuterMeasure_pure_apply]
    simp
  | succ n ih =>
    rw [each_succ_eq, PMF.toOuterMeasure_bind_apply, Fin.prod_univ_succ, (ρ 0).toOuterMeasure_apply (A 0),
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    rw [PMF.toOuterMeasure_map_apply]
    by_cases ha : a ∈ A 0
    · rw [Set.indicator_of_mem ha, ← ih (fun i => ρ i.succ) (fun i => A i.succ)]
      congr 2
      ext w
      simp [Fin.forall_fin_succ, ha]
    · simp [Set.preimage, Fin.forall_fin_succ, ha]

/-- The same for distinct coordinates `g j`, with the other coordinates free. -/
theorem each_box_inj (n : ℕ) (ρ : Fin n → PMF X) {r : ℕ} (g : Fin r → Fin n) (hg : Injective g)
    (A : Fin r → Set X) :
    (each n ρ).toOuterMeasure {v | ∀ j, v (g j) ∈ A j} = ∏ j, (ρ (g j)).toOuterMeasure (A j) := by
  let A' : Fin n → Set X := fun i => if h : ∃ j, g j = i then A h.choose else Set.univ
  have hA : ∀ j, A' (g j) = A j := by
    intro j
    have h : ∃ j', g j' = g j := ⟨j, rfl⟩
    simp only [A', dif_pos h]
    rw [hg h.choose_spec]
  have hset : {v : Fin n → X | ∀ j, v (g j) ∈ A j} = {v | ∀ i, v i ∈ A' i} := by
    ext v
    show (∀ j, v (g j) ∈ A j) ↔ ∀ i, v i ∈ A' i
    constructor
    · intro hv i
      by_cases h : ∃ j, g j = i
      · obtain ⟨j, rfl⟩ := h
        rw [hA]
        exact hv j
      · simp only [A', dif_neg h, Set.mem_univ]
    · intro hv j
      rw [← hA]
      exact hv _
  rw [hset, each_box, ← prod_subset (subset_univ (univ.image g)), prod_image (fun a _ b _ h => hg h)]
  · exact prod_congr rfl fun j _ => by rw [hA]
  · intro i _ hi
    have h : ¬ ∃ j, g j = i := fun ⟨j, hj⟩ => hi (mem_image.2 ⟨j, mem_univ _, hj⟩)
    simp only [A', dif_neg h]
    exact (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)

/-! ## Counting strings -/

/-- Bit strings of at most `B` bits. -/
def strs (B : ℕ) : Finset (List Bool) :=
  (range (B + 1)).biUnion fun l => univ.image (List.ofFn : (Fin l → Bool) → List Bool)

theorem mem_strs {B : ℕ} {x : List Bool} : x ∈ strs B ↔ x.length ≤ B := by
  simp only [strs, mem_biUnion, mem_range, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨l, hl, f, rfl⟩
    rw [List.length_ofFn]
    omega
  · intro h
    exact ⟨x.length, by omega, x.get, List.ofFn_get x⟩

/-- A sum over strings of a function of the length. -/
theorem sum_strs (B : ℕ) (F : ℕ → ℕ) : ∑ x ∈ strs B, F x.length = ∑ l ∈ range (B + 1), 2 ^ l * F l := by
  rw [strs, sum_biUnion]
  · refine sum_congr rfl fun l _ => ?_
    rw [sum_image (fun f _ g _ h => List.ofFn_injective h)]
    simp [List.length_ofFn]
  · intro l _ l' _ hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro x h1 h2
    simp only [mem_image, mem_univ, true_and] at h1 h2
    obtain ⟨f, rfl⟩ := h1
    obtain ⟨f', hf'⟩ := h2
    apply hne
    have := congrArg List.length hf'
    simpa [List.length_ofFn] using this.symm

/-- Lists of `r` bit strings with at most `B` bits in all. -/
def tuples (r B : ℕ) : Finset (Fin r → List Bool) :=
  (Fintype.piFinset fun _ => strs B).filter fun u => ∑ j, (u j).length ≤ B

theorem mem_tuples {r B : ℕ} {u : Fin r → List Bool} : u ∈ tuples r B ↔ ∑ j, (u j).length ≤ B := by
  simp only [tuples, mem_filter, Fintype.mem_piFinset, mem_strs]
  exact ⟨fun h => h.2, fun h => ⟨fun j => (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)).trans h, h⟩⟩

theorem sum_choose_up (B r : ℕ) : ∑ l ∈ range (B + 1), (r + l).choose r = (B + r + 1).choose (r + 1) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [sum_range_succ, ih, show B + 1 + r + 1 = (B + r + 1) + 1 by omega, Nat.choose_succ_succ' (B + r + 1) r,
      show r + (B + 1) = B + r + 1 by omega, add_comm]

theorem sum_choose_range (B r : ℕ) : ∑ l ∈ range (B + 1), (B - l + r).choose r = (B + r + 1).choose (r + 1) := by
  rw [← sum_choose_up, ← sum_range_reflect]
  refine sum_congr rfl fun l hl => ?_
  rw [mem_range] at hl
  congr 1
  omega

/-- There are at most `2^B C(B + r, r)` lists of `r` strings with `B` bits in all. -/
theorem card_tuples (r B : ℕ) : (tuples r B).card ≤ 2 ^ B * (B + r).choose r := by
  induction r generalizing B with
  | zero =>
    have : (tuples 0 B).card ≤ 1 := card_le_one.2 fun a _ b _ => funext fun i => i.elim0
    simpa using this.trans (Nat.one_le_two_pow)
  | succ r ih =>
    have sub : tuples (r + 1) B ⊆ (strs B).biUnion fun x =>
        (tuples r (B - x.length)).image fun v : Fin r → List Bool => (Fin.cons x v : Fin (r + 1) → List Bool) := by
      intro u hu
      rw [mem_tuples, Fin.sum_univ_succ] at hu
      rw [mem_biUnion]
      refine ⟨u 0, mem_strs.2 (by omega), mem_image.2 ⟨Fin.tail u, mem_tuples.2 ?_, Fin.cons_self_tail u⟩⟩
      simp only [Fin.tail]
      omega
    calc (tuples (r + 1) B).card
        ≤ ∑ x ∈ strs B, ((tuples r (B - x.length)).image
            fun v : Fin r → List Bool => (Fin.cons x v : Fin (r + 1) → List Bool)).card :=
          (card_le_card sub).trans card_biUnion_le
      _ ≤ ∑ x ∈ strs B, 2 ^ (B - x.length) * (B - x.length + r).choose r :=
          sum_le_sum fun x _ => card_image_le.trans (ih _)
      _ = ∑ l ∈ range (B + 1), 2 ^ l * (2 ^ (B - l) * (B - l + r).choose r) :=
          sum_strs B fun l => 2 ^ (B - l) * (B - l + r).choose r
      _ = ∑ l ∈ range (B + 1), 2 ^ B * (B - l + r).choose r := by
          refine sum_congr rfl fun l hl => ?_
          rw [mem_range] at hl
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]
      _ = 2 ^ B * (B + (r + 1)).choose (r + 1) := by
          rw [← mul_sum, sum_choose_range]
          ring_nf

/-! ## The union -/

/-- The signature that the node takes from a string: one that it computes, if any. -/
def pick {N s : ℕ} {Sig : Type} (C : Calls N s X Sig) (i : Fin N) (b : List Bool) : Option Sig :=
  if h : (C.found i b).Nonempty then some h.choose else none

/-- The nonces for which the calls `k` of the parties `g` return what the node takes from the strings `u`. -/
def box {N s r : ℕ} {Sig : Type} (C : Calls N s X Sig) (g : Fin r → Fin N) (k : Fin r → Fin s)
    (u : Fin r → List Bool) : Set (Fin N → X) :=
  {ν | ∀ j, ν (g j) ∈ {x | ∃ σ, pick C (g j) (u j) = some σ ∧ C.sig (g j) (k j) x = some σ}}

theorem claim_holds : Claim := by
  intro N s r B X Sig C peers p hp
  let S : Finset (Fin N) → Set (Fin N → X) := fun R =>
    if h : R.card = r then ⋃ k ∈ (univ : Finset (Fin r → Fin s)), ⋃ u ∈ tuples r B, box C (R.orderEmbOfFin h) k u
    else ∅
  have cover : {ν | C.ReadsFrom peers r B ν} ⊆ ⋃ R ∈ peers.powersetCard r, S R := by
    rintro ν ⟨R, hR, hc, hB, hread⟩
    refine Set.mem_biUnion (mem_coe.2 (mem_powersetCard.2 ⟨hR, hc⟩)) ?_
    simp only [S, dif_pos hc]
    let g := R.orderEmbOfFin hc
    have hg : ∀ j, (g j : Fin N) ∈ R := fun j => R.orderEmbOfFin_mem hc j
    have hne : ∀ j, (C.found (g j) (C.msg ν (g j))).Nonempty := fun j => (hread _ (hg j)).1
    have hk : ∀ j, ∃ k, C.sig (g j) k (ν (g j)) = some (hne j).choose :=
      fun j => (hread _ (hg j)).2 _ (hne j).choose_spec
    refine Set.mem_biUnion (mem_coe.2 (mem_univ fun j => (hk j).choose)) ?_
    refine Set.mem_biUnion (x := fun j => C.msg ν (g j)) (mem_coe.2 (mem_tuples.2 ?_)) ?_
    · have e : ∑ j, (C.msg ν (g j)).length = ∑ i ∈ R, (C.msg ν i).length := by
        rw [← R.image_orderEmbOfFin_univ hc, sum_image (fun a _ b _ h => g.injective h)]
      rw [e]
      exact hB
    · intro j
      exact ⟨(hne j).choose, by simp only [pick]; exact dif_pos (hne j), (hk j).choose_spec⟩
  have hbox : ∀ (g : Fin r ↪o Fin N) k u, (each N C.ρ).toOuterMeasure (box C g k u) ≤ p ^ r := by
    intro g k u
    rw [box, each_box_inj N C.ρ g g.injective]
    calc ∏ j, (C.ρ (g j)).toOuterMeasure _ ≤ ∏ _j : Fin r, p := by
          refine prod_le_prod' fun j _ => ?_
          cases h : pick C (g j) (u j) with
          | none => simp
          | some σ₀ =>
            refine le_trans (measure_mono fun x hx => ?_) (hp (g j) (k j) σ₀)
            obtain ⟨σ, hσ, hx⟩ := hx
            cases hσ
            exact hx
      _ = p ^ r := by simp
  have hS : ∀ R, (each N C.ρ).toOuterMeasure (S R) ≤ s ^ r * (2 ^ (B + 1) * (B + r).choose r) * p ^ r := by
    intro R
    by_cases h : R.card = r
    · simp only [S, dif_pos h]
      refine (measure_biUnion_finset_le _ _).trans ?_
      calc ∑ k ∈ (univ : Finset (Fin r → Fin s)), (each N C.ρ).toOuterMeasure
              (⋃ u ∈ tuples r B, box C (R.orderEmbOfFin h) k u)
          ≤ ∑ _k ∈ (univ : Finset (Fin r → Fin s)), ((tuples r B).card * p ^ r) := by
            refine sum_le_sum fun k _ => (measure_biUnion_finset_le _ _).trans ?_
            refine (sum_le_card_nsmul _ _ (p ^ r) fun u _ => hbox _ k u).trans (le_of_eq ?_)
            rw [nsmul_eq_mul]
        _ ≤ s ^ r * (2 ^ (B + 1) * (B + r).choose r) * p ^ r := by
            rw [sum_const, card_univ, Fintype.card_fun, nsmul_eq_mul, ← mul_assoc]
            simp only [Fintype.card_fin]
            have hc : ((tuples r B).card : ℝ≥0∞) ≤ 2 ^ (B + 1) * (B + r).choose r := by
              calc ((tuples r B).card : ℝ≥0∞) ≤ ((2 ^ B * (B + r).choose r : ℕ) : ℝ≥0∞) := by
                    exact_mod_cast card_tuples r B
                _ ≤ 2 ^ (B + 1) * (B + r).choose r := by
                    push_cast
                    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by simp)
            push_cast
            gcongr
    · simp [S, dif_neg h]
  refine ((measure_mono cover).trans (measure_biUnion_finset_le _ _)).trans ?_
  refine (sum_le_card_nsmul _ _ _ fun R _ => hS R).trans (le_of_eq ?_)
  rw [card_powersetCard, nsmul_eq_mul, bound]
  ring

/-- The bound at `2^16` calls, `2^10` attempts and `2^(-25600)` a nonce is the count of `OneHop.ways` over
`2^(25600 r)`. -/
theorem bound_ways (n r B : ℕ) :
    bound n (2 ^ 16) r B (2 ^ 10 / 2 ^ 25600) = (OneHop.ways (n + 2) r B : ℝ≥0∞) / 2 ^ (25600 * r) := by
  have hD : ((2 : ℝ≥0∞) ^ 25600)⁻¹ ^ r = ((2 : ℝ≥0∞) ^ (25600 * r))⁻¹ := by simp only [pow_mul, ENNReal.inv_pow]
  rw [bound, OneHop.ways, div_eq_mul_inv, div_eq_mul_inv, mul_pow, hD, Nat.add_sub_cancel]
  generalize ((2 : ℝ≥0∞) ^ (25600 * r))⁻¹ = D
  push_cast
  ring

theorem bytes_le {n N r B : ℕ} (h : OneHop.ways N r B * 2 ^ 40 ≤ 2 ^ (25600 * r)) (hN : n + 2 = N) :
    bound n (2 ^ 16) r B (2 ^ 10 / 2 ^ 25600) ≤ 1 / 2 ^ 40 := by
  subst hN
  rw [bound_ways]
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_div, ← ENNReal.div_eq_inv_mul]
  refine (ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp))).2 ?_
  exact_mod_cast h

end LowerBounds.Votes.Tuple
