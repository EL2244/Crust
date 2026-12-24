import SeedEngine.Proof.CheckLevel
import SeedEngine.Proof.CheckVerdict
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.FieldTheory.Finite.GaloisField

/-! # The check of one ring: rings at full size, values that pass, and controls -/
noncomputable section
namespace SeedEngine.Witness
open Finset Function Classical Common Polynomial IsLocalRing Proof Proof.Check
open scoped ENNReal

namespace Check

/-- The Galois ring of characteristic 16 over the field of `2 ^ l` elements, as Witt vectors of length four. -/
abbrev Galois (l : ℕ) : Type := TruncatedWittVector 2 4 (GaloisField 2 l)

instance fieldFintype (p l : ℕ) [Fact p.Prime] : Fintype (GaloisField p l) := Fintype.ofFinite _

instance primeModulus : Fact (Nat.Prime 8380417) := ⟨by norm_num⟩

theorem cast_pow (l i : ℕ) : (2 ^ i : Galois l) = WittVector.truncate 4 (((2 : ℕ) : WittVector 2 (GaloisField 2 l)) ^ i) := by
  rw [map_pow, map_natCast]; rfl

theorem eight_ne (l : ℕ) : (8 : Galois l) ≠ 0 := fun h => by
  have e : (2 ^ 3 : Galois l) = 0 := by rw [← h]; norm_num
  rw [cast_pow, ← RingHom.mem_ker, WittVector.mem_ker_truncate] at e
  exact one_ne_zero ((WittVector.coeff_p_pow 2 _ 3).symm.trans (e 3 (by norm_num)))

theorem sixteen_eq (l : ℕ) : (16 : Galois l) = 0 := by
  rw [show (16 : Galois l) = 2 ^ 4 by norm_num, cast_pow, ← RingHom.mem_ker, WittVector.mem_ker_truncate]
  exact fun i hi => WittVector.coeff_p_pow_eq_zero 2 _ hi.ne

instance galoisNontrivial (l : ℕ) : Nontrivial (Galois l) := ⟨8, 0, eight_ne l⟩

instance galoisLocal (l : ℕ) : IsLocalRing (Galois l) :=
  .of_surjective' _ (WittVector.truncate_surjective 2 4 (GaloisField 2 l))

/-- A map onto a field counts the residues. -/
theorem residues_of_onto {Λ K : Type} [CommRing Λ] [IsLocalRing Λ] [Field K] (φ : Λ →+* K) (h : Surjective φ) :
    residues Λ = Nat.card K := by
  rw [← Nat.card_congr (RingHom.quotientKerEquivOfSurjective h).toEquiv,
    eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective φ h)]
  rfl

theorem residues_galois {l : ℕ} (hl : l ≠ 0) : residues (Galois l) = 2 ^ l := by
  have s := WittVector.truncate_surjective 2 4 (GaloisField 2 l)
  let φ : Galois l →+* GaloisField 2 l := RingHom.liftOfSurjective _ s ⟨WittVector.constantCoeff, fun x hx =>
    (WittVector.mem_ker_truncate 4 x).1 hx 0 (by norm_num)⟩
  rw [residues_of_onto φ fun y => ⟨WittVector.truncate 4 (WittVector.teichmuller 2 y), ?_⟩, GaloisField.card 2 l hl]
  rw [RingHom.liftOfSurjective_comp_apply]
  exact WittVector.teichmuller_coeff_zero 2 y

theorem residues_field (p : ℕ) [Fact p.Prime] {l : ℕ} (hl : l ≠ 0) : residues (GaloisField p l) = p ^ l :=
  (residues_of_onto (RingHom.id _) surjective_id).trans (GaloisField.card p l hl)

/-- With sixteen residues or more there are fifteen nodes and a coin that meets none of them. -/
theorem nodes_of_residues (Λ : Type) [CommRing Λ] [IsLocalRing Λ] (h : 16 ≤ residues Λ) :
    ∃ (ν : ℕ → Λ) (z : Λ), Nodes ν ∧ ¬ Meets ν z := by
  have : Finite (ResidueField Λ) := Nat.finite_of_card_ne_zero (by unfold residues at h; omega)
  obtain ⟨e⟩ : Nonempty (Fin 16 ↪ ResidueField Λ) := by
    have := Fintype.ofFinite (ResidueField Λ)
    exact Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin, ← Nat.card_eq_fintype_card])
  choose l hl using residue_surjective (R := Λ)
  have u (m m' : ℕ) (hm : m < 16) (hm' : m' < 16) (ne : m ≠ m') : IsUnit (l (e (Fin.ofNat 16 m)) - l (e (Fin.ofNat 16 m'))) := by
    rw [isUnit_sub_iff, hl, hl]
    intro c
    have := congrArg Fin.val (e.injective c)
    simp only [Fin.val_ofNat] at this
    omega
  exact ⟨fun m => l (e (Fin.ofNat 16 m)), l (e (Fin.ofNat 16 15)), fun m hm m' hm' => u m m' (by omega) (by omega),
    fun ⟨m, hm, c⟩ => c (u 15 m (by omega) (by omega) (by omega))⟩
end Check
open Check

/-- **A Galois ring at any size.** For `l ≥ 1` this finite local ring has `2 ^ l` residues, 16 is zero in it and 8 is not. -/
theorem galoisRing (l : ℕ) (hl : l ≠ 0) : residues (Galois l) = 2 ^ l ∧ (16 : Galois l) = 0 ∧ (8 : Galois l) ≠ 0 :=
  ⟨residues_galois hl, sixteen_eq l, eight_ne l⟩

/-- **Nodes at full size.** The field of `2 ^ 256` elements, the Galois ring over `2 ^ 260` elements and the field of `q ^ 11`
elements each hold fifteen nodes and a coin that meets none of them. -/
theorem nodesAtSize :
    (residues (GaloisField 2 256) = 2 ^ 256 ∧ ∃ (ν : ℕ → GaloisField 2 256) (z : _), Nodes ν ∧ ¬ Meets ν z) ∧
    (residues (Galois 260) = 2 ^ 260 ∧ ∃ (ν : ℕ → Galois 260) (z : _), Nodes ν ∧ ¬ Meets ν z) ∧
    (residues (GaloisField 8380417 11) = 8380417 ^ 11 ∧ ∃ (ν : ℕ → GaloisField 8380417 11) (z : _), Nodes ν ∧ ¬ Meets ν z) := by
  have h1 := residues_field 2 (l := 256) (by norm_num)
  have h2 := residues_galois (l := 260) (by norm_num)
  have big (l : ℕ) (h : 4 ≤ l) : 16 ≤ 2 ^ l := Nat.pow_le_pow_right (n := 2) (by norm_num) h
  have h3 := residues_field 8380417 (l := 11) (by norm_num)
  exact ⟨⟨h1, nodes_of_residues _ (by rw [h1]; norm_num)⟩,
    ⟨h2, nodes_of_residues _ ((big 260 (by norm_num)).trans_eq h2.symm)⟩,
    h3, nodes_of_residues _ (by rw [h3]; norm_num)⟩

/-- **Some kept values pass.** For a true claim and any coins there are kept values, which may read all coins, after which all tested
wires are zero on the true replies of Open. The claim does not say that they are true. `true_folds_pass` is the claim on true values. -/
theorem honestPasses (σ Λ : Type) [Fintype σ] [CommRing Λ] (ν : ℕ → Λ) (h : Nodes ν) (s₀ : σ) (bs : List ℕ)
    (hb : ∀ b ∈ bs, 1 ≤ b ∧ b ≤ 8) (c : Triple σ Λ) (hc : c.error bs.prod = 0) (z : ℕ → Λ) :
    ∃ g : ℕ → ℕ → Λ, let d := Triple.levels ν s₀ bs c fun i => (g i, z i)
      ∀ i, ∑ s, d.tested (fun s => d.X s 0) i s = 0 := by
  simp only [tested_eq_zero_iff, implies_true, and_true]
  induction bs generalizing c z with
  | nil => exact ⟨0, hc⟩
  | cons b bs ih =>
    let g₀ : ℕ → Λ := fun m => ∑ s, c.part ν b bs.prod (ν m) s
    obtain ⟨g, hg⟩ := ih (fun b' h' => hb b' (by simp [h'])) (c.next ν b bs.prod s₀ g₀ (z 0))
      (by rw [error_next_true h (hb b (by simp)).1 (hb b (by simp)).2 _ c s₀ fun _ _ => rfl, ← List.prod_cons, hc, mul_zero])
      fun i => z (i + 1)
    refine ⟨fun i => Nat.casesOn i g₀ g, ?_⟩
    rw [Triple.levels]
    exact hg

/-- **Control: small weights, modulo 16.** A uniform weight modulo 16 clears an error of 8 half the time. -/
theorem eightPasses : mean (unif (ZMod 16)) (fun α => ind (α * 8 = 0)) = 1 / 2 := by
  have c : #{α : ZMod 16 | α * 8 = 0} = 8 := by decide
  have e : ∑ α : ZMod 16, ind (α * 8 = 0) = 8 := by
    have (α : ZMod 16) : ind (α * 8 = 0) = if α * 8 = 0 then 1 else 0 := by unfold ind; congr
    rw [sum_congr rfl fun α _ => this α, sum_boole, c]; rfl
  rw [mean_unif, e, ZMod.card, show ((16 : ℕ) : ℝ≥0∞) = 8 * 2 by norm_num, ← ENNReal.mul_div_mul_left 1 2 (c := 8) (by simp) (by simp),
    mul_one]

/-- **Control: small weights, in the check ring.** In the Galois ring over `2 ^ l` elements, a weight from the integers modulo 16
clears an error of 8 at least half the time, and a uniform weight from the whole ring with chance at most `2 ^ (-l)`. -/
theorem smallWeights (l : ℕ) (hl : l ≠ 0) :
    1 / 2 ≤ mean (unif (ZMod 16)) (fun α => ind ((α.val : Galois l) * 8 = 0)) ∧
    mean (unif (Galois l)) (fun α => ind (α * 8 = 0)) ≤ 1 / 2 ^ l := by
  constructor
  · rw [← eightPasses]
    refine mean_ind_mono _ fun α _ h => ?_
    obtain ⟨k, hk⟩ := (by decide : ∀ α : ZMod 16, α * 8 = 0 → 2 ∣ α.val) α h
    rw [hk, Nat.cast_mul, mul_right_comm, show ((2 : ℕ) : Galois l) * 8 = 16 by norm_num, sixteen_eq, zero_mul]
  · have := fewRoots (Galois l) (X * C 8) 1 (fun e => eight_ne l (by simpa using congrArg (Polynomial.eval 1) e))
      ((natDegree_mul_C_le _ _).trans natDegree_X_le)
    simpa only [eval_mul, eval_X, eval_C, residues_galois hl, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using this

/-- **Control: one pair for two rows.** If two rows take the same weight, the errors 1 and -1 always cancel. -/
theorem sharedPair (Λ : Type) [CommRing Λ] [Nontrivial Λ] [Fintype Λ] : ∃ (row : Bool → Λ) (pair : Bool → Unit × Unit), row ≠ 0 ∧
    mean (unif ((Unit → Λ) × (Unit → Λ))) (fun α => ind (∑ p, α.1 (pair p).1 * α.2 (pair p).2 * row p = 0)) = 1 :=
  ⟨fun p => if p then 1 else -1, fun _ => ((), ()), fun e => by simpa using congrFun e true, by simp⟩

/-- **Control: one blind for two tested wires.** There is a false claim with a reply of Open that one blind for both tested wires
always lets pass. A blind for each wire lets it pass with chance at most `1 / k`. -/
theorem oneBlind (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [Fintype Λ] : ∃ (c : Triple Unit Λ) (x : Unit → Λ), c.error 1 ≠ 0 ∧
    mean (unif Λ) (fun b => ind (∑ i, b * ∑ s, c.tested x i s = 0)) = 1 ∧
    mean (unif (Option Unit → Λ)) (fun b => ind (∑ i, b i * ∑ s, c.tested x i s = 0)) ≤ 1 / residues Λ := by
  refine ⟨⟨0, 0, 1⟩, -1, by simp [Triple.error, inner], by simp [Triple.tested], ?_⟩
  have := (blinds Λ (Option Unit) fun i => ∑ s, (⟨0, 0, 1⟩ : Triple Unit Λ).tested (-1) i s).2
    (fun e => by simpa [Triple.tested] using congrFun e none) 0
  convert this

/-- **Control: kept values after the coin.** With two blocks or more and a coin that meets no node, kept values that read the coin
clear any error. -/
theorem lateValue (σ Λ : Type) [Fintype σ] [CommRing Λ] (ν : ℕ → Λ) (h : Nodes ν) (b B : ℕ) (h2 : 2 ≤ b) (h8 : b ≤ 8)
    (c : Triple σ Λ) (s₀ : σ) (z : Λ) (hz : ¬ Meets ν z) : ∃ g, (c.next ν b B s₀ g z).error B = 0 := by
  obtain ⟨w, hw⟩ := isUnit_lag h (n := 2 * b - 1) (m := 2 * b - 2) (by omega) (by omega) hz
  refine ⟨fun m => ∑ s, c.part ν b B (ν m) s +
    if m = 2 * b - 2 then w⁻¹ * (lag ν (2 * b - 1) 0 z * c.error (b * B)) else 0, ?_⟩
  rw [levelError σ Λ ν h b B (by omega) h8, sum_eq_zero, sum_eq_single (2 * b - 2)]
  · simp [← hw]
  · exact fun m _ ne => by simp [ne]
  · exact fun c => absurd (mem_Ico.2 (by omega)) c
  · exact fun m hm => by simp [show m ≠ 2 * b - 2 by have := (mem_Ico.1 hm).2; omega]

/-- **Control: too few preparers.** Among exactly `f + d` preparers there are a blind of degree `f` and a tested wire of degree
`d`, both with the value 1, whose weighted terms sum to zero. -/
theorem fewPreparers (H Λ : Type) [CommRing Λ] (π : Points H Λ) (a : Λ) (ha : π.Slot a) (f d : ℕ) (M : Finset H)
    (hM : #M = f + d) : ∃ b Δ : H → Λ, π.Shares a M f b 1 ∧ π.Shares a M d Δ 1 ∧ ∑ j ∈ M, π.weight a M j * (b j * Δ j) = 0 := by
  have share (U : Finset H) : π.Shares a M #U (fun j => π.phi a U (π.x j)) 1 := by
    refine ⟨∏ u ∈ U, (X - C (π.x u)) * C (Ring.inverse (a - π.x u)),
      (natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simp)), ?_, fun j _ => ?_⟩
    · exact (natDegree_mul_C_le _ _).trans (natDegree_X_sub_C_le _)
    · rw [eval_prod]
      exact prod_eq_one fun u _ => by simp [Ring.mul_inverse_cancel _ (ha u)]
    · simp [eval_prod, Points.phi]
  have zero (U : Finset H) (j : H) (hj : j ∈ U) : π.phi a U (π.x j) = 0 := prod_eq_zero hj (by simp)
  obtain ⟨U, hU, rfl⟩ := exists_subset_card_eq (s := M) (n := f) (by omega)
  have hd : #(M \ U) = d := by rw [card_sdiff_of_subset hU]; omega
  refine ⟨_, _, share U, hd ▸ share (M \ U), sum_eq_zero fun j hj => ?_⟩
  by_cases m : j ∈ U
  · simp [zero U j m]
  · simp [zero (M \ U) j (mem_sdiff.2 ⟨hj, m⟩)]

/-- **Control: `3f` preparers with no fold.** For each `f`, the claim on the terms of Verdict fails at `d = 2f` among `3f`
preparers. -/
theorem threeF (f : ℕ) : ¬ ∀ (H σ I Λ : Type) [Fintype σ] [Fintype I] [CommRing Λ] (π : Points H Λ) (a : σ → Λ)
    (M : Finset H) (b : I → σ → H → Λ) (b₀ : I → Λ) (Δ : I → σ → H → Λ) (Δ₀ : I → σ → Λ), #M = 3 * f →
    (∀ i s, π.Shares (a s) M f (b i s) (b₀ i)) → (∀ i s, π.Shares (a s) M (2 * f) (Δ i s) (Δ₀ i s)) →
      ∑ j ∈ M, ∑ s, π.weight (a s) M j * ∑ i, b i s j * Δ i s j = ∑ i, b₀ i * ∑ s, Δ₀ i s := by
  intro h
  let π : Points ℕ ℚ := ⟨fun j => j, fun j l ne => (sub_ne_zero.2 (by exact_mod_cast ne)).isUnit⟩
  obtain ⟨b, Δ, hb, hΔ, e⟩ := fewPreparers ℕ ℚ π (-1) (fun j => (show (-1 : ℚ) - j ≠ 0 by
    have : (0 : ℚ) ≤ j := Nat.cast_nonneg j
    linarith).isUnit) f (2 * f) (range (3 * f)) (by rw [card_range]; omega)
  have := h ℕ Unit Unit ℚ π (fun _ => -1) (range (3 * f)) (fun _ _ => b) 1 (fun _ _ => Δ) 1 (card_range _)
    (fun _ _ => hb) fun _ _ => hΔ
  simp [e] at this

/-- **Control: a coin at a node.** If the first coin is node `m`, an entry outside block `m` does not move the last `X`, so a
mask there hides nothing. -/
theorem coinAtNode (σ Λ : Type) [CommRing Λ] (ν : ℕ → Λ) (s₀ : σ) (b : ℕ) (bs : List ℕ) (n : ℕ) (hn : n < (b :: bs).prod)
    (m : ℕ) (hm : m < b) (ne : n / bs.prod ≠ m) (z : ℕ → Λ) (hz : z 0 = ν m)
    (c : Triple σ Λ) (u : σ → Λ) (g g' : ℕ → ℕ → Λ) (Z' : σ → Λ) (s : σ) :
    (Triple.levels ν s₀ (b :: bs) ⟨fun s => update (c.X s) n (c.X s n + u s), c.Y, Z'⟩ fun i => (g' i, z i)).X s 0 =
      (Triple.levels ν s₀ (b :: bs) c fun i => (g i, z i)).X s 0 := by
  simp only [levels_X]
  rw [folds_update ν _ z (c.X s) hn, reach, hz, lag_eq, wt_other ν (mem_range.2 hm) ne.symm, zero_mul, zero_mul, add_zero]

/-- **Control: a coin that meets a node in the residue field.** If the first coin less node `m` is no unit, an entry outside block
`m` moves the last `X` by a factor that is no unit. -/
theorem coinMeetsNode (σ Λ : Type) [CommRing Λ] (ν : ℕ → Λ) (s₀ : σ) (b : ℕ) (bs : List ℕ) (n : ℕ) (hn : n < (b :: bs).prod)
    (m : ℕ) (hm : m < b) (ne : n / bs.prod ≠ m) (z : ℕ → Λ) (hz : ¬ IsUnit (z 0 - ν m)) : ∃ w : Λ, ¬ IsUnit w ∧
    ∀ (c : Triple σ Λ) (u : σ → Λ) (g g' : ℕ → ℕ → Λ) (Z' : σ → Λ) (s : σ),
      (Triple.levels ν s₀ (b :: bs) ⟨fun s => update (c.X s) n (c.X s n + u s), c.Y, Z'⟩ fun i => (g' i, z i)).X s 0 =
        (Triple.levels ν s₀ (b :: bs) c fun i => (g i, z i)).X s 0 + w * u s := by
  refine ⟨reach ν (b :: bs) z n, fun h => hz ?_, fun c u g g' Z' s => ?_⟩
  · exact isUnit_of_mul_isUnit_left (IsUnit.prod_iff.1 (isUnit_of_mul_isUnit_left h) m (mem_erase.2 ⟨ne.symm, mem_range.2 hm⟩))
  · simp only [levels_X]
    exact folds_update ν _ z (c.X s) hn (u s)

end SeedEngine.Witness
