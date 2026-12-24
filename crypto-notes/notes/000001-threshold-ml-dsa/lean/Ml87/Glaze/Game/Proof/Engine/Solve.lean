import Ml87.Glaze.Common.Tools.Given
import Ml87.Glaze.Common.Tools.Mean
-- A copy of `Glaze.Game.Proof.Engine.Solve` at the constants of ML-DSA-87.
/-! # Triangular systems, and the uniform distribution on their solutions -/
noncomputable section
namespace Glaze.Game.OnEngine
open Common Function Classical
open scoped ENNReal
variable {S K ι α β Z : Type}

/-- Each equation sets one place from places of lower rank and free places. So each choice of the free places has one solution. -/
theorem solve_once (pl : ι → S) (inj : Injective pl) (rank : ι → ℕ) (N : ℕ) (hN : ∀ i, rank i < N) (c : ι → (S → K) → K)
    (loc : ∀ i x x', (∀ s, (∀ j, rank i ≤ rank j → s ≠ pl j) → x s = x' s) → c i x = c i x') (x : S → K) :
    ∃! x' : S → K, (∀ s, s ∉ Set.range pl → x' s = x s) ∧ ∀ i, x' (pl i) = c i x' := by
  have ex (M : ℕ) : ∃ x' : S → K, (∀ s, s ∉ Set.range pl → x' s = x s) ∧ ∀ i, rank i < M → x' (pl i) = c i x' := by
    induction M with
    | zero => exact ⟨x, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ M ih =>
      obtain ⟨y, h1, h2⟩ := ih
      let y' : S → K := fun s => if h : ∃ i, rank i = M ∧ pl i = s then c h.choose y else y s
      have same (i) (hi : rank i ≤ M) : c i y' = c i y := loc i _ _ fun s hs => dif_neg fun ⟨j, a, b⟩ => hs j (a ▸ hi) b.symm
      refine ⟨y', fun s hs => (dif_neg fun ⟨j, _, b⟩ => hs ⟨j, b⟩).trans (h1 s hs), fun i hi => ?_⟩
      rw [same i (Nat.lt_succ_iff.1 hi)]
      by_cases e : rank i = M
      · have h : ∃ j, rank j = M ∧ pl j = pl i := ⟨i, e, rfl⟩
        exact (dif_pos h).trans (by rw [inj h.choose_spec.2])
      · exact (dif_neg fun ⟨j, a, b⟩ => e (inj b ▸ a)).trans (h2 i (by omega))
  obtain ⟨y, h1, h2⟩ := ex N
  refine ⟨y, ⟨h1, fun i => h2 i (hN i)⟩, fun y' ⟨k1, k2⟩ => ?_⟩
  have all (M : ℕ) : ∀ i, rank i < M → y' (pl i) = y (pl i) := by
    induction M with
    | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
    | succ M ih =>
      intro i hi
      rw [k2, h2 i (hN i)]
      refine loc i _ _ fun s hs => ?_
      by_cases e : s ∈ Set.range pl
      · obtain ⟨j, rfl⟩ := e
        exact ih j (by by_contra q; exact hs j (by omega) rfl)
      · rw [k1 s e, h1 s e]
  funext s
  by_cases e : s ∈ Set.range pl
  · obtain ⟨j, rfl⟩ := e; exact all N j (hN j)
  · rw [k1 s e, h1 s e]

theorem given_unif [Fintype α] [Nonempty α] (P : α → Prop) [Nonempty {a // P a}] :
    given (unif α) P = (unif {a // P a}).map Subtype.val := by
  obtain ⟨a0, h0⟩ := ‹Nonempty {a // P a}›
  rw [given, dif_pos ⟨a0, h0, by simp⟩]
  ext a
  have hN : (Fintype.card α : ℝ≥0∞) ≠ 0 := by simp
  have hs : ∑' b, {x | P x}.indicator (unif α) b = Fintype.card {a // P a} * (Fintype.card α : ℝ≥0∞)⁻¹ := by
    rw [tsum_fintype, Fintype.card_subtype]
    simp [Set.indicator, ← Finset.sum_filter]
  rw [PMF.filter_apply, hs, PMF.map_apply, tsum_fintype]
  by_cases h : P a
  · rw [Finset.sum_eq_single ⟨a, h⟩ (fun b _ hb => if_neg fun e => hb (Subtype.ext e.symm)) (by simp)]
    simp only [Set.indicator, Set.mem_ofPred_eq, h, if_true, PMF.uniformOfFintype_apply]
    rw [ENNReal.mul_inv (by simp) (by simp), inv_inv, mul_left_comm, ENNReal.inv_mul_cancel hN (by simp), mul_one]
  · rw [Finset.sum_eq_zero fun b _ => if_neg fun e : a = b.1 => h (e ▸ b.2)]
    simp [Set.indicator, h]

theorem given_map (p : PMF α) (f : α → β) (P : β → Prop) : (given p fun a => P (f a)).map f = given (p.map f) P := by
  have e : (p.map f).toOuterMeasure {b | P b} = p.toOuterMeasure {a | P (f a)} := PMF.toOuterMeasure_map_apply ..
  by_cases h : p.toOuterMeasure {a | P (f a)} = 0
  · rw [given_of_null h, given_of_null (e.trans h)]
  ext b
  rw [given_apply (e ▸ h), e, PMF.map_apply, PMF.map_apply]
  simp only [given_apply h]
  split_ifs with hb
  · rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    split_ifs with q r
    exacts [rfl, absurd (q ▸ hb) r, (zero_mul _).symm]
  · rw [zero_mul]
    refine ENNReal.tsum_eq_zero.2 fun a => ?_
    split_ifs with q r
    exacts [absurd (q ▸ r) hb, zero_mul _, rfl]

/-- If each value of `φ` and each choice outside `D` fix one solution, then `φ` of a uniform solution is uniform. -/
theorem push_unif [Fintype S] [Fintype K] [Nonempty K] [Fintype Z] [Nonempty Z] [Fintype (S → K)] [Nonempty (S → K)] (D : Set S) (P : (S → K) → Prop) (φ : (S → K) → Z)
    (h : ∀ z (x : S → K), ∃! x' : S → K, (∀ s, s ∉ D → x' s = x s) ∧ P x' ∧ φ x' = z) : (given (unif (S → K)) P).map φ = unif Z := by
  have : Nonempty {x // P x} := by
    obtain ⟨x, hx, -⟩ := h (Classical.arbitrary _) (Classical.arbitrary _); exact ⟨⟨x, hx.2.1⟩⟩
  let F (x : {x // P x}) : Z × ({s // s ∉ D} → K) := (φ x.1, fun s => x.1 s)
  have bij : Bijective F := by
    refine ⟨fun x y e => Subtype.ext ((h (φ y.1) y.1).unique ⟨fun s hs => congrFun (congrArg Prod.snd e) ⟨s, hs⟩, x.2, congrArg Prod.fst e⟩
      ⟨fun _ _ => rfl, y.2, rfl⟩), fun ⟨z, v⟩ => ?_⟩
    obtain ⟨x, ⟨h1, h2, h3⟩, -⟩ := h z fun s => if q : s ∉ D then v ⟨s, q⟩ else Classical.arbitrary _
    exact ⟨⟨x, h2⟩, Prod.ext h3 (funext fun s => (h1 s s.2).trans (dif_pos s.2))⟩
  rw [given_unif, PMF.map_comp, show φ ∘ Subtype.val = Prod.fst ∘ Equiv.ofBijective F bij from rfl, ← PMF.map_comp, unif_map_equiv,
    unif_prod, PMF.map_bind]
  simp only [PMF.map_comp]
  exact (congrArg _ (funext fun z => PMF.map_const ..)).trans (PMF.bind_pure _)

end Glaze.Game.OnEngine
