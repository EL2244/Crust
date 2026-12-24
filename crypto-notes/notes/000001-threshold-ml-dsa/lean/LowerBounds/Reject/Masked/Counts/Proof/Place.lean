import LowerBounds.Reject.Masked.Counts.Proof.PlaceTerms
/-! # Some signer set carries a chain of value 1.84 -/
noncomputable section
namespace LowerBounds.Reject.Masked.Counts
open Finset
open scoped InnerProductSpace

namespace Place

theorem padding_pos (p : Idx) : 0 < padding #p.A := by
  have := p.nine
  unfold padding; split_ifs
  · exact one_pos
  · exact mul_pos (by norm_num) (Nat.choose_pos (by omega))

/-- The coalition that misses place `i` alone. -/
def single (i : Fin 17) : Idx := ⟨{i}, univ, singleton_nonempty i, by simp, by simp⟩

theorem lvl_zero {p : Idx} : lvl p = 0 ↔ ∃ i, single i = p := by
  rw [← Fin.le_zero_iff, lvl_le_iff]
  refine ⟨fun h => ?_, fun ⟨i, e⟩ => by subst e; simp [Within, single]⟩
  obtain ⟨i, hi⟩ := p.some
  have e : p.A = {i} := eq_singleton_iff_unique_mem.2 ⟨hi, fun j hj => blk_zero _ _ (h j hj i hi)⟩
  have := p.nine
  rw [e, card_singleton] at this
  exact ⟨i, Idx.ext e.symm (eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)).symm⟩

variable {M : ℕ}

/-- The chain, with signer `h` at place `π h`. -/
def chain (π : Equiv.Perm (Fin 17)) (ψ : Idx → Fin M → ℝ) : Chain 17 M 3 Idx where
  miss p := {h | π h ∈ p.A}
  lack := ψ
  block r h := blk r (π h)
  level := lvl
  first h := single (π h)
  pad p := padding #p.A / 200

theorem chain_ok (π : Equiv.Perm (Fin 17)) {ψ : Idx → Fin M → ℝ} {a : Fin M → ℝ} (h : ∀ p, a ⬝ᵥ ψ p = 1 ∧ ψ p ⬝ᵥ ψ p ≤ 1) :
    (chain π ψ).Ok a := by
  refine ⟨fun p => ⟨?_, fun i hi j hj => within_lvl p _ (mem_filter.1 hi).2 _ (mem_filter.1 hj).2, (h p).1, (h p).2,
    by simp only [chain]; positivity⟩, fun i j e => π.injective (blk_zero _ _ e), fun r r' hr i j => blk_mono r r' hr _ _,
    fun i => by ext j; simp [chain, single], fun p => lvl_zero.trans ⟨fun ⟨i, e⟩ => ⟨π.symm i, by simpa [chain] using e⟩,
      fun ⟨i, e⟩ => ⟨_, e⟩⟩⟩
  obtain ⟨i, hi⟩ := p.some
  exact ⟨π.symm i, by simpa [chain] using hi⟩

theorem chain_avg (π : Equiv.Perm (Fin 17)) (ψ : Idx → Fin M → ℝ) (r : ℕ) (i j : Fin 17) :
    (chain π ψ).avg r i j = avg r (π i) (π j) := by
  unfold Chain.avg avg
  by_cases hr : r < 4
  · have : #{k | blk r (π k) = blk r (π i)} = #(cell r (blk r (π i))) :=
      card_equiv π fun k => by simp [cell]
    rw [dif_pos hr, if_pos hr]
    show (if blk r (π i) = blk r (π j) then (1 : ℝ) / #{k | blk r (π k) = blk r (π i)} else 0) = _
    rw [this]
    split_ifs <;> simp
  · rw [dif_neg hr, if_neg hr, Rat.cast_zero]

theorem norm_padded {T L : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (X : Chain T M L ι) (hp : ∀ J, 0 ≤ X.pad J) (x : ι → ℝ) :
    ‖∑ J, x J • X.padded J‖ ^ 2 = ∑ J, ∑ J', x J * x J' * (X.lack J ⬝ᵥ X.lack J') + ∑ J, x J ^ 2 * X.pad J := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  simp only [Chain.padded, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, Sum.elim_inl, Sum.elim_inr,
    smul_eq_mul, Real.norm_eq_abs, sq_abs, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true, mul_pow, Real.sq_sqrt (hp _)]
  congr 1
  simp_rw [sq, sum_mul_sum, dotProduct, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun J' _ => sum_congr rfl fun k _ => by ring

theorem chain_value (hd : DualBound) (π : Equiv.Perm (Fin 17)) {ψ : Idx → Fin M → ℝ} {a : Fin M → ℝ}
    (h : ∀ p, a ⬝ᵥ ψ p = 1 ∧ ψ p ⬝ᵥ ψ p ≤ 1)
    (hq : ∑ p, ∑ p', (∑ r : Fin 4, ∑ h, vec r h p * vec r h p') * (ψ p ⬝ᵥ ψ p') ≤ 4024312 * 10 ^ 18)
    (Ξ : Fin 17 → Euc (Fin M ⊕ Idx)) (hΞ : (chain π ψ).Shift Ξ) : 1.84 ≤ value Ξ := by
  have hX := chain_ok π h
  choose i hi using fun p => (hX.1 p).1
  have hi' : ∀ p, π (i p) ∈ p.A := fun p => (mem_filter.1 (hi p)).2
  have main := hd 17 M 3 Idx _ a Ξ (fun r h p => vec r (π h) p / (360 * 10 ^ 9)) i hX hΞ
    (fun r h p hr => by rw [vec_zero hr, zero_div]) hi
  have e : ∀ (r : Fin 4) j h, (chain π ψ).avg r j h - (chain π ψ).avg (r + 1) j h = proj r (blk r (π j)) (π h) / 360 :=
    fun r j h => by rw [chain_avg, chain_avg, ← Rat.cast_sub, avg_sub]; push_cast; rfl
  simp_rw [e, norm_padded _ fun J => (hX.1 J).2.2.2.2] at main
  have l : ∑ r : Fin 4, ∑ h, ∑ p, vec r h p * proj r (blk r (π (i p))) h = linear := sum_linear _ hi'
  have q : ∑ p, ∑ p', (∑ r : Fin 4, ∑ h, vec r h p * vec r h p') * (ψ p ⬝ᵥ ψ p') =
      ∑ r : Fin 4, ∑ h, ∑ p, ∑ p', vec r h p * vec r h p' * (ψ p ⬝ᵥ ψ p') := by
    simp_rw [sum_mul, sum_comm (s := (univ : Finset Idx)) (t := (univ : Finset (Fin 4))),
      sum_comm (s := (univ : Finset Idx)) (t := (univ : Finset (Fin 17)))]
  have all : ∑ r : Fin 4, ∑ h, (2 * ∑ p, vec r (π h) p / (360 * 10 ^ 9) * (proj r (blk r (π (i p))) (π h) / 360) -
      (∑ p, ∑ p', vec r (π h) p / (360 * 10 ^ 9) * (vec r (π h) p' / (360 * 10 ^ 9)) * (ψ p ⬝ᵥ ψ p') +
        ∑ p, (vec r (π h) p / (360 * 10 ^ 9)) ^ 2 * (padding #p.A / 200))) =
      2 / (360 * 10 ^ 9 * 360) * linear - (1 / (360 * 10 ^ 9) ^ 2 * ∑ p, ∑ p', (∑ r : Fin 4, ∑ h, vec r h p * vec r h p') *
        (ψ p ⬝ᵥ ψ p') + 1 / ((360 * 10 ^ 9) ^ 2 * 200) * padded) := by
    rw [← l, q, ← sum_padded]
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun r _ => Fintype.sum_equiv π _ _ fun h => sum_congr rfl fun p _ => ?_
    rw [sum_congr rfl (g := fun p' => 1 / (360 * 10 ^ 9) ^ 2 * (vec r (π h) p * vec r (π h) p' * (ψ p ⬝ᵥ ψ p')))
      fun p' _ => by ring]
    ring
  have h1 := (Int.cast_le (R := ℝ)).2 linear_ge
  have h2 := (Int.cast_le (R := ℝ)).2 padded_le
  push_cast at h1 h2
  have := all.symm.trans_le main
  rw [value, le_div_iff₀ (by norm_num)]
  norm_num at this h1 h2 hq ⊢
  linarith

/-- The nine parties that a coalition lacks, before the placement. -/
def lacks (p : Idx) : Finset (Fin (17 + 8)) := (p.A.disjSum p.O).map finSumFinEquiv.toEmbedding

theorem card_lacks (p : Idx) : #(lacks p) = 9 := by rw [lacks, card_map, card_disjSum, p.nine]

theorem card_inter_lacks (p p' : Idx) : #(lacks p ∩ lacks p') = #(p.A ∩ p'.A) + #(p.O ∩ p'.O) := by
  rw [lacks, lacks, ← map_inter, card_map, ← card_disjSum]
  congr 1
  ext x; cases x <;> simp

end Place
open Place

theorem placement_of (hd : DualBound) : Placement := by
  intro M a ψ hψ
  let Ψ : Finset (Fin 25) → Fin M → ℝ := fun B => if h : #Bᶜ = 17 - 1 then ψ ⟨Bᶜ, h⟩ else 0
  have hΨ : ∀ B, Ψ B ⬝ᵥ Ψ B ≤ 1 := fun B => by
    simp only [Ψ]; split_ifs
    · exact (hψ _).2
    · simp
  have hG : ∀ B B', |Ψ B ⬝ᵥ Ψ B'| ≤ 1 := fun B B' => by
    refine (sq_le_one_iff_abs_le_one _).1 ((sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
    simp_rw [sq]
    exact mul_le_one₀ (hΨ B) (sum_nonneg fun _ _ => mul_self_nonneg _) (hΨ B')
  obtain ⟨σ, hσ⟩ := exists_placement (fun B B' => Ψ B ⬝ᵥ Ψ B') hG lacks card_lacks
    (fun p p' => ∑ r : Fin 4, ∑ h, vec r h p * vec r h p') 19 (fun c => weight c) fun φ => by
      simp_rw [card_inter_lacks]; exact sum_weight φ
  have hc : ∀ p, #((lacks p).map σ.toEmbedding)ᶜ = 17 - 1 := fun p => by rw [card_compl, card_map, card_lacks]; rfl
  let e : Idx → Sets 25 (17 - 1) := fun p => ⟨_, hc p⟩
  let f : Fin 17 ↪ Fin 25 := (Fin.castAddEmb 8).trans σ.toEmbedding
  let S : Sets 25 17 := ⟨univ.map f, by simp⟩
  choose g hg using fun h => mem_map.1 (orderEmbOfFin_mem S.1 S.2 h)
  have gi : Function.Injective g := fun h h' e =>
    (S.1.orderEmbOfFin S.2).injective (by rw [← (hg h).2, ← (hg h').2, e])
  let π : Equiv.Perm (Fin 17) := Equiv.ofBijective g (Finite.injective_iff_bijective.1 gi)
  have hs : ∀ p, a ⬝ᵥ ψ (e p) = 1 ∧ ψ (e p) ⬝ᵥ ψ (e p) ≤ 1 := fun p => hψ _
  refine ⟨S, Idx, inferInstance, inferInstance, e, chain π fun p => ψ (e p), chain_ok π hs, fun p => ?_, fun _ => rfl,
    fun p => div_pos (Nat.cast_pos.2 (padding_pos p)) (by norm_num), fun h => by simp [chain, single, padding], sum_crowd,
    chain_value hd π hs ?_⟩
  · ext h
    simp only [chain, miss, mem_filter, mem_univ, true_and, e, mem_compl, not_not, ← (hg h).2]
    refine Iff.trans ?_ (mem_map' σ.toEmbedding).symm
    exact (inl_mem_disjSum (t := p.O)).symm.trans (mem_map' finSumFinEquiv.toEmbedding).symm
  · have w := (Int.cast_le (R := ℝ)).2 weights_le
    push_cast at w
    simp only [Ψ, dif_pos (hc _)] at hσ
    exact hσ.trans (w.trans_eq (by norm_num))

end LowerBounds.Reject.Masked.Counts
