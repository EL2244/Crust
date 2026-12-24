import LowerBounds.Reject.Masked.Rows.Proof.AnyPlaceTerms
import LowerBounds.Reject.Masked.Rows.Proof.AnyDefs
import LowerBounds.Reject.Masked.Counts.Proof.Place
import LowerBounds.Reject.Masked.Counts.Proof.Value
/-! # A chain given by tables, placed on a signer set -/
noncomputable section
namespace LowerBounds.Reject.Masked.Rows.Place.Plan
open Finset
open LowerBounds.Reject.Masked.Counts
open LowerBounds.Reject.Masked.Counts.Place (norm_padded exists_placement exists_perm)

variable {T o L M : ℕ} {p : Plan T o L}

theorem padding_pos (q : p.Idx) : 0 < padding o #q.A := by
  have := q.full
  unfold padding; split_ifs
  · exact one_pos
  · exact mul_pos (by norm_num) (Nat.choose_pos (by omega))

/-- The coalition that misses place `i` alone. -/
def single (p : Plan T o L) (i : Fin T) : p.Idx := ⟨{i}, univ, singleton_nonempty i, by simp, by simp [add_comm]⟩

theorem lvl_zero (g : p.Good) {q : p.Idx} : lvl q = 0 ↔ ∃ i, p.single i = q := by
  rw [← Fin.le_zero_iff, lvl_le_iff g]
  refine ⟨fun h => ?_, fun ⟨i, e⟩ => by subst e; simp [Within, single]⟩
  obtain ⟨i, hi⟩ := q.some
  have e : q.A = {i} := eq_singleton_iff_unique_mem.2 ⟨hi, fun j hj => g.2.2.2.1 _ _ (h j hj i hi)⟩
  have := q.full
  rw [e, card_singleton] at this
  exact ⟨i, Idx.ext e.symm (eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)).symm⟩

/-- The chain, with signer `h` at place `π h`. -/
def chain (π : Equiv.Perm (Fin T)) (ψ : p.Idx → Fin M → ℝ) : Chain T M L p.Idx where
  miss q := {h | π h ∈ q.A}
  lack := ψ
  block r h := p.blk r (π h)
  level := lvl
  first h := p.single (π h)
  pad q := padding o #q.A / 200

theorem chain_ok (g : p.Good) (π : Equiv.Perm (Fin T)) {ψ : p.Idx → Fin M → ℝ} {a : Fin M → ℝ}
    (h : ∀ q, a ⬝ᵥ ψ q = 1 ∧ ψ q ⬝ᵥ ψ q ≤ 1) : (chain π ψ).Ok a := by
  refine ⟨fun q => ⟨?_, fun i hi j hj => within_lvl q _ (mem_filter.1 hi).2 _ (mem_filter.1 hj).2, (h q).1, (h q).2,
    by simp only [chain]; positivity⟩, fun i j e => π.injective (g.2.2.2.1 _ _ e), fun r r' hr i j => g.2.2.1 r r' hr _ _,
    fun i => by ext j; simp [chain, single], fun q => (lvl_zero g).trans
      ⟨fun ⟨i, e⟩ => ⟨π.symm i, by simpa [chain] using e⟩, fun ⟨i, e⟩ => ⟨_, e⟩⟩⟩
  obtain ⟨i, hi⟩ := q.some
  exact ⟨π.symm i, by simpa [chain] using hi⟩

theorem chain_avg (π : Equiv.Perm (Fin T)) (ψ : p.Idx → Fin M → ℝ) (r : ℕ) (i j : Fin T) :
    (chain π ψ).avg r i j = p.avg r (π i) (π j) := by
  unfold Chain.avg avg
  by_cases hr : r < L + 1
  · have : #{k | p.blk r (π k) = p.blk r (π i)} = #(p.cell r (p.blk r (π i))) :=
      card_equiv π fun k => by simp [cell]
    rw [dif_pos hr, if_pos hr]
    show (if p.blk r (π i) = p.blk r (π j) then (1 : ℝ) / #{k | p.blk r (π k) = p.blk r (π i)} else 0) = _
    rw [this]
    split_ifs <;> simp
  · rw [dif_neg hr, if_neg hr, Rat.cast_zero]

theorem chain_value (g : p.Good) (hT : 0 < T) (π : Equiv.Perm (Fin T)) {ψ : p.Idx → Fin M → ℝ} {a : Fin M → ℝ}
    (h : ∀ q, a ⬝ᵥ ψ q = 1 ∧ ψ q ⬝ᵥ ψ q ≤ 1) {K Q v : ℝ} (hK : 0 < K)
    (hq : ∑ q, ∑ q', (∑ r : Fin (L + 1), ∑ h, vec r h q * vec r h q') * (ψ q ⬝ᵥ ψ q') ≤ Q)
    (hv : v * T ≤ 2 / (K * p.den) * p.linear - (1 / K ^ 2 * Q + 1 / (K ^ 2 * 200) * p.padded))
    (Ξ : Fin T → Euc (Fin M ⊕ p.Idx)) (hΞ : (chain π ψ).Shift Ξ) : v ≤ value Ξ := by
  have hX := chain_ok g π h
  have hD : (0 : ℝ) < p.den := Nat.cast_pos.2 g.2.2.2.2.1
  choose i hi using fun q => (hX.1 q).1
  have hi' : ∀ q, π (i q) ∈ q.A := fun q => (mem_filter.1 (hi q)).2
  have main := dualBound_holds T M L p.Idx _ a Ξ (fun r h q => vec r (π h) q / K) i hX hΞ
    (fun r h q hr => by rw [vec_zero g hr, zero_div]) hi
  have e : ∀ (r : Fin (L + 1)) j h, (chain π ψ).avg r j h - (chain π ψ).avg (r + 1) j h =
      p.proj r (p.blk r (π j)) (π h) / p.den :=
    fun r j h => by rw [chain_avg, chain_avg, ← Rat.cast_sub, g.2.2.2.2.2]; push_cast; rfl
  simp_rw [e, norm_padded _ fun J => (hX.1 J).2.2.2.2] at main
  have l : ∑ r : Fin (L + 1), ∑ h, ∑ q, vec r h q * p.proj r (p.blk r (π (i q))) h = p.linear := sum_linear g _ hi'
  have s : ∑ q, ∑ q', (∑ r : Fin (L + 1), ∑ h, vec r h q * vec r h q') * (ψ q ⬝ᵥ ψ q') =
      ∑ r : Fin (L + 1), ∑ h, ∑ q, ∑ q', vec r h q * vec r h q' * (ψ q ⬝ᵥ ψ q') := by
    simp_rw [sum_mul, sum_comm (s := (univ : Finset p.Idx)) (t := (univ : Finset (Fin (L + 1)))),
      sum_comm (s := (univ : Finset p.Idx)) (t := (univ : Finset (Fin T)))]
  have all : ∑ r : Fin (L + 1), ∑ h, (2 * ∑ q, vec r (π h) q / K * (p.proj r (p.blk r (π (i q))) (π h) / p.den) -
      (∑ q, ∑ q', vec r (π h) q / K * (vec r (π h) q' / K) * (ψ q ⬝ᵥ ψ q') +
        ∑ q : p.Idx, (vec r (π h) q / K) ^ 2 * (padding o #q.A / 200))) =
      2 / (K * p.den) * p.linear - (1 / K ^ 2 * ∑ q, ∑ q', (∑ r : Fin (L + 1), ∑ h, vec r h q * vec r h q') *
        (ψ q ⬝ᵥ ψ q') + 1 / (K ^ 2 * 200) * p.padded) := by
    rw [← l, s, ← sum_padded g]
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun r _ => Fintype.sum_equiv π _ _ fun h => sum_congr rfl fun q _ => ?_
    rw [sum_congr rfl (g := fun q' => 1 / K ^ 2 * (vec r (π h) q * vec r (π h) q' * (ψ q ⬝ᵥ ψ q'))) fun q' _ => by ring]
    ring
  have := all.symm.trans_le main
  rw [value, le_div_iff₀ (Nat.cast_pos.2 hT)]
  linarith [mul_le_mul_of_nonneg_left hq (show 0 ≤ 1 / K ^ 2 by positivity)]

/-- The parties that a coalition lacks, before the placement. -/
def lacks (q : p.Idx) : Finset (Fin (T + o)) := (q.A.disjSum q.O).map finSumFinEquiv.toEmbedding

theorem card_lacks (q : p.Idx) : #(lacks q) = o + 1 := by rw [lacks, card_map, card_disjSum, q.full]

theorem card_inter_lacks (q q' : p.Idx) : #(lacks q ∩ lacks q') = #(q.A ∩ q'.A) + #(q.O ∩ q'.O) := by
  rw [lacks, lacks, ← map_inter, card_map, ← card_disjSum]
  congr 1
  ext x; cases x <;> simp

/-- The coalition at the placement `σ`. -/
def coal (σ : Equiv.Perm (Fin (T + o))) (q : p.Idx) : Sets (T + o) (T - 1) :=
  ⟨((lacks q).map σ.toEmbedding)ᶜ, by rw [card_compl, card_map, card_lacks, Fintype.card_fin]; omega⟩

/-- The set of the first `T` places under `σ` carries the chain. -/
theorem carries (g : p.Good) (hT : 0 < T) {a : Fin M → ℝ} {ψ : Sets (T + o) (T - 1) → Fin M → ℝ} (hψ : Sharing a ψ)
    (σ : Equiv.Perm (Fin (T + o))) (S : Sets (T + o) T) (hS : S.1 = (univ.map (Fin.castAddEmb o)).map σ.toEmbedding)
    {K Q v C : ℝ} (hK : 0 < K) (hC : p.crowd ≤ C)
    (hq : ∑ q : p.Idx, ∑ q' : p.Idx, (∑ r : Fin (L + 1), ∑ h, vec r h q * vec r h q') *
      (ψ (coal σ q) ⬝ᵥ ψ (coal σ q')) ≤ Q)
    (hv : v * T ≤ 2 / (K * p.den) * p.linear - (1 / K ^ 2 * Q + 1 / (K ^ 2 * 200) * p.padded)) : Carries L C v a ψ S := by
  have hm : ∀ h, ∃ i : Fin T, σ (Fin.castAdd o i) = S.1.orderEmbOfFin S.2 h := fun h => by
    have := orderEmbOfFin_mem S.1 S.2 h
    generalize S.1.orderEmbOfFin S.2 h = x at this
    rw [hS] at this
    obtain ⟨y, hy, rfl⟩ := mem_map.1 this
    obtain ⟨i, -, rfl⟩ := mem_map.1 hy
    exact ⟨i, rfl⟩
  choose f hf using hm
  have fi : Function.Injective f := fun h h' e => (S.1.orderEmbOfFin S.2).injective (by rw [← hf h, ← hf h', e])
  let π : Equiv.Perm (Fin T) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 fi)
  have hs : ∀ q : p.Idx, a ⬝ᵥ ψ (coal σ q) = 1 ∧ ψ (coal σ q) ⬝ᵥ ψ (coal σ q) ≤ 1 := fun q => hψ _
  refine ⟨p.Idx, inferInstance, inferInstance, coal σ, chain π fun q => ψ (coal σ q), chain_ok g π hs, fun q => ?_,
    fun _ => rfl, fun q => div_pos (Nat.cast_pos.2 (padding_pos q)) (by norm_num), fun h => by simp [chain, single, padding],
    (sum_crowd g).trans_le hC, chain_value g hT π hs hK hq hv⟩
  ext h
  simp only [chain, miss, mem_filter, mem_univ, true_and, coal, mem_compl, not_not, ← hf h]
  refine Iff.trans ?_ (mem_map' σ.toEmbedding).symm
  exact (inl_mem_disjSum (t := q.O)).symm.trans (mem_map' finSumFinEquiv.toEmbedding).symm

/-- Some placement does no worse than the mean. -/
theorem placed (g : p.Good) (hT : 0 < T) {K Q v C : ℝ} (hK : 0 < K) (hC : p.crowd ≤ C)
    (hq : ((∑ c ∈ range (2 * (o + 1) + 1), |p.weight c| : ℤ) : ℝ) ≤ Q)
    (hv : v * T ≤ 2 / (K * p.den) * p.linear - (1 / K ^ 2 * Q + 1 / (K ^ 2 * 200) * p.padded)) : Placed T (T + o) L C v := by
  intro M a ψ hψ
  let Ψ : Finset (Fin (T + o)) → Fin M → ℝ := fun B => if h : #Bᶜ = T - 1 then ψ ⟨Bᶜ, h⟩ else 0
  have hΨ : ∀ B, Ψ B ⬝ᵥ Ψ B ≤ 1 := fun B => by
    simp only [Ψ]; split_ifs
    · exact (hψ _).2
    · simp
  have hG : ∀ B B', |Ψ B ⬝ᵥ Ψ B'| ≤ 1 := fun B B' => by
    refine (sq_le_one_iff_abs_le_one _).1 ((sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
    simp_rw [sq]
    exact mul_le_one₀ (hΨ B) (sum_nonneg fun _ _ => mul_self_nonneg _) (hΨ B')
  obtain ⟨σ, hσ⟩ := exists_placement (fun B B' => Ψ B ⬝ᵥ Ψ B') hG (lacks (p := p)) card_lacks
    (fun q q' => ∑ r : Fin (L + 1), ∑ h, vec r h q * vec r h q') _ (fun c => p.weight c) fun φ => by
      simp_rw [card_inter_lacks]; exact sum_weight g φ
  refine ⟨⟨(univ.map (Fin.castAddEmb o)).map σ.toEmbedding, by simp⟩, carries g hT hψ σ _ rfl hK hC ?_ hv⟩
  have hc : ∀ q : p.Idx, #((lacks q).map σ.toEmbedding)ᶜ = T - 1 := fun q => (coal σ q).2
  simp only [Ψ, dif_pos (hc _)] at hσ
  push_cast at hq
  exact hσ.trans hq

/-- If the products read only the overlap, each set carries the chain. -/
theorem carries_all (g : p.Good) (hT : 0 < T) {a : Fin M → ℝ} {ψ : Sets (T + o) (T - 1) → Fin M → ℝ} (hψ : Sharing a ψ)
    {γ : ℕ → ℝ} (hγ : ∀ J J', ψ J ⬝ᵥ ψ J' = γ #(J.1 ∩ J'.1)) (S : Sets (T + o) T) {K Q v C : ℝ} (hK : 0 < K) (hC : p.crowd ≤ C)
    (hq : ∑ c ∈ range (2 * (o + 1) + 1), p.weight c * γ (T + o + c - 2 * (o + 1)) ≤ Q)
    (hv : v * T ≤ 2 / (K * p.den) * p.linear - (1 / K ^ 2 * Q + 1 / (K ^ 2 * 200) * p.padded)) : Carries L C v a ψ S := by
  obtain ⟨σ, hσ, -⟩ := exists_perm (B := univ.map (Fin.castAddEmb (n := T) o)) (B' := ∅) (C := S.1) (C' := ∅)
    (by simp [S.2]) rfl (by simp)
  refine carries g hT hψ σ S hσ.symm hK hC (le_trans (le_of_eq ?_) hq) hv
  rw [← sum_weight g fun c => γ (T + o + c - 2 * (o + 1))]
  refine sum_congr rfl fun q _ => sum_congr rfl fun q' _ => ?_
  rw [hγ, ← card_inter_lacks]
  congr 2
  have := card_union_add_card_inter (lacks q) (lacks q')
  have h2 := card_le_univ (lacks q ∪ lacks q')
  simp only [coal, ← compl_union, ← map_union, card_compl, card_map, card_lacks, Fintype.card_fin] at this h2 ⊢
  omega

end LowerBounds.Reject.Masked.Rows.Place.Plan
