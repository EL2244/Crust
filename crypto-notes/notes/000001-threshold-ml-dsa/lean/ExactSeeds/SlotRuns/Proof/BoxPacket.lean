import SeedEngine.Proof.Spare
/-! Lagrange sums over the slots and a set of holders. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof
open Classical Finset Function Polynomial
open SeedEngine (Points Slots lagrange)
variable {H R σ ι : Type} [CommRing R]

/-- A Lagrange sum reads the values at its nodes only. -/
theorem lagrange_congr (x : ι → R) {T : Finset ι} {v v' : ι → R} (h : ∀ u ∈ T, v u = v' u) (z : R) :
    lagrange x T v z = lagrange x T v' z := sum_congr rfl fun u hu => by rw [h u hu]
/-- A Lagrange sum is additive in the values. -/
theorem lagrange_add (x : ι → R) (T : Finset ι) (v v' : ι → R) (z : R) :
    lagrange x T (fun u => v u + v' u) z = lagrange x T v z + lagrange x T v' z := by
  simp only [lagrange, add_mul, sum_add_distrib]
theorem lagrange_sub (x : ι → R) (T : Finset ι) (v v' : ι → R) (z : R) :
    lagrange x T (fun u => v u - v' u) z = lagrange x T v z - lagrange x T v' z := by
  simp only [lagrange, sub_mul, sum_sub_distrib]
/-- The same for values on slots and on holders. -/
theorem lagrange_elim_add (x : σ ⊕ H → R) (T : Finset (σ ⊕ H)) (τ τ' : σ → R) (v v' : H → R) (z : R) :
    lagrange x T (Sum.elim (fun s => τ s + τ' s) fun l => v l + v' l) z =
      lagrange x T (Sum.elim τ v) z + lagrange x T (Sum.elim τ' v') z := by
  rw [← lagrange_add]
  exact lagrange_congr x (by rintro (_ | _) - <;> rfl) z

/-- A Lagrange sum over the slots and the holders `T` gives the values of a polynomial of degree under the number of nodes. -/
theorem lagrange_slots [Fintype σ] {π : Points H R} (S : Slots π σ) (T : Finset H) {g : R[X]}
    (hd : g.degree < (Fintype.card σ + #T : ℕ)) {τ : σ → R} {v : H → R} (hτ : ∀ s, g.eval (S.a s) = τ s)
    (hv : ∀ l ∈ T, g.eval (π.x l) = v l) (z : R) :
    lagrange (Sum.elim S.a π.x) (univ.disjSum T) (Sum.elim τ v) z = g.eval z := by
  have at_ : ∀ u ∈ univ.disjSum T, Sum.elim τ v u = g.eval (Sum.elim S.a π.x u) := by
    rintro (s | l) h
    exacts [(hτ s).symm, (hv l (inr_mem_disjSum.1 h)).symm]
  by_cases z0 : g = 0
  · rw [lagrange, sum_eq_zero fun u hu => by rw [at_ u hu, z0, eval_zero, zero_mul], z0, eval_zero]
  refine SeedEngine.Proof.lagrange_eval _ _ ?_ ?_ at_ z
  · rintro (i | i) - (k | k) - ne
    · exact S.apart i k fun e => ne (e ▸ rfl)
    · exact S.slot i k
    · simpa using (S.slot k i).neg
    · exact π.apart i k fun e => ne (e ▸ rfl)
  · rw [card_disjSum, card_univ]
    exact (natDegree_lt_iff_degree_lt z0).2 hd

/-- Once `n_h - κ` honest parties have sent, the slots, the corrupt online parties and these senders are as many nodes as there are
online parties, or more. -/
theorem nodes_enough [DecidableEq H] {O C E : Finset H} {κ : ℕ} (hE : E ⊆ O \ C) (h : ¬ #E + κ < #(O \ C)) :
    #O ≤ κ + #(O ∩ C ∪ E) := by
  rw [card_union_of_disjoint (disjoint_left.2 fun l a b => (mem_sdiff.1 (hE b)).2 (mem_inter.1 a).2)]
  have := card_sdiff_add_card_inter O C
  omega

/-- The form that messages for bundles use: a polynomial of degree under the number of online parties is read back from the slots, the
corrupt online parties and enough honest senders. -/
theorem lagrange_online [Fintype σ] [DecidableEq H] {π : Points H R} (S : Slots π σ) {O C E : Finset H} (hE : E ⊆ O \ C)
    (h : ¬ #E + Fintype.card σ < #(O \ C)) {g : R[X]} (hd : g.degree < #O) {τ : σ → R} {v : H → R}
    (hτ : ∀ s, g.eval (S.a s) = τ s) (hv : ∀ l ∈ O ∩ C ∪ E, g.eval (π.x l) = v l) (z : R) :
    lagrange (Sum.elim S.a π.x) (univ.disjSum (O ∩ C ∪ E)) (Sum.elim τ v) z = g.eval z :=
  lagrange_slots S _ (hd.trans_le (Nat.cast_le.2 (nodes_enough hE h))) hτ hv z
end ExactSeeds.SlotRuns.Proof
