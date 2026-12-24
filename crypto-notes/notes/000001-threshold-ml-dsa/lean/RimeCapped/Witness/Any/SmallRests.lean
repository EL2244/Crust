import RimeCapped.Witness.Any.Premises
/-! # The variance of a rest in the small sharings -/
noncomputable section
namespace RimeCapped.Any.Wit
open Classical Finset Common Row

/-- A sum over the sets of one element. -/
theorem sum_one {n : ℕ} {p : Finset (Fin n) → Prop} [Fintype {U // p U}] (hp : ∀ U, p U ↔ #U = 1) (f : Finset (Fin n) → ℝ) :
    ∑ U : {U // p U}, f U.1 = ∑ a, f {a} := by
  rw [← sum_subtype (univ.image fun a => ({a} : Finset (Fin n))) fun U => by simp [hp, card_eq_one, eq_comm],
    sum_image fun _ _ _ _ h => singleton_injective h]
theorem sum_pair {n : ℕ} (hn : n = 3) {S : Finset (Fin n)} (hS : #S = 2) {i : Fin n} (hi : i ∈ S) (w : ℝ) :
    ∑ a : Fin n, ((if i ∉ ({a} : Finset (Fin n)) then (1 / #(S \ {a}) : ℝ) else 0) - if i ∉ ({a} : Finset (Fin n)) then w else 0) ^ 2 =
      (1 - w) ^ 2 + (1 / 2 - w) ^ 2 := by
  subst hn
  have c (a : Fin 3) : #(S \ {a}) = if a ∈ S then 1 else 2 := by
    rw [sdiff_singleton_eq_erase, card_erase_eq_ite, hS]
  simp only [c]
  obtain ⟨x, y, ne, rfl⟩ := card_eq_two.1 hS
  rw [Fin.sum_univ_three]
  fin_cases x <;> fin_cases y <;> fin_cases i <;> simp at ne hi ⊢ <;> ring
variable {G : Sharing} {i : Party G} {S : Signers G} {w v : ℝ}
theorem rest_three (hN : G.N = 3) (hT : G.ρ.T = 2) (hi : i ∈ S.1)
    (e : ∀ U : PieceSet G, ∑ X : Group G with i ∈ X.1 ∧ Disjoint U.1 X.1, G.weight #X.1 #(X.1 ∩ S.1) = if i ∉ U.1 then w else 0) :
    restVar i S = G.γ * ((1 - w) ^ 2 + (1 / 2 - w) ^ 2) + ∑ X : Group G with i ∈ X.1, G.weight #X.1 #(X.1 ∩ S.1) ^ 2 * G.v #X.1 := by
  rw [restVar]
  simp only [e]
  rw [sum_one (fun U => by rw [hT]) fun U => ((if i ∉ U then (1 / #(S.1 \ U) : ℝ) else 0) - if i ∉ U then w else 0) ^ 2,
    sum_pair hN (S.2.trans hT) hi]
theorem rest_single (hN : G.N = 3) (hT : G.ρ.T = 2) (hi : i ∈ S.1) (hs : G.sizes = {1}) (hw : G.weight = fun _ _ => w) (hv : G.v = fun _ => v) :
    restVar i S = G.γ * ((1 - w) ^ 2 + (1 / 2 - w) ^ 2) + w ^ 2 * v := by
  have one (P : Finset (Party G) → Prop) [DecidablePred P] (w : ℝ) : (∑ X : Group G, if i ∈ X.1 ∧ P X.1 then w else 0) = if P {i} then w else 0 := by
    rw [sum_one (fun U => by rw [hs, mem_singleton]) fun X => if i ∈ X ∧ P X then w else 0, sum_eq_single i] <;> simp +contextual [eq_comm]
  rw [rest_three (w := w) hN hT hi fun U => ?_]
  · rw [sum_filter]; simpa [hw, hv] using one (fun _ => True) (w ^ 2 * v)
  · rw [sum_filter]; simpa [hw] using one (Disjoint U.1) w
theorem rest_bare (hN : G.N = 3) (hT : G.ρ.T = 2) (hi : i ∈ S.1) (hs : G.sizes = ∅) : restVar i S = G.γ * (5 / 4) := by
  have : IsEmpty (Group G) := ⟨fun X => by simpa [hs] using X.2⟩
  rw [rest_three (w := 0) hN hT hi fun U => by simp]
  norm_num
variable {m : ℕ} {C : One}
theorem grid_rest (i : Party (grid m C)) (S : Signers (grid m C)) (hi : i ∈ S.1) : restVar i S = 25 / 16 :=
  (rest_single (w := 1 / 4) (v := 5) rfl rfl hi rfl rfl rfl).trans (by norm_num [grid])
theorem stock_rest (i : Party (stock m C)) (S : Signers (stock m C)) (hi : i ∈ S.1) : restVar i S = 5 / 4 :=
  (rest_bare rfl rfl hi rfl).trans (by norm_num [stock])
end RimeCapped.Any.Wit
