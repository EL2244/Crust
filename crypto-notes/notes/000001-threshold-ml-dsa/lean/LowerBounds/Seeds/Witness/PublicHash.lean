import LowerBounds.Seeds.Witness.Stock
/-! # A public hash that every party reads

The dealt stock of the witness with many rounds, where each party also reads one point of the oracle in each round and
ignores its answer. That point is wide, so the premise of few wide points fails. Every coalition reads it, so no wide
point escapes a coalition, and the bound holds through that weaker premise. -/
noncomputable section
namespace LowerBounds.Seeds.Stock
open Finset Function LowerBounds.Entropy
open scoped Classical

/-- The dealt stock, with one point of the oracle that all parties read in each round. -/
def dealtRead (m : ℕ) : Scheme (Fin 4) Unit F5 (Fin m → F5 × F5) (Fin m → F5) F5 Unit F5 (Fin 4 → F5) m where
  f := 1
  hf := by simp
  late := {3}
  card_late := rfl
  coin _ := 1 / Fintype.card (Fin m → F5 × F5)
  hcoin := ⟨fun _ => by positivity, by simp⟩
  μ _ _ := 1 / 5
  hμ := ⟨fun _ _ => by norm_num, fun _ => by simp [ZMod.card]⟩
  setup r := .leaf fun i j => (r j).1 + (r j).2 * xi i
  reader j _ s _ := .node () fun _ => .leaf (if h : j < m then s ⟨j, h⟩ else 0)
  value _ _ := lineAt
  pub _ _ _ := ()
  seen _ _ _ v := v

theorem dealtRead_view {m : ℕ} (ω : (dealtRead m).Run) (j : ℕ) (i : Fin 4) : (dealtRead m).view ω j i =
    if h : j < m then (ω.1.1 ⟨j, h⟩).1 + (ω.1.1 ⟨j, h⟩).2 * xi i else 0 := rfl

theorem dealtRead_points {m : ℕ} (ω : (dealtRead m).Run) (j : ℕ) (i : Fin 4) : (dealtRead m).points ω j i = {()} := by
  simp [Scheme.points, dealtRead, Tree.reads]

theorem dealtRead_out {m : ℕ} (j : ℕ) (ω : (dealtRead m).Run) (A : Finset (Fin 4)) (hA : A.card = 1) :
    (dealtRead m).out ω j A = if h : j < m then (ω.1.1 ⟨j, h⟩).1 else 0 := by
  obtain ⟨i, rfl⟩ := card_eq_one.1 hA
  have k1 : ∀ a b : F5, 3 * (a + b * xi 1) - 2 * (a + b * xi 2) = a := by decide
  have k2 : ∀ a b : F5, 3 * (3 * (a + b * xi 0) - (a + b * xi 2)) = a := by decide
  have k3 : ∀ a b : F5, 2 * (a + b * xi 0) - (a + b * xi 1) = a := by decide
  change lineAt {i} (mask {i} ((dealtRead m).view ω j)) = _
  by_cases h : j < m <;> fin_cases i <;> simp [lineAt, mask, dealtRead_view, h, k1, k2, k3]

/-- **Witness for the weaker premise.** With one wide point read by all, quorums agree, no wide point escapes a
coalition and the seed is hidden, while the premise of few wide points fails. The theorem still gives `m/2` bits. -/
theorem stock_witness_public (m : ℕ) (hm : 1 ≤ m) : (dealtRead m).Agrees 1 ∧ (dealtRead m).FewMissed ∧
    (dealtRead m).Hidden 2 ∧ ¬ (dealtRead m).FewWide ∧ (m : ℝ) / 2 ≤ H (dealtRead m).w (dealtRead m).σ / Real.log 2 := by
  have hr : ∀ j ω, (dealtRead m).readers j ω () = univ := fun j ω => by
    ext i; simp [Scheme.readers, dealtRead_points]
  have a : (dealtRead m).Agrees 1 := agrees_of (dealtRead m) _ dealtRead_out
  have b : (dealtRead m).FewMissed := fun j _ => by
    have : ∀ ω, (dealtRead m).missed j ω = 0 := fun ω => by
      obtain ⟨i, hi⟩ := card_eq_one.1 ω.1.2.2
      simp [Scheme.missed, hr, ind, hi]
    simp [this]; norm_num
  have c : (dealtRead m).Hidden 2 := by
    let φ : ℕ → F5 → (dealtRead m).Run → (dealtRead m).Run := fun j t ω =>
      ((fun u => ω.1.1 u + if (u : ℕ) = j then (t * ∑ i ∈ ω.1.2.1, xi i, -t) else 0, ω.1.2), ω.2)
    have hp : ∀ j t ω u, (dealtRead m).probe u (φ j t ω) = (dealtRead m).probe u ω := fun j t ω u => by
      funext p; simp [Scheme.probe, dealtRead_points, Scheme.table, φ]
    refine hidden_of_shift _ φ (fun j t ω ω' e => ?_) (fun _ _ _ => rfl) (fun j _ t ω => ⟨?_, hp j t ω j⟩) fun j hj ω => ?_
    · simp only [φ, Prod.mk.injEq] at e
      refine Prod.ext (Prod.ext (funext fun u => ?_) e.1.2) e.2
      have := congrFun e.1.1 u
      rw [e.1.2] at this
      exact add_right_cancel this
    · have : ∀ u ≤ j, (dealtRead m).past u (φ j t ω) = (dealtRead m).past u ω := by
        intro u hu
        induction u with
        | zero =>
          obtain ⟨i, hi⟩ := card_eq_one.1 ω.1.2.2
          simp only [Scheme.past, φ, hi, mem_singleton, sum_singleton]
          congr 2; funext a; split_ifs with ha
          · subst ha; congr 1; funext v
            simp only [Scheme.state, dealtRead, Tree.eval]
            split_ifs <;> simp; ring
          · rfl
        | succ u ih =>
          have hv : (dealtRead m).view (φ j t ω) u = (dealtRead m).view ω u := by
            funext i; simp [dealtRead_view, φ, show u ≠ j by omega]
          simp only [Scheme.past, ih (by omega), hp, Scheme.seed, Scheme.out, hv]
          rfl
      exact this j le_rfl
    · obtain ⟨i, hi⟩ := card_eq_one.1 ω.1.2.2
      intro t t' e
      simp only [Scheme.seed, dealtRead_out j _ _ (dealtRead m).card_late, dif_pos hj, φ, if_true, hi, sum_singleton,
        Prod.fst_add, add_right_inj] at e
      revert i t t'
      exact fun i _ => (by decide : ∀ (i : Fin 4) (t t' : F5), t * xi i = t' * xi i → t = t') i
  have d : ¬ (dealtRead m).FewWide := fun h => by
    have := h 0 hm
    have hw : ∀ ω, (dealtRead m).wide 0 ω = 1 := fun ω => by
      simp only [Scheme.wide, Fintype.sum_unique, hr, ind, card_univ, Fintype.card_fin]; simp [dealtRead]
    simp only [hw, mul_one, (dealtRead m).w_mass.sum_one] at this
    simp [dealtRead] at this; norm_num at this
  refine ⟨a, b, c, d, ?_⟩
  have := stock _ _ _ _ _ _ _ _ _ m (dealtRead m) 1 2 (by norm_num) a (.inr b) c
  linarith

end LowerBounds.Seeds.Stock
