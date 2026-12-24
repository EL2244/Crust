import Quantum.Proof.RationalDist
import Quantum.Statement.Shadow
import Common.OracleGames.Proof.AlikeLaw
import Common.Oracle
import Common.Prog
/-! # Each tree lies near a tree that programs with coins play

The new tree is chosen with no regard to the vector, since answers of oracles move the vector. The bound is linear in
three masses. The factor l on the distance of the vectors shrinks at each operation and stays above 1/(2 κ), and the
share η for new errors halves at each draw and each operation. -/
noncomputable section
namespace Quantum.Rat
open Classical Matrix Finset Common Approx
open scoped ENNReal
variable {I Q α β σ : Type} {R : Q → Type} {S : Regs}

/-- On each branch the operations keep the norm and the routines draw nothing. -/
def Good : Tree S Q R α → Prop
  | .ret _ => True
  | .draw p k => ∀ b ∈ p.support, Good (k b)
  | .ask _ k => ∀ r, Good (k r)
  | .act _ op k => ∑ i, (op i)ᴴ * op i = 1 ∧ ∀ i, Good (k i)
  | .layer _ f k => (∀ x, NoDraw (f x)) ∧ Good k
theorem good_of_caps {t : Tree S Q R α} {o ok q d h} (c : t.Caps o ok q d h) (n : ∀ f, ok f → NoDraw f) : Good t := by
  induction t generalizing q d h with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (c b hb)
  | ask x k ih => exact fun r => ih r (c.2 r)
  | act m op k ih => exact ⟨c.1, fun i => ih i (c.2 i)⟩
  | layer l f k ih => exact ⟨fun x => n _ (c.1 x), ih c.2.2.2⟩
def bound (κ l η : ℝ) (ψ ψ' : S.Basis → ℂ) : ℝ := l * mass (ψ - ψ') + κ * (mass ψ + mass ψ') + η * mass ψ'
/-- What the new tree t' must meet. -/
def Nearby (κ l η : ℝ) (t t' : Tree S Q R α) : Prop :=
  (∀ o ok q d h, t.Caps o ok q d h → t'.Caps o ok q d h) ∧ (∀ ψ, RatVec ψ → Played (t'.shadow ψ)) ∧
  (Good t → ∀ (σ : Type) (host : (x : Q) → σ → PMF (R x × σ)) s ψ ψ',
    dist (weighed host t ψ s) (weighed host t' ψ' s) ≤ .ofReal (bound κ l η ψ ψ'))
theorem nearby_stop {κ l η : ℝ} {t : Tree S Q R α} (a : α) (h : ¬ Good t) : Nearby κ l η t (.ret a) :=
  ⟨fun _ _ _ _ _ _ => trivial, fun _ _ => .ret a, fun g => (h g).elim⟩
theorem bound_nonneg {κ l η : ℝ} (hκ : 0 ≤ κ) (hl : 0 ≤ l) (hη : 0 ≤ η) (ψ ψ' : S.Basis → ℂ) : 0 ≤ bound κ l η ψ ψ' := by
  have := mass_nonneg ψ; have := mass_nonneg ψ'; have := mass_nonneg (ψ - ψ')
  unfold bound; positivity
/-- The bounds of the outcomes and the lost mass fit into the bound of the operation. -/
theorem bound_act {ι : Type} [Fintype ι] {op K : ι → Matrix S.Basis S.Basis ℂ} {B : Matrix S.Basis S.Basis ℂ} {κ l l' η τ δ : ℝ}
    (h : ∑ o, (op o)ᴴ * op o = 1) (hB : ∀ ψ, ∑ o, mass (K o *ᵥ ψ) + mass (B *ᵥ ψ) = mass ψ)
    (hK : ∀ ψ, ∑ o, mass ((op o - K o) *ᵥ ψ) ≤ δ * mass ψ) (hκ : 0 ≤ κ) (hl' : 0 ≤ l') (hη : 0 < η) (hτ : 0 < τ)
    (e : l' * (1 + τ) ≤ l) (e' : (l' * (1 + 1 / τ) + (1 + 1 / (η / 4))) * δ ≤ η / 4) (ψ ψ' : S.Basis → ℂ) :
    ∑ o, bound κ l' (η / 2) (op o *ᵥ ψ) (K o *ᵥ ψ') + mass (B *ᵥ ψ') ≤ bound κ l η ψ ψ' := by
  have m0 := mass_nonneg ψ'; have m1 := mass_nonneg (ψ - ψ'); have mB := mass_nonneg (B *ᵥ ψ')
  have a1 : ∑ o, mass (op o *ᵥ ψ - K o *ᵥ ψ') ≤ (1 + τ) * mass (ψ - ψ') + (1 + 1 / τ) * (δ * mass ψ') := by
    calc _ ≤ ∑ o, ((1 + τ) * mass (op o *ᵥ (ψ - ψ')) + (1 + 1 / τ) * mass ((op o - K o) *ᵥ ψ')) :=
          sum_le_sum fun o _ => by
            rw [show op o *ᵥ ψ - K o *ᵥ ψ' = op o *ᵥ (ψ - ψ') + (op o - K o) *ᵥ ψ' by rw [mulVec_sub, sub_mulVec]; abel]
            exact mass_add_le _ _ hτ
      _ ≤ _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_mass h]; gcongr; exact hK ψ'
  have a2 : mass ψ' ≤ (1 + η / 4) * ∑ o, mass (K o *ᵥ ψ') + (1 + 1 / (η / 4)) * (δ * mass ψ') := by
    calc mass ψ' = ∑ o, mass (op o *ᵥ ψ') := (sum_mass h ψ').symm
      _ ≤ ∑ o, ((1 + η / 4) * mass (K o *ᵥ ψ') + (1 + 1 / (η / 4)) * mass ((op o - K o) *ᵥ ψ')) :=
          sum_le_sum fun o _ => by
            rw [show op o *ᵥ ψ' = K o *ᵥ ψ' + (op o - K o) *ᵥ ψ' by rw [sub_mulVec]; abel]
            exact mass_add_le _ _ (by positivity)
      _ ≤ _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]; gcongr; exact hK ψ'
  simp only [bound, sum_add_distrib, ← mul_sum, sum_mass h]
  have hb := hB ψ'
  set k := ∑ o, mass (K o *ᵥ ψ')
  have kle : k ≤ mass ψ' := by linarith
  have b1 := mul_le_mul_of_nonneg_left a1 hl'
  have b2 := mul_le_mul_of_nonneg_right e m1
  have b3 := mul_le_mul_of_nonneg_right e' m0
  have b4 := mul_le_mul_of_nonneg_left kle hκ
  have b5 := mul_le_mul_of_nonneg_left kle hη.le
  nlinarith
theorem nearby_act [Nonempty α] {κ l η : ℝ} (hκ : 0 < κ) (hl : 1 / 2 < l * κ) (hη : 0 < η) {m : ℕ}
    (op : Fin (m + 1) → Matrix S.Basis S.Basis ℂ) (k : Fin (m + 1) → Tree S Q R α)
    (ih : ∀ o l η, 1 / 2 < l * κ → 0 < η → ∃ t', Nearby κ l η (k o) t') : ∃ t', Nearby κ l η (.act m op k) t' := by
  obtain ⟨a⟩ := ‹Nonempty α›
  by_cases h : ∑ o, (op o)ᴴ * op o = 1
  swap
  · exact ⟨_, nearby_stop a fun g => h g.1⟩
  have l0 : 0 < l := by
    by_contra c; nlinarith [not_lt.1 c]
  obtain ⟨τ, hτ, hl'⟩ : ∃ τ : ℝ, 0 < τ ∧ 1 / 2 < l / (1 + τ) * κ := by
    refine ⟨l * κ - 1 / 2, by linarith, ?_⟩
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]; linarith
  set l' := l / (1 + τ) with hl'e
  have l1 : 0 ≤ l' := by positivity
  set C := l' * (1 + 1 / τ) + (1 + 1 / (η / 4)) with hC
  have C0 : 0 < C := by positivity
  obtain ⟨K, rat, lose, near⟩ := exists_ops h (δ := η / 4 / C) (by positivity)
  obtain ⟨B, hB⟩ := exists_rest K lose
  choose k' hk using fun o => ih o l' (η / 2) hl' (half_pos hη)
  let op' : Fin (m + 2) → Matrix S.Basis S.Basis ℂ := Fin.snoc (α := fun _ => _) K B
  let k'' : Fin (m + 2) → Tree S Q R α := Fin.snoc (α := fun _ => _) k' (.ret a)
  have keep : ∑ o, (op' o)ᴴ * op' o = 1 := by
    rw [Fin.sum_univ_castSucc]; simpa only [op', Fin.snoc_castSucc, Fin.snoc_last] using hB
  have rest (ψ : S.Basis → ℂ) : ∑ o, mass (K o *ᵥ ψ) + mass (B *ᵥ ψ) = mass ψ := by
    have := sum_mass keep ψ
    rw [Fin.sum_univ_castSucc] at this; simpa only [op', Fin.snoc_castSucc, Fin.snoc_last] using this
  refine ⟨.act (m + 1) op' k'', fun o ok q d n c => ⟨keep, fun i => ?_⟩, fun ψ hψ => ?_, fun g σ host s ψ ψ' => ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [k'', Fin.snoc_last]; trivial
    · simp only [k'', Fin.snoc_castSucc]; exact (hk i).1 _ _ _ _ _ (c.2 i)
  · obtain ⟨N, φ, e⟩ := born_exact op' ψ (fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [op', Fin.snoc_last]
        rw [eq_sub_of_add_eq' (rest ψ)]
        exact sub_mem hψ.mass (Subfield.sum_mem _ fun o _ => ((rat o).mulVec hψ).mass)
      · simp only [op', Fin.snoc_castSucc]; exact ((rat i).mulVec hψ).mass) hψ.mass
    rw [Tree.shadow, e]
    refine .draw φ fun j => ?_
    generalize φ j = i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [k'', Fin.snoc_last]; exact .ret a
    · simp only [k'', op', Fin.snoc_castSucc]; exact (hk i).2.1 _ ((rat i).mulVec hψ)
  · rw [weighed_act host h, weighed_act host keep]
    simp only [Fin.sum_univ_castSucc (n := m + 1), op', k'', Fin.snoc_castSucc, Fin.snoc_last]
    refine (dist_sum _ _ _).trans ?_
    rw [tsum_weighed]
    refine (add_le_add (sum_le_sum fun o _ => (hk o).2.2 (g.2 o) σ host s _ _) le_rfl).trans ?_
    have b0 (o) := bound_nonneg hκ.le l1 (half_pos hη).le (op o *ᵥ ψ) (K o *ᵥ ψ')
    rw [← ENNReal.ofReal_sum_of_nonneg fun o _ => b0 o, ← ENNReal.ofReal_add (sum_nonneg fun o _ => b0 o) (mass_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (bound_act h rest near hκ.le l1 hη hτ (le_of_eq ?_) (le_of_eq ?_) ψ ψ')
    · rw [hl'e]; field_simp
    · rw [← hC]; field_simp
end Quantum.Rat
