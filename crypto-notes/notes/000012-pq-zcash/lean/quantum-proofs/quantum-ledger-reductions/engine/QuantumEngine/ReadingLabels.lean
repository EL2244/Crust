import QuantumEngine.PurifiedRunMean
/-! Readings give labels, and the bad-set bound in the two-oracle model. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

open Classical
variable {W X Y Pt Val : Type} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val] [Nonempty Val]

theorem opt_tau {x Λ ε r : ℝ} (hΛ : 0 < Λ) (hε : 0 ≤ ε) (hr : 0 ≤ r)
    (h : ∀ τ, 0 < τ → x ≤ (1 + ε / τ) * (τ * Λ ^ 2 + r)) : x ≤ (Λ * √ε + √r) ^ 2 := by
  have a := Real.sq_sqrt hε
  have b := Real.sq_sqrt hr
  have a0 := Real.sqrt_nonneg ε
  have b0 := Real.sqrt_nonneg r
  generalize √ε = e at *
  generalize √r = s at *
  subst a b
  rcases (mul_nonneg a0 b0).eq_or_lt with z | z
  · refine le_of_forall_pos_le_add fun δ hδ => (h (δ / Λ ^ 2) (by positivity)).trans_eq ?_
    rcases mul_eq_zero.1 z.symm with z | z <;> subst z <;> field_simp <;> ring
  · have e0 : e ≠ 0 := fun k => by simp [k] at z
    have s0 : s ≠ 0 := fun k => by simp [k] at z
    refine (h (e * s / Λ) (by positivity)).trans_eq ?_
    field_simp; ring

section lab
variable {A Lab : Type} [Fintype A] [Fintype Lab] {𝒜 : LayerBudget.Lay A Pt Val} {d q qc Q : ℕ} (L : LayerBudget.Flags 𝒜 d) {c : ℕ → ℝ}
  (Λ : LayerBudget.Labels 𝒜 Lab c)
theorem LayerBudget.Labels.bad {rb ϵ g p : ℝ} (hr : 0 < qc + rb) (hg : 0 < g) (hϵ : 0 ≤ ϵ) {𝒵 : Finset Pt} (B : L.Bud 𝒵 q qc Q)
    (hq : q ≤ d * g ^ 2) (shows : Pt → A → Prop) (hshow : ∀ a, ((𝒵.filter fun z => shows z a).card : ℝ) ≤ rb)
    (ok0 : Pt → Finset Val) (ne : ∀ z, (ok0 z).Nonempty) (p0 : 0 ≤ p) (hp : ∀ z, ((ok0 z).card : ℝ) ≤ p * Fintype.card Val)
    (Bad : Pt → Lab → Finset Val) (sub : ∀ z l, Bad z l ⊆ ok0 z) (hB : ∀ z l, ((Bad z l).card : ℝ) ≤ ϵ * Fintype.card Val) :
    ‖pj (fun b => ∃ z ∈ 𝒵, shows z b.1 ∧ b.2 z ∈ Bad z (Λ.lab z b)) 𝒜.φ‖ ^ 2
      ≤ ((2 * d * g + √(qc + rb)) * √ϵ + √((∑ t ∈ range 𝒜.q, c (t + 1)) ^ 2 * (min 1 (2 * √p + p) * Q))) ^ 2 := by
  have hs := Real.sqrt_pos.2 hr
  refine opt_tau (by positivity) hϵ (by positivity) fun τ hτ => ?_
  have cv : (0 : ℝ) < Fintype.card Val := by exact_mod_cast Fintype.card_pos
  have dp := fun z => QuantumRewinding.dens_pos (ne z)
  have k := Λ.forks L hr hg hτ.le B hq (fun z _ => ok0 z) (fun z _ => ne z) ok0 (fun _ _ => Subset.rfl) p0 hp
    (fun z _ b => b.2 z ∈ ok0 z) shows hshow (fun _ _ _ h _ => h) (τ := fun z _ => τ / QuantumRewinding.dens ok0 z) (w := fun _ _ => 1)
    (cb := 1) (fun z _ => div_pos hτ (dp z)) (fun _ _ => one_pos.le) (fun _ _ => le_rfl) one_pos.le
    fun z _ => ((one_mul _).trans (div_mul_cancel₀ _ (dp z).ne')).le
  simp only [one_mul] at k
  refine le_trans ?_ (mul_le_mul_of_nonneg_left k (by positivity))
  rw [← Finset.sum_coe_sort, ← Fintype.sum_prod_type', Finset.mul_sum]
  refine (pj_union (r := fun (x : 𝒵 × Lab) b =>
    (b.2 x.1 ∈ Bad x.1 x.2 ∧ b.2 x.1 ∈ ok0 x.1 ∧ shows x.1 b.1) ∧ Λ.lab x.1 b = x.2)
    (fun b ⟨z, hz, h1, h2⟩ => ⟨(⟨z, hz⟩, _), ⟨h2, sub _ _ h2, h1⟩, rfl⟩) _).trans (Finset.sum_le_sum fun x _ => ?_)
  have := bad_challenge (LayerBudget.fw_diag L hr hg x.1) x.1 (ne x.1) (Bad x.1 x.2) (ε := ϵ / QuantumRewinding.dens ok0 x.1)
    (div_pos hτ (dp x.1)) ((Nat.cast_le.2 (Finset.card_le_card inter_subset_right)).trans ((hB _ _).trans_eq (by
      have : (0 : ℝ) < (ok0 x.1).card := by exact_mod_cast (ne x.1).card_pos
      rw [QuantumRewinding.dens]; field_simp)))
    (fun b => b.2 x.1 ∈ ok0 x.1 ∧ shows x.1 b.1) (Λ.M x.1 x.2 𝒜.φ)
  rw [pj_mul, (pj_proj _).ev_eq, ev_smul, div_div_div_cancel_right₀ (dp x.1).ne'] at this
  rw [← pj_mul]; exact this
end lab

variable {Pl Lab : Type} [Fintype Lab] [LinearOrder X]
/-- Γ-readings: for each point z a decision tree, chosen from the coin cells other than C_z, with at most Γ lookups
at one place on every database. -/
structure Reading (pl : X → Pl) (Y Pt Val Lab : Type) [DecidableEq Y] [DecidableEq Pt] (Γ : ℕ) where
  rd : Pt → (Pt → Val) → Tr Pl X Y Lab
  own : ∀ z g v, rd z (Function.update g z v) = rd z g
  few : ∀ z g D π, (rd z g).count (lk pl D) π ≤ Γ
variable {pl : X → Pl} {Γ : ℕ} (R : Reading pl Y Pt Val Lab Γ) (𝒯 : Two W X Y Pt Val)
/-- The value Z of Rd_z on a basis state. -/
def Reading.val (z : Pt) (b : B2 W X Y Pt Val) : Lab := (R.rd z b.2).eval (lk pl b.1.2)
theorem Reading.near (z : Pt) (t : ℕ) : Near (fun l => pj fun b => R.val z b = l)
    (Cs (𝒯.nad t) * 𝒯.N t * Cs (𝒯.nad t)) (4 * √(Γ / Fintype.card Y)) :=
  near_query (ℓ := at' (𝒯.nad t)) (fun b => by
    have := (Tr.few pl b.1.2 (𝒯.nad t b.1.1) (R.rd z b.2)).trans (R.few _ _ _ _)
    exact_mod_cast this) (Nat.cast_nonneg _) (𝒯.N_uni t) fun l => pj_onW fun _ _ _ _ _ => Iff.rfl
def Reading.labels : LayerBudget.Labels 𝒯.comp Lab fun _ => 4 * √(Γ / Fintype.card Y) where
  lab := R.val
  own z a g v := by simp only [Reading.val, R.own]
  query t _ z l := by rw [𝒯.comp_O]; exact pj_onW fun _ _ _ _ _ => Iff.rfl
  step t _ z := by
    rw [𝒯.comp_U]
    exact ((Near.of_comm fun l => pj_onW fun _ _ _ _ _ => Iff.rfl).mul (R.near 𝒯 z t) (𝒯.V_uni _) (𝒯.N'_uni t)).mono
      (zero_add _).le
theorem res_eq (Q Γ : ℕ) (N : ℝ) (hN : 0 ≤ N) : (∑ _t ∈ range Q, 4 * √(Γ / N)) ^ 2 = 16 * Γ * Q ^ 2 / N := by
  rw [Finset.sum_const, card_range, nsmul_eq_mul, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
variable {𝒯} {d q qc Q : ℕ} (f : 𝒯.Fl d)
theorem kappa {rb ϵ k g p : ℝ} (hr : 0 < qc + rb) (hg : 0 < g) (hϵ : 0 ≤ ϵ) {𝒵 : Finset Pt} (B : f.Bud 𝒵 q qc Q)
    (hq : q ≤ d * g ^ 2) (shows : Pt → W → Prop) (hshow : ∀ w, ((𝒵.filter fun z => shows z w).card : ℝ) ≤ rb)
    (ok0 : Pt → Finset Val) (ne : ∀ z, (ok0 z).Nonempty) (p0 : 0 ≤ p) (hp : ∀ z, ((ok0 z).card : ℝ) ≤ p * Fintype.card Val)
    (Bad : Pt → Lab → Finset Val) (sub : ∀ z l, Bad z l ⊆ ok0 z) (hB : ∀ z l, ((Bad z l).card : ℝ) ≤ ϵ * Fintype.card Val)
    (log : W → DB X Y) (hk : ∀ w, ((univ.filter fun x => log w x ≠ none).card : ℝ) ≤ k) (tr : 𝒯.True' log)
    (acc : W → (Pt → Val) → Prop) (good : B2 W X Y Pt Val → Prop)
    (RB : ∀ b, acc b.1.1 b.2 → Cons pl (log b.1.1) b.1.2 →
      (∀ z ∈ 𝒵, shows z b.1.1 → b.2 z ∉ Bad z (R.val z b)) → good b) :
    𝒯.Pr acc - ‖pj (fun b => acc b.1.1 b.2 ∧ Cons pl (log b.1.1) b.1.2 ∧ good b) 𝒯.comp.φ‖ ^ 2
      ≤ ((2 * d * g + √(qc + rb)) * √ϵ + √(16 * Γ * 𝒯.q ^ 2 * (min 1 (2 * √p + p) * Q) / Fintype.card Y)) ^ 2
        + (2 * k + 32 / 9 * 𝒯.q ^ 3) / Fintype.card Y := by
  have a := (R.labels 𝒯).bad f.flags hr hg hϵ B.bud hq (fun z a => shows z a.1) (fun a => by convert hshow a.1) ok0 ne p0 hp
    Bad sub hB
  rw [res_eq _ _ _ (Nat.cast_nonneg _), div_mul_eq_mul_div] at a
  rw [sub_le_iff_le_add', ← 𝒯.comp_pr]
  refine (pj_le_or (fun b h => ?_) _).trans (add_le_add le_rfl ((pj_le_or (fun b h => h) _).trans
    (add_le_add a (𝒯.record' pl log hk tr))))
  by_contra c
  push Not at c
  exact c.1 h c.2.2 (RB b h c.2.2 c.2.1)

end QueryEngine
