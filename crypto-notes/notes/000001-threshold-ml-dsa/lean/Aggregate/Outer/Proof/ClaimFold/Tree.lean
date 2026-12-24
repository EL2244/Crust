import Aggregate.Outer.Proof.ClaimFold.Algebra

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical ENNReal

namespace Aggregate.Iop.ClaimFold.Tree

section Uniform

variable {E : Type} [Fintype E]

theorem pr_uniform_le [Nonempty E] (B : Set E) (n : ℕ) (hB : B.ncard ≤ n) :
    Pr (PMF.uniformOfFintype E) B ≤ line E n := by
  unfold Pr line
  rw [PMF.toOuterMeasure_uniformOfFintype_apply]
  gcongr
  rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
  exact_mod_cast hB

end Uniform

section Doom

variable {E : Type} [Field E] [Fintype E] {ι : Type} [Fintype ι] {J : ℕ}

theorem rounds_doomed [CharP E 2] (hR : RoundStmt) (hL : LastStmt) (f : (ι → Bool) → E)
    (S : Finset ι) (γ : E) (P : Fin J → ι → E) :
    ∀ (ks : List ι) (Q : ι → E) (claim : E), claim ≠ truth S f γ P ks Q →
      Doomed (line E 2) (Holds (extension f)) (rounds S γ P ks Q claim)
  | [], Q, claim, h => by
      simp only [rounds, doomed_send]
      intro v
      rw [doomed_check]
      intro hv
      exact hL E ι J f S γ P Q claim v h hv
  | k :: ks, Q, claim, h => by
      simp only [rounds, chalE, doomed_send]
      intro c
      refine doomed_chal_of_bad
        {r | nextClaim claim c.1 c.2 r = truth S f γ P ks (Function.update Q k r)} ?_ ?_
      · exact pr_uniform_le _ 2 (hR E ι J f S γ P k ks Q claim c.1 c.2 h)
      · intro r hr
        exact rounds_doomed hR hL f S γ P ks _ _ hr

theorem many_fold_of (hG : GammaStmt) (hC : CubeStmt) (hR : RoundStmt) (hL : LastStmt) :
    FoldStmt := by
  intro E _ _ _ ι _ J f S fix ord P v hS hH hfalse
  have key : ∀ γ, ¬ Doomed (line E 2) (Holds (extension f)) (afterGamma S fix ord P v γ) →
      batch γ v = batch γ (fun j => extension f (P j)) := by
    intro γ hγ
    by_contra hne
    apply hγ
    unfold afterGamma
    apply rounds_doomed hR hL
    rw [← hC E ι J f S fix ord P γ hS hH]
    exact hne
  have hpr : Pr (PMF.uniformOfFintype E)
      {γ | ¬ Doomed (line E 2) (Holds (extension f)) (afterGamma S fix ord P v γ)} ≤
        line E (J - 1) :=
    le_trans (MeasureTheory.measure_mono fun γ hγ => key γ hγ)
      (pr_uniform_le _ _ (hG E ι J f P v hfalse))
  refine ⟨hpr, ?_⟩
  unfold chalE
  refine doomed_chal_of_bad _ (le_trans hpr (le_max_left _ _)) ?_
  intro γ hγ
  exact (not_not.mp hγ).mono (le_max_right _ _) fun _ h => h

end Doom

section Complete

variable {E : Type} [Field E] {ι : Type} [Fintype ι] {J : ℕ}

def Aff (h : E → E) : Prop := ∃ a b : E, ∀ r, h r = a + b * r

def Quad (h : E → E) : Prop := ∃ a b c : E, ∀ r, h r = a + b * r + c * r ^ 2

theorem aff_const (a : E) : Aff fun _ : E => a := ⟨a, 0, fun r => by ring⟩

theorem aff_id_add (a : E) : Aff fun r : E => a + r := ⟨a, 1, fun r => by ring⟩

theorem Aff.add {h g : E → E} (hh : Aff h) (hg : Aff g) : Aff fun r => h r + g r := by
  obtain ⟨a, b, hab⟩ := hh; obtain ⟨c, d, hcd⟩ := hg
  exact ⟨a + c, b + d, fun r => by beta_reduce; rw [hab, hcd]; ring⟩

theorem Aff.const_mul {h : E → E} (hh : Aff h) (c : E) : Aff fun r => c * h r := by
  obtain ⟨a, b, hab⟩ := hh
  exact ⟨c * a, c * b, fun r => by beta_reduce; rw [hab]; ring⟩

theorem Aff.mul_const {h : E → E} (hh : Aff h) (c : E) : Aff fun r => h r * c := by
  obtain ⟨a, b, hab⟩ := hh
  exact ⟨a * c, b * c, fun r => by beta_reduce; rw [hab]; ring⟩

theorem aff_sum {α : Type} (s : Finset α) (h : α → E → E) (hh : ∀ x ∈ s, Aff (h x)) :
    Aff fun r => ∑ x ∈ s, h x r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, fun r => by simp⟩
  | insert x s hx ih =>
      have h1 := hh x (Finset.mem_insert_self x s)
      have h2 := ih fun y hy => hh y (Finset.mem_insert_of_mem hy)
      simpa [Finset.sum_insert hx] using h1.add h2

theorem Aff.mul {h g : E → E} (hh : Aff h) (hg : Aff g) : Quad fun r => h r * g r := by
  obtain ⟨a, b, hab⟩ := hh; obtain ⟨c, d, hcd⟩ := hg
  exact ⟨a * c, a * d + b * c, b * d, fun r => by beta_reduce; rw [hab, hcd]; ring⟩

theorem quad_const (a : E) : Quad fun _ : E => a := ⟨a, 0, 0, fun r => by ring⟩

theorem Quad.add {h g : E → E} (hh : Quad h) (hg : Quad g) : Quad fun r => h r + g r := by
  obtain ⟨a, b, c, habc⟩ := hh; obtain ⟨a', b', c', h'⟩ := hg
  exact ⟨a + a', b + b', c + c', fun r => by beta_reduce; rw [habc, h']; ring⟩

omit [Fintype ι] in
theorem aff_prod_update (S : Finset ι) (a x : ι → E) (k : ι) :
    Aff fun r => ∏ k' ∈ S, (1 + a k' + Function.update x k r k') := by
  by_cases hk : k ∈ S
  · have : ∀ r, ∏ k' ∈ S, (1 + a k' + Function.update x k r k') =
        (1 + a k + r) * ∏ k' ∈ S.erase k, (1 + a k' + x k') := by
      intro r
      rw [← Finset.mul_prod_erase S _ hk]
      congr 1
      · simp
      · apply Finset.prod_congr rfl
        intro k' hk'
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk')]
    simp only [this]
    exact (aff_id_add (1 + a k)).mul_const _
  · have : ∀ r, ∏ k' ∈ S, (1 + a k' + Function.update x k r k') = ∏ k' ∈ S, (1 + a k' + x k') := by
      intro r
      apply Finset.prod_congr rfl
      intro k' hk'
      have : k' ≠ k := fun h => hk (h ▸ hk')
      rw [Function.update_of_ne this]
    simp only [this]
    exact aff_const _

omit [Fintype ι] in
theorem aff_eqOn_right (S : Finset ι) (a x : ι → E) (k : ι) :
    Aff fun r => eqOn S a (Function.update x k r) := aff_prod_update S a x k

omit [Fintype ι] in
theorem aff_eqOn_left (S : Finset ι) (b x : ι → E) (k : ι) :
    Aff fun r => eqOn S (Function.update x k r) b := by
  have : ∀ r, eqOn S (Function.update x k r) b = ∏ k' ∈ S, (1 + b k' + Function.update x k r k') := by
    intro r; unfold eqOn; apply Finset.prod_congr rfl; intro k' _; ring
  simp only [this]
  exact aff_prod_update S b x k

omit [Fintype ι] in
theorem aff_weight (S : Finset ι) (γ : E) (P : Fin J → ι → E) (x : ι → E) (k : ι) :
    Aff fun r => weight S γ P (Function.update x k r) := by
  unfold weight batch
  exact aff_sum _ _ fun j _ => (aff_eqOn_right S (P j) x k).const_mul _

theorem aff_extension (f : (ι → Bool) → E) (x : ι → E) (k : ι) :
    Aff fun r => extension f (Function.update x k r) := by
  unfold extension
  exact aff_sum _ _ fun y _ => (aff_eqOn_left univ _ x k).const_mul _

omit [Fintype ι] in
theorem quad_cubeSum (g : (ι → E) → E) (k : ι) (hg : ∀ Q, Quad fun r => g (Function.update Q k r)) :
    ∀ (ks : List ι) (Q : ι → E), Quad fun r => cubeSum g ks (Function.update Q k r)
  | [], Q => by simpa [cubeSum] using hg Q
  | k' :: ks, Q => by
      simp only [cubeSum]
      by_cases hk : k' = k
      · have e : ∀ (b : E) (r : E), Function.update (Function.update Q k r) k' b =
            Function.update Q k' b := fun b r => by rw [hk, Function.update_idem]
        simp only [e]
        exact quad_const _
      · have e : ∀ (b : E) (r : E), Function.update (Function.update Q k r) k' b =
            Function.update (Function.update Q k' b) k r := fun b r =>
          Function.update_comm (Ne.symm hk) r b Q
        simp only [e]
        exact (quad_cubeSum g k hg ks _).add (quad_cubeSum g k hg ks _)

theorem quad_truth (f : (ι → Bool) → E) (S : Finset ι) (γ : E) (P : Fin J → ι → E) (k : ι)
    (ks : List ι) (Q : ι → E) :
    Quad fun r => truth S f γ P ks (Function.update Q k r) := by
  unfold truth
  exact quad_cubeSum _ k (fun Q' => (aff_weight S γ P Q' k).mul (aff_extension f Q' k)) ks Q

theorem rounds_wins [CharP E 2] [Fintype E] (f : (ι → Bool) → E) (S : Finset ι) (γ : E)
    (P : Fin J → ι → E) :
    ∀ (ks : List ι) (Q : ι → E) (claim : E), claim = truth S f γ P ks Q →
      Wins (Holds (extension f)) (rounds S γ P ks Q claim)
  | [], Q, claim, h => by
      refine ⟨extension f Q, ?_⟩
      have hc : extension f Q * weight S γ P Q = claim := by
        rw [h]; simp [truth, cubeSum, mul_comm]
      simp only [check, hc, if_true]
      rfl
  | k :: ks, Q, claim, h => by
      obtain ⟨a, b, c, hq0⟩ := quad_truth f S γ P k ks Q
      have hq : ∀ r, truth S f γ P ks (Function.update Q k r) = a + b * r + c * r ^ 2 := hq0
      have h0 : truth S f γ P ks (Function.update Q k 0) = a := by rw [hq]; ring
      have h1 : truth S f γ P ks (Function.update Q k 1) = a + b + c := by rw [hq]; ring
      have hsplit : truth S f γ P (k :: ks) Q =
          truth S f γ P ks (Function.update Q k 0) + truth S f γ P ks (Function.update Q k 1) := rfl
      have hclaim : claim = a + (a + b + c) := by rw [h, hsplit, h0, h1]
      have h2 : (2 : E) = 0 := by
        have := CharP.cast_eq_zero E 2
        exact_mod_cast this
      refine ⟨(a, c), ?_⟩
      intro r
      apply rounds_wins f S γ P ks
      rw [hq r]
      simp only [nextClaim]
      linear_combination r * hclaim + (a + c) * r * h2

theorem many_complete_of (hC : CubeStmt) : CompleteStmt := by
  intro E _ _ _ ι _ J f S fix ord P v hS hH htrue γ
  apply rounds_wins f S γ P ord
  rw [← hC E ι J f S fix ord P γ hS hH]
  unfold batch
  apply Finset.sum_congr rfl
  intro j _
  have hj : extension f (P j) = v j := htrue j
  show γ ^ (j : ℕ) * v j = γ ^ (j : ℕ) * extension f (P j)
  rw [hj]

end Complete

end Aggregate.Iop.ClaimFold.Tree

namespace Aggregate.Iop.ClaimFold

theorem many_fold : FoldStmt := Tree.many_fold_of many_gamma many_cube many_round many_last

theorem many_complete : CompleteStmt := Tree.many_complete_of many_cube

end Aggregate.Iop.ClaimFold
