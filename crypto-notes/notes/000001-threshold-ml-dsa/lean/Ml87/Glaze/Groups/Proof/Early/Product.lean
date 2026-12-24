import Ml87.Glaze.Joined.Proof.Tools
import Ml87.Glaze.Common.Ladder.Proof.Convolve
import Ml87.Glaze.Groups.Proof.Early.Tools
-- A copy of `Ml87.Glaze.Joined.Proof.Early.Product` for keys on small groups.
/-! # Independent pools, and the values of a pool given its links -/
noncomputable section
namespace Glaze.Game.Joined.Delay
open Common hiding Vec
open Function Classical
open Finset hiding image
open scoped ENNReal

section
variable {ι A B α σ : Type} [DecidableEq ι] {κ : ι → PMF A} {μ : PMF (ι → A)}
/-- Each part may be drawn again from its own distribution. -/
def Product (κ : ι → PMF A) (μ : PMF (ι → A)) : Prop := ∀ i φ, mean μ φ = mean μ fun x => mean (κ i) fun a => φ (update x i a)
theorem Product.start (x : ι → A) : Product (fun i => .pure (x i)) (.pure x) := fun i φ => by simp only [mean_pure, update_eq_self]
theorem Product.step (h : Product κ μ) (i : ι) (ν : PMF A) : Product (update κ i ν) (μ.bind fun x => ν.map (update x i)) := fun j φ => by
  simp only [mean_bind, mean_map]
  by_cases e : j = i
  · subst e; simp only [update_self, update_idem, mean_const]
  · rw [update_of_ne e, h j]
    refine congrArg _ (funext fun x => ?_)
    rw [mean_comm]; simp only [update_comm e]
theorem Product.mem (h : Product κ μ) (i : ι) : ∀ x ∈ μ.support, x i ∈ (κ i).support := by
  have := (mean_ind_eq_zero μ fun x => x i ∉ (κ i).support).1 ((h i _).trans (by
    simp only [update_self]; rw [(mean_ind_eq_zero ..).2 fun _ m => not_not.2 m, mean_const]))
  exact fun x hx => not_not.1 (this x hx)
/-- A tie for each part gives a tie for the whole. -/
def Each (k : ι → B → PMF A → Prop) (join : (ι → A) → σ) (y : ι → B) (ν : PMF σ) : Prop := ∃ κ μ, (∀ i, k i (y i) (κ i)) ∧ Product κ μ ∧ ν = μ.map join
theorem Mix.part {k : ι → B → PMF A → Prop} {join : (ι → A) → σ} {y : ι → B} (hk : ∀ i, k i (y i) (κ i)) (h : Product κ μ) {i : ι} {f : A → PMF (α × A)} {g : PMF (α × B)}
    (m : Mix (k i) ((κ i).bind f) g) : Mix (Each k join) (μ.bind fun x => (f (x i)).map fun r => (r.1, join (update x i r.2))) (g.map fun r => (r.1, update y i r.2)) := fun F F' e => by
  rw [mean_bind, h i, mean_comm, mean_map]
  refine Eq.trans ?_ (m (fun r => mean μ fun x => F (r.1, join (update x i r.2))) _ fun a b ν s q => ?_)
  · simp only [mean_bind, mean_map, update_self, update_idem]
    exact congrArg _ (funext fun a => mean_comm ..)
  · refine Eq.trans ?_ (e a _ _ ((PMF.mem_support_map_iff ..).2 ⟨_, s, rfl⟩) ⟨update κ i ν, _, fun j => ?_, h.step i ν, rfl⟩)
    · simp only [mean_bind, mean_map]; exact mean_comm ..
    · by_cases c : j = i
      · subst c; simpa only [update_self]
      · simpa only [update_of_ne c] using hk j
end

variable {Γ : Setting}
/-- The link of a quartet, as an additive map. -/
def linking (lam : Columns) : Quartet →+ Four where
  toFun q := linkOf lam q.1 q.2
  map_zero' := by simp [linkOf]
  map_add' a b := by simp only [linkOf, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, sum_add_distrib]; abel
theorem linking_apply (lam : Columns) (q : Quartet) : linking lam q = linkOf lam q.1 q.2 := rfl
/-- The values of a pool whose links are `t`. -/
def givenLinks (B : Order Γ) (lam : Columns) (t : ℕ → Four) : PMF (ℕ → Quartet) :=
  padWith 0 <$> each B.quartets fun g => B.line.quartet.map fun x => (x.1, t g - linkOf lam x.1 0)
def Fits (B : Order Γ) (lam : Columns) (t : ℕ → Four) (x : ℕ → Quartet) : Prop := ∀ g < B.quartets, linking lam (x g) = t g
theorem fits_given {B : Order Γ} {lam t x} (h : x ∈ (givenLinks B lam t).support) : Fits B lam t x := fun g hg => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  rw [PMF.mem_support_iff, each_apply, prod_ne_zero_iff] at hy
  obtain ⟨q, -, e⟩ := (PMF.mem_support_map_iff ..).1 ((PMF.mem_support_iff ..).2 (hy ⟨g, hg⟩ (mem_univ _)))
  rw [padWith, dif_pos hg, ← e]
  simp [linking_apply, linkOf]
theorem quartet_split (L : Line) (lam : Columns) (c : Four) : L.quartet = (Common.unif Four).bind fun u => L.quartet.map fun x => (x.1, u + c - linkOf lam x.1 0) :=
  ext_mean fun φ => by
    simp only [Line.quartet, mean_bind, mean_map, mean_bind', mean_pure', mean_const]
    rw [mean_comm (Common.unif Four)]
    refine congrArg _ (funext fun E => ?_)
    simpa only [Equiv.coe_addRight, add_sub_assoc] using (mean_unif_equiv (Equiv.addRight (c - linkOf lam E 0)) fun μ => φ (E, μ)).symm
theorem deal_split (p : Coins Γ) (lam : Columns) (c : ℕ → Four) :
    p.deal = (Common.unif (Fin p.order.quartets → Four)).bind fun u => givenLinks p.order lam (padWith 0 u + c) := by
  rw [Coins.deal, unif_pi, show (fun _ : Fin p.order.quartets => p.order.line.quartet) = fun g : Fin p.order.quartets => (Common.unif Four).bind fun u =>
    p.order.line.quartet.map fun x => (x.1, u + c g - linkOf lam x.1 0) from funext fun g => quartet_split .., Ladder.each_bind]
  refine (PMF.map_bind ..).trans (congrArg _ (funext fun u => congrArg _ (congrArg _ (funext fun g => ?_))))
  simp only [Pi.add_apply, padWith, g.2, dif_pos]

end Glaze.Game.Joined.Delay
