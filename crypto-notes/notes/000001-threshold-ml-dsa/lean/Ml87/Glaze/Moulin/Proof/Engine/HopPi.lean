import Ml87.Glaze.Common.Tools.Product
import Ml87.Glaze.Moulin.Proof.Engine.BaseEach
-- A copy of `Moulin.Proof.Engine.HopPi`, cut to what is used here, with no constant changed.
open Common Common.Coin Common.Subgaussian Moulin.Base
noncomputable section
namespace Moulin.Engine.Hop
open Classical Finset Function
open Common.Subgaussian (pi)
open scoped ENNReal
variable {ι κ κ' β γ Q' : Type} [Fintype ι] [Fintype κ] [Fintype κ'] {R : Q' → Type} {m n : ℕ}

theorem mean_ext (p : PMF β) {g g' : β → ℝ≥0∞} (h : ∀ a, g a = g' a) : mean p g = mean p g' := congrArg _ (funext h)
theorem mean_of_map {p : PMF β} {p' : PMF γ} {f : β → γ} (h : p.map f = p') (φ : γ → ℝ≥0∞) :
    mean p (fun x => φ (f x)) = mean p' φ := by rw [← h, Base.mean_map]
theorem law_each (a : (x : Q') → PMF (R x)) (n : ℕ) (f : Fin n → Coin.Prog Q' R β) :
    lawOf a (each n f) = Subgaussian.pi fun i => lawOf a (f i) := by
  ext v; rw [lawOf_each, pi_apply]
theorem law_family (a : (x : Q') → PMF (R x)) (p : ι → Coin.Prog Q' R β) :
    lawOf a (family p) = Subgaussian.pi fun i => lawOf a (p i) := by
  ext v; rw [lawOf_family, pi_apply]
theorem mem_pi {P : ι → PMF β} {x : ι → β} : x ∈ (Subgaussian.pi P).support ↔ ∀ i, x i ∈ (P i).support := by
  simp only [PMF.mem_support_iff, pi_apply, ne_eq, prod_eq_zero_iff, mem_univ, true_and, not_exists]
variable (P : ι → PMF β)
theorem pi_map_equiv {α : Type} [Fintype α] (f : α ≃ ι) : (Subgaussian.pi P).map (fun x a => x (f a)) = Subgaussian.pi fun a => P (f a) := by
  ext z
  have h := map_equiv_apply (Subgaussian.pi P) (Equiv.arrowCongr f.symm (Equiv.refl β)) z
  have e : (⇑(Equiv.arrowCongr f.symm (Equiv.refl β)) : (ι → β) → α → β) = fun x a => x (f a) := by
    funext x a; simp [Equiv.arrowCongr_apply]
  rw [e] at h
  rw [h, pi_apply, pi_apply, ← f.prod_comp]
  simp [Equiv.arrowCongr_symm, Equiv.arrowCongr_apply]
theorem pi_map_comp {e : κ → ι} (he : Injective e) : (Subgaussian.pi P).map (fun x k => x (e k)) = Subgaussian.pi fun k => P (e k) := by
  let f : κ ⊕ {i // i ∉ Set.range e} ≃ ι :=
    (Equiv.sumCongr (Equiv.ofInjective e he) (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range e))
  have hf : ∀ k, f (.inl k) = e k := fun k => by simp [f]
  have h1 : (fun x k => x (e k)) = (fun y k => y (Sum.inl k)) ∘ (fun (x : ι → β) a => x (f a)) := by
    funext x k; simp [hf]
  rw [h1, ← PMF.map_comp, pi_map_equiv, pi_sum, PMF.map_bind]
  simp only [PMF.map_comp]
  have h2 : ∀ y : κ → β, ((fun y k => y (Sum.inl k)) ∘ Sum.elim y : ({i // i ∉ Set.range e} → β) → κ → β) = fun _ => y :=
    fun y => by funext z k; simp
  have h3 : ∀ (q : PMF ({i // i ∉ Set.range e} → β)) (a : κ → β), q.map (fun _ => a) = PMF.pure a :=
    fun q a => PMF.map_const q a
  simp only [h2, h3, PMF.bind_pure]
  congr 1
theorem mean_pi_comp {e : κ → ι} (he : Injective e) (φ : (κ → β) → ℝ≥0∞) :
    mean (Subgaussian.pi P) (fun x => φ fun k => x (e k)) = mean (Subgaussian.pi fun k => P (e k)) φ := by
  rw [← pi_map_comp P he, Base.mean_map]
theorem pi_unique (p : PMF β) : Subgaussian.pi (fun _ : Unit => p) = p.map fun b _ => b := by
  ext z
  have h := map_equiv_apply p (Equiv.funUnique Unit β).symm z
  have e : (⇑(Equiv.funUnique Unit β).symm : β → Unit → β) = fun b _ => b := by funext b u; rfl
  rw [e] at h; rw [h, pi_apply]; simp
theorem mean_pi_eval (i : ι) (φ : β → ℝ≥0∞) : mean (Subgaussian.pi P) (fun x => φ (x i)) = mean (P i) φ := by
  have h := mean_pi_comp P (e := fun _ : Unit => i) (fun _ _ _ => rfl) (fun y => φ (y ()))
  rw [h, pi_unique, Base.mean_map]
theorem mean_pi_split {e : κ → ι} (he : Injective e) (φ : (ι → β) → ℝ≥0∞) :
    mean (Subgaussian.pi P) φ = mean (Subgaussian.pi fun k => P (e k)) fun b => mean (Subgaussian.pi P) fun x => φ (Function.extend e b x) := by
  have key : Subgaussian.pi P = (Subgaussian.pi P).bind fun x => (Subgaussian.pi P).map fun y i => if i ∈ Set.range e then x i else y i := by
    have h := pi_bind P (fun i a => (P i).map fun c => if i ∈ Set.range e then a else c)
    beta_reduce at h
    simp only [pi_map] at h
    rw [← h]
    congr 1; funext i
    by_cases hi : i ∈ Set.range e
    · simp only [hi, if_true]
      exact ((congrArg (PMF.bind (P i)) (funext fun a => PMF.map_const (P i) a)).trans (PMF.bind_pure _)).symm
    · simp only [hi, if_false]
      exact ((congrArg (PMF.bind (P i)) (funext fun _ => PMF.map_id (P i))).trans (PMF.bind_const _ _)).symm
  conv_lhs => rw [key]
  rw [Base.mean_bind]
  have h2 : ∀ x y : ι → β, (fun i => if i ∈ Set.range e then x i else y i) = Function.extend e (fun k => x (e k)) y := by
    intro x y; funext i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hi; simp [he.extend_apply]
    · rw [if_neg hi, Function.extend_apply' _ _ _ (by simpa using hi)]
  simp only [Base.mean_map, h2]
  exact mean_pi_comp P he fun b => mean (Subgaussian.pi P) fun y => φ (Function.extend e b y)
theorem mean_pi_update [DecidableEq ι] (i : ι) (φ : (ι → β) → ℝ≥0∞) :
    mean (Subgaussian.pi P) φ = mean (P i) fun b => mean (Subgaussian.pi P) fun x => φ (update x i b) := by
  rw [mean_pi_split P (e := fun _ : Unit => i) (fun _ _ _ => rfl), pi_unique, Base.mean_map]
  congr 1; funext b; congr 1; funext x; congr 1; funext k
  by_cases hk : k = i
  · subst hk; rw [Function.update_self]
    exact (show Injective (fun _ : Unit => k) from fun _ _ _ => rfl).extend_apply (fun _ => b) x ()
  · rw [Function.update_of_ne hk, Function.extend_apply' _ _ _ (by simpa [eq_comm] using hk)]
theorem mean_pi_two {e : κ → ι} {e' : κ' → ι} (he : Injective e) (he' : Injective e') (h : ∀ k k', e k ≠ e' k')
    (φ : (κ → β) → (κ' → β) → ℝ≥0∞) : mean (Subgaussian.pi P) (fun x => φ (fun k => x (e k)) fun k => x (e' k)) =
      mean (Subgaussian.pi fun k => P (e k)) fun a => mean (Subgaussian.pi fun k => P (e' k)) fun b => φ a b := by
  rw [mean_pi_split P he]
  refine congrArg _ (funext fun a => ?_)
  have h1 : ∀ x : ι → β, (fun k => Function.extend e a x (e k)) = a := fun x => funext fun k => he.extend_apply a x k
  have h2 : ∀ x : ι → β, (fun k => Function.extend e a x (e' k)) = fun k => x (e' k) := fun x => funext fun k =>
    Function.extend_apply' _ _ _ fun ⟨k', hk'⟩ => h k' k hk'
  simp only [h1, h2]
  exact mean_pi_comp P he' (φ a)
theorem mean_pi_append (p : PMF β) (φ : (Fin m → β) → (Fin n → β) → ℝ≥0∞) :
    mean (Subgaussian.pi fun _ : Fin (m + n) => p) (fun x => φ (fun i => x (i.castAdd n)) fun i => x (i.natAdd m)) =
      mean (Subgaussian.pi fun _ => p) fun a => mean (Subgaussian.pi fun _ => p) fun b => φ a b :=
  mean_pi_two _ (Fin.castAdd_injective m n) (Fin.natAdd_injective n m) (fun k k' h => by
    have := congrArg Fin.val h; simp at this; omega) φ
theorem mean_pi_succ (P : Fin (n + 1) → PMF β) (φ : (Fin (n + 1) → β) → ℝ≥0∞) :
    mean (Subgaussian.pi P) φ = mean (P 0) fun a => mean (Subgaussian.pi fun i => P i.succ) fun y => φ (Fin.cons a y) := by
  rw [mean_pi_split P (Fin.succ_injective n), Base.mean_comm]
  have h : ∀ (x : Fin (n + 1) → β) (y : Fin n → β), Function.extend Fin.succ y x = Fin.cons (x 0) y := by
    intro x y; funext i; refine Fin.cases ?_ (fun j => ?_) i
    · rw [Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => Fin.succ_ne_zero k hk)]; rfl
    · rw [(Fin.succ_injective n).extend_apply]; rfl
  simp only [h]
  exact mean_pi_eval P 0 fun a => mean (Subgaussian.pi fun i => P i.succ) fun y => φ (Fin.cons a y)
theorem mean_pi_three (p : PMF β) (φ : β → β → β → ℝ≥0∞) : mean (Subgaussian.pi fun _ : Fin 3 => p) (fun x => φ (x 0) (x 1) (x 2)) =
    mean p fun a => mean p fun b => mean p fun c => φ a b c := by
  rw [mean_pi_succ]; refine congrArg _ (funext fun a => ?_)
  rw [mean_pi_succ]; refine congrArg _ (funext fun b => ?_)
  rw [mean_pi_succ]; refine congrArg _ (funext fun c => ?_)
  show mean _ (fun _ => φ a b c) = _
  exact Base.mean_const _ _
theorem mean_pi_map {P' : ι → PMF γ} (f : ι → β → γ) (h : ∀ i, (P i).map (f i) = P' i) (φ : (ι → γ) → ℝ≥0∞) :
    mean (Subgaussian.pi P) (fun x => φ fun i => f i (x i)) = mean (Subgaussian.pi P') φ := by
  obtain rfl : P' = fun i => (P i).map (f i) := funext fun i => (h i).symm
  rw [pi_map, Base.mean_map]
theorem mean_pi_curry (P : ι → κ → PMF β) (φ : (ι → κ → β) → ℝ≥0∞) :
    mean (Subgaussian.pi fun i => Subgaussian.pi (P i)) φ = mean (Subgaussian.pi fun x : ι × κ => P x.1 x.2) fun y => φ (curry y) := by
  rw [pi_sigma, Base.mean_map]
  exact (mean_pi_comp (fun x : ι × κ => P x.1 x.2) (Equiv.sigmaEquivProd ι κ).injective fun a => φ fun k j => a ⟨k, j⟩).symm
end Moulin.Engine.Hop
