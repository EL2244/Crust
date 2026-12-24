import Ml87.Glaze.Moulin.Proof.Engine.FormLawSecrets
-- A copy of `Moulin.Proof.Engine.FormLawMore`, cut to what is used here, with no constant changed.
open Common Common.Coin
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset Function
open scoped ENNReal
variable {Q' ι κ β γ : Type} {R : Q' → Type} (a : (x : Q') → PMF (R x))
attribute [local irreducible] family elt

theorem family_grid {m n N : ℕ} (hN : N = m * n) (p : Coin.Prog Q' R β) [Zero β] :
    (lawOf a (family fun _ : Fin N => p)).map (fun g (i : Fin m) (r : Fin n) => nth g (n * i + r)) =
      lawOf a (family fun _ : Fin m => family fun _ : Fin n => p) := by
  subst hN
  rw [lawOf_family_family, lawOf_family_equiv a (finProdFinEquiv : Fin m × Fin n ≃ Fin (m * n)), PMF.map_comp]
  congr 1; funext v; funext i r
  have h : n * i.val + r.val < m * n := by
    have := i.isLt; have := r.isLt; nlinarith
  simp only [Function.comp_apply, Function.curry_apply]
  rw [nth_at _ h]
  have he : (⟨n * i.val + r.val, h⟩ : Fin (m * n)) = finProdFinEquiv (i, r) := by
    ext; simp [finProdFinEquiv]; ring
  rw [he, Equiv.symm_apply_apply]
theorem family_three (p : Fin 3 → Coin.Prog Q' R β) :
    lawOf a (family p) = lawOf a (do let x ← p 0; let y ← p 1; let z ← p 2; pure ![x, y, z]) := by
  refine PMF.ext fun v => ?_
  rw [lawOf_family, Fin.prod_univ_three]
  simp only [lawOf_bind, lawOf_pure, PMF.bind_apply, PMF.pure_apply]
  rw [tsum_eq_single (v 0) fun x hx => ?_]
  · rw [tsum_eq_single (v 1) fun y hy => ?_]
    · rw [tsum_eq_single (v 2) fun z hz => ?_]
      · rw [if_pos (by ext i; fin_cases i <;> rfl), mul_one, mul_assoc]
      · rw [if_neg (fun h => hz (by rw [h]; rfl)), mul_zero]
    · refine mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun z => ?_)
      rw [if_neg (fun h => hy (by rw [h]; rfl)), mul_zero]
  · refine mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun y => mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun z => ?_))
    rw [if_neg (fun h => hx (by rw [h]; rfl)), mul_zero]

theorem family_pure [Fintype ι] (c : ι → β) : lawOf a (family fun i => (pure (c i) : Coin.Prog Q' R β)) = PMF.pure c := by
  refine PMF.ext fun v => ?_
  rw [lawOf_family]
  simp only [lawOf_pure, PMF.pure_apply]
  by_cases h : v = c
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ c i := by by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (mem_univ i) (if_neg hi)
theorem family_mix [Fintype ι] (p : ι → Coin.Prog Q' R β) (S : ι → Prop) : lawOf a (family p) =
    lawOf a (do let u ← family p; let u' ← family p; pure fun i => if S i then u i else u' i) := by
  have h1 : ∀ u : ι → β, lawOf a (do let u' ← family p; pure fun i => if S i then u i else u' i) =
      lawOf a (family fun i => p i >>= fun b => pure (if S i then u i else b)) := fun u => by
    rw [lawOf_family_bind, lawOf_bind, lawOf_bind]
    simp only [family_pure, lawOf_pure]
  rw [lawOf_bind, funext fun u => h1 u, ← lawOf_bind,
    ← lawOf_family_bind a p (fun i x => p i >>= fun b => pure (if S i then x else b))]
  refine lawOf_family_congr a a fun i => ?_
  by_cases hS : S i
  · simp only [hS, if_true]
    rw [lawOf_bind, funext fun x => lawOf_drop a (p i) (pure x), ← lawOf_bind, bind_pure]
  · simp only [hS, if_false, bind_pure]
    exact (lawOf_drop a (p i) (p i)).symm

theorem family_restrict [Fintype ι] [Fintype κ] {e : κ → ι} (he : Injective e) (p : ι → Coin.Prog Q' R β) :
    (lawOf a (family p)).map (fun v k => v (e k)) = lawOf a (family fun k => p (e k)) := by
  let E : κ ⊕ {i // i ∉ Set.range e} ≃ ι :=
    (Equiv.sumCongr (Equiv.ofInjective e he) (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range e))
  have hE : ∀ k, E (.inl k) = e k := fun k => rfl
  rw [lawOf_family_equiv a E, PMF.map_comp, lawOf_family_sum, ← lawOf_map]
  simp only [map_bind, map_pure, Function.comp_apply]
  have : ∀ (u : κ → β) (w : {i // i ∉ Set.range e} → β),
      (fun k => Sum.elim u w (E.symm (e k))) = u := fun u w => funext fun k => by rw [← hE, Equiv.symm_apply_apply]; rfl
  simp only [this]
  rw [lawOf_bind, funext fun u => lawOf_drop a _ (pure u), ← lawOf_bind, bind_pure]
  rfl

def Yields (P : β → Prop) : Coin.Prog Q' R β → Prop
  | .ret b => P b
  | .coin _ k => ∀ i, Yields P (k i)
  | .ask _ k => ∀ r, Yields P (k r)
theorem yields_pure {P : β → Prop} {b : β} (h : P b) : Yields P (pure b : Coin.Prog Q' R β) := h
theorem yields_bind {P : γ → Prop} {q : Coin.Prog Q' R β} {f : β → Coin.Prog Q' R γ} (h : ∀ b, Yields P (f b)) : Yields P (q >>= f) := by
  induction q with
  | ret b => exact h b
  | coin n k ih => exact fun i => ih i
  | ask x k ih => exact fun r => ih r
theorem yields_map_of {P : β → Prop} {Q : γ → Prop} {q : Coin.Prog Q' R β} (hq : Yields P q) {f : β → γ} (hf : ∀ b, P b → Q (f b)) :
    Yields Q (f <$> q) := by
  induction q with
  | ret b => exact hf b hq
  | coin n k ih => exact fun i => ih i (hq i)
  | ask x k ih => exact fun r => ih r (hq r)
theorem yields_true (q : Coin.Prog Q' R β) : Yields (fun _ => True) q := by
  induction q with
  | ret b => trivial
  | coin n k ih => exact fun i => ih i
  | ask x k ih => exact fun r => ih r
theorem yields_bind_of {P : β → Prop} {P' : γ → Prop} {q : Coin.Prog Q' R β} (hq : Yields P q) {f : β → Coin.Prog Q' R γ}
    (h : ∀ b, P b → Yields P' (f b)) : Yields P' (q >>= f) := by
  induction q with
  | ret b => exact h b hq
  | coin n k ih => exact fun i => ih i (hq i)
  | ask x k ih => exact fun r => ih r (hq r)
theorem yields_each {n : ℕ} {P : Fin n → β → Prop} {f : Fin n → Coin.Prog Q' R β} (h : ∀ i, Yields (P i) (f i)) :
    Yields (fun v => ∀ i, P i (v i)) (each n f) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    show Yields _ (f 0 >>= fun b => each n (fun i => f i.succ) >>= fun w => pure (Fin.cons b w : Fin (n + 1) → β))
    exact yields_bind_of (h 0) fun b hb => yields_bind_of (ih fun i => h i.succ) fun w hw =>
      Fin.cases hb fun i => hw i
theorem yields_family [Fintype ι] {P : ι → β → Prop} {p : ι → Coin.Prog Q' R β} (h : ∀ i, Yields (P i) (p i)) :
    Yields (fun v => ∀ i, P i (v i)) (family p) := by
  unfold family
  exact yields_map_of (yields_each fun k => h _) fun v hv i => by simpa using hv (Fintype.equivFin ι i)
theorem yields_elt {d : ℕ} (hd : d ∣ 16384) (p : Coin.Prog Q' R ℤ) : Yields (In d) (elt d p) := by
  unfold elt
  exact yields_map_of (yields_true _) fun v _ => In_poly hd _
end Moulin.Engine.Hiding
