import Nunatak.Engine.Proof.Bound.Budget
import Common.Tools.Given
import Common.Tools.Prog
/-! # General facts for the chance that a false proof of a signer passes

A bound on a bad event by a potential, for a host whose hidden values may be drawn afresh before each step; means over uniform
tables; and rules for the results of a program on every path. -/
noncomputable section
namespace Nunatak.Engine.Slips.Signer
open Classical Function Common
open scoped ENNReal

/-! ## Results on every path -/
section Leaves
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
theorem lv_pure {P : α → Prop} {a : α} (h : P a) : Leaves P (pure a : Prog Q R α) := h
theorem lv_bind {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : Leaves P p)
    (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem lv_true (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem lv_seq {P' : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (hf : ∀ a, Leaves P' (f a)) : Leaves P' (p >>= f) :=
  lv_bind (lv_true p) fun a _ => hf a
theorem lv_mono {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (i : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact i a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem lv_all {P : α → Prop} (p : Prog Q R α) (h : ∀ a, P a) : Leaves P p := lv_mono (lv_true p) fun a _ => h a
theorem lv_and {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (h' : Leaves P' p) : Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun b => ih b (h b) (h' b)
theorem lv_map {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → β} (h : Leaves P p) (hf : ∀ a, P a → P' (f a)) :
    Leaves P' (f <$> p) := lv_bind h hf
theorem lv_ite {P : α → Prop} {c : Prop} {_ : Decidable c} {a b : Prog Q R α} (ha : c → Leaves P a) (hb : ¬ c → Leaves P b) :
    Leaves P (if c then a else b) := by split; exacts [ha ‹_›, hb ‹_›]
theorem lv_via {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) (g : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via g) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact lv_seq (g x) fun b => ih b (h b)
theorem seq_congr {p p' : Prog Q R α} {f f' : α → Prog Q R β} (h : p = p') (hf : ∀ a, f a = f' a) : p >>= f = p' >>= f' := by
  rw [h, funext hf]
theorem ite_pure {c : Prop} {_ : Decidable c} {p q : Prog Q R α} {a b : α} (h₁ : p = pure a) (h₂ : q = pure b) :
    (if c then p else q) = pure (if c then a else b) := by split; exacts [h₁, h₂]
theorem ite_same {γ : Type _} {c c' : Prop} {_ : Decidable c} {_ : Decidable c'} {p q p' q' : γ} (e : c ↔ c') (h₁ : p = p')
    (h₂ : q = q') : (if c then p else q) = if c' then p' else q' := by
  by_cases k : c
  · rw [if_pos k, if_pos (e.1 k), h₁]
  · rw [if_neg k, if_neg fun h => k (e.2 h), h₂]
theorem ite_map {c c' : Prop} {_ : Decidable c} {_ : Decidable c'} {p q : Prog Q R α} {p' q' : Prog Q R β} {f : α → β}
    (e : c' ↔ c) (h₁ : c → p' = f <$> p) (h₂ : ¬ c → q' = f <$> q) : (if c' then p' else q') = f <$> (if c then p else q) := by
  by_cases k : c
  · rw [if_pos k, if_pos (e.2 k), h₁ k]
  · rw [if_neg k, if_neg fun h => k (e.1 h), h₂ k]
theorem seq_map {γ : Type} {p p' : Prog Q R γ} {g : γ → Prog Q R α} {g' : γ → Prog Q R β} {f : α → β} (e : p' = p)
    (h : ∀ a, g' a = f <$> g a) : p' >>= g' = f <$> (p >>= g) := by rw [e, map_bind, funext h]
theorem seq_congr_of {P : α → Prop} {p : Prog Q R α} {f f' : α → Prog Q R β} (h : Leaves P p) (hf : ∀ a, P a → f a = f' a) :
    p >>= f = p >>= f' := by
  induction p with
  | ret a => exact hf a h
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b (h b))
end Leaves

/-! ## A potential for a host whose hidden values are drawn afresh -/
section Redraw
variable {Q σ α ι : Type} {R : Q → Type}
/-- **A potential under redraws.** The kernel `ρ` draws the hidden values of a state afresh. Suppose that, from a live state
of the invariant, a redraw and a step give each test that is zero on dead states at most the mean that a redraw, a step and a
second redraw give it, and that they do not raise the potential, counting a dead result as 1 if it is caught and as 0 if not.
A dead state that is not caught leads only to such states. Then a redraw and a run within the budgets end caught with chance
at most the potential at the start. -/
theorem redraw_bound (h : (x : Q) → σ → PMF (R x × σ)) (ρ : σ → PMF σ) (Live Caught : σ → Prop) [DecidablePred Live]
    (c : ι → Q → Bool)
    (Inv : (ι → ℕ) → σ → Prop) (Ψ : (ι → ℕ) → σ → ℝ≥0∞)
    (quiet : ∀ n s, Inv n s → Live s → ∀ s' ∈ (ρ s).support, ¬ Caught s')
    (dead : ∀ x s, ¬ Live s ∧ ¬ Caught s → ∀ r ∈ (h x s).support, ¬ Live r.2 ∧ ¬ Caught r.2)
    (keep : ∀ x n s, Inv n s → Live s → (∀ i, (c i x).toNat ≤ n i) → ∀ s' ∈ (ρ s).support, ∀ r ∈ (h x s').support,
      Live r.2 → Inv (Bound.spend c n x) r.2)
    (stat : ∀ x n s, Inv n s → Live s → ∀ Φ : R x × σ → ℝ≥0∞, (∀ r, ¬ Live r.2 → Φ r = 0) →
      mean (ρ s) (fun s' => mean (h x s') Φ) ≤
        mean (ρ s) fun s' => mean (h x s') fun r => if Live r.2 then mean (ρ r.2) (fun t => Φ (r.1, t)) else 0)
    (pot : ∀ x n s, Inv n s → Live s → (∀ i, (c i x).toNat ≤ n i) →
      mean (ρ s) (fun s' => mean (h x s') fun r => if Live r.2 then Ψ (Bound.spend c n x) r.2 else ind (Caught r.2)) ≤ Ψ n s)
    (p : Prog Q R α) {n : ι → ℕ} (hp : ∀ i, Law.Calls (c i) p (n i)) {s : σ} (hi : Inv n s) (hl : Live s) :
    mean (ρ s) (fun s' => mean (lawWith h p s') fun r => ind (Caught r.2)) ≤ Ψ n s := by
  induction p generalizing n s with
  | ret a =>
    refine (mean_le _ fun s' hs' => ?_).trans zero_le
    exact (mean_pure _ _).le.trans (ind_neg (quiet n s hi hl s' hs')).le
  | draw l k ih =>
    calc _ = mean l fun b => mean (ρ s) fun s' => mean (lawWith h (k b) s') fun r => ind (Caught r.2) := by
          rw [← mean_comm]; exact congrArg _ (funext fun d => mean_bind _ _ _)
      _ ≤ _ := mean_le _ fun b hb => ih b (fun i => hp i b hb) hi hl
  | ask x k ih =>
    let V : R x × σ → ℝ≥0∞ := fun r => mean (lawWith h (k r.1) r.2) fun r => ind (Caught r.2)
    let Φ : R x × σ → ℝ≥0∞ := fun r => if Live r.2 then V r else 0
    let D : R x × σ → ℝ≥0∞ := fun r => if Live r.2 then 0 else ind (Caught r.2)
    have VΦ : ∀ r, V r ≤ Φ r + D r := fun r => by
      by_cases hr : Live r.2
      · simp only [Φ, D, if_pos hr, add_zero, le_refl]
      · simp only [Φ, D, if_neg hr, zero_add]
        by_cases hc : Caught r.2
        · exact (mean_ind_le_one _ _).trans (ind_pos hc).ge
        · refine le_trans (le_of_eq ?_) zero_le
          exact (mean_ind_eq_zero _ _).2 fun a ha =>
            (lawWith_inv (Inv := fun u => ¬ Live u ∧ ¬ Caught u) dead (k r.1) ⟨hr, hc⟩ a ha).2
    have hb : ∀ i, (c i x).toNat ≤ n i := fun i => (hp i).1
    show mean (ρ s) (fun s' => mean ((h x s').bind fun r => lawWith h (k r.1) r.2) _) ≤ _
    simp only [mean_bind]
    show mean (ρ s) (fun s' => mean (h x s') V) ≤ _
    calc _ ≤ mean (ρ s) (fun s' => mean (h x s') Φ + mean (h x s') D) :=
          mean_mono _ fun s' _ => by rw [← mean_add]; exact mean_mono _ fun r _ => VΦ r
      _ = mean (ρ s) (fun s' => mean (h x s') Φ) + mean (ρ s) fun s' => mean (h x s') D := mean_add _ _ _
      _ ≤ mean (ρ s) (fun s' => mean (h x s') fun r => if Live r.2 then Ψ (Bound.spend c n x) r.2 else 0) +
            mean (ρ s) fun s' => mean (h x s') D := by
          refine add_le_add ((stat x n s hi hl Φ fun r hr => if_neg hr).trans ?_) le_rfl
          refine mean_mono _ fun s' hs' => mean_mono _ fun r hr => ?_
          by_cases hr' : Live r.2
          · simp only [if_pos hr']
            refine le_trans (mean_mono _ fun t _ => ?_)
              (ih r.1 (fun i => (hp i).2 r.1) (keep x n s hi hl hb s' hs' r hr hr') hr')
            show (if Live t then _ else _) ≤ _
            split_ifs
            · exact le_rfl
            · exact zero_le
          · simp only [if_neg hr', le_refl]
      _ = mean (ρ s) (fun s' => mean (h x s') fun r => if Live r.2 then Ψ (Bound.spend c n x) r.2 else ind (Caught r.2)) := by
          rw [← mean_add]
          refine congrArg _ (funext fun s' => ?_)
          rw [← mean_add]
          refine congrArg _ (funext fun r => ?_)
          simp only [D]; split_ifs <;> simp
      _ ≤ _ := pot x n s hi hl hb
end Redraw

/-! ## Means over uniform values -/
section Unif
variable {A B ι : Type}
/-- The first part of a bijection of two uniform values is uniform. -/
theorem mean_fst_equiv [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (e : A × B ≃ A × B) (f : A → ℝ≥0∞) :
    mean (unif A) (fun a => mean (unif B) fun b => f (e (a, b)).1) = mean (unif A) f := by
  rw [← mean_unif_prod (fun x => f (e x).1), mean_unif_equiv e (fun x => f x.1), mean_unif_prod]
  simp only [mean_const]
/-- The same, from an involution. -/
theorem mean_fst_invol [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (e : A × B → A × B) (he : Involutive e)
    (f : A → ℝ≥0∞) : mean (unif A) (fun a => mean (unif B) fun b => f (e (a, b)).1) = mean (unif A) f :=
  mean_fst_equiv he.toPerm f
/-- A table that takes its entries from one uniform table on a set and from another off it is uniform. -/
theorem mean_merge [Fintype (ι → A)] [Nonempty A] (S : ι → Prop) [DecidablePred S] (f : (ι → A) → ℝ≥0∞) :
    mean (unif (ι → A)) (fun g => mean (unif (ι → A)) fun g' => f fun i => if S i then g i else g' i) =
      mean (unif (ι → A)) f :=
  mean_fst_invol (fun x : (ι → A) × (ι → A) => (fun i => if S i then x.1 i else x.2 i, fun i => if S i then x.2 i else x.1 i))
    (fun x => by ext i <;> by_cases h : S i <;> simp [h]) f
/-- One entry of a uniform table may be drawn afresh. -/
theorem mean_update [DecidableEq ι] [Fintype (ι → A)] [Fintype A] [Nonempty A] (i : ι) (f : (ι → A) → ℝ≥0∞) :
    mean (unif (ι → A)) f = mean (unif A) fun a => mean (unif (ι → A)) fun g => f (update g i a) := by
  rw [mean_comm]
  exact (mean_fst_invol (fun x : (ι → A) × A => (update x.1 i x.2, x.1 i)) (fun x => by simp) f).symm
/-- A uniform value plus a fixed one is uniform. -/
theorem mean_add_left [Fintype A] [AddGroup A] (a : A) (f : A → ℝ≥0∞) :
    mean (unif A) (fun b => f (b + a)) = mean (unif A) f := mean_unif_equiv (Equiv.addRight a) f
/-- The first entries of a uniform table are a uniform table. -/
theorem mean_castLE [Fintype A] [Nonempty A] {n m : ℕ} (h : n ≤ m) [Fintype (Fin m → A)] [Fintype (Fin n → A)]
    (f : (Fin n → A) → ℝ≥0∞) : mean (unif (Fin m → A)) (fun g => f fun j => g (Fin.castLE h j)) = mean (unif (Fin n → A)) f := by
  have key := mean_fst_invol (A := Fin n → A) (B := Fin m → A)
    (fun x => (fun j => x.2 (Fin.castLE h j), fun j => if hj : j.val < n then x.1 ⟨j, hj⟩ else x.2 j))
    (fun x => by
      ext j
      · simp
      · by_cases hj : j.val < n <;> simp [hj]) f
  rw [← key, mean_comm]
  simp only [mean_const]
/-- A uniform element of a subtype has the law of a uniform element given the subtype's test. -/
theorem mean_subtype [Fintype A] [Nonempty A] (P : A → Prop) [Fintype {a // P a}] [Nonempty {a // P a}] (f : A → ℝ≥0∞) :
    mean (unif {a // P a}) (fun a => f a.1) = mean (given (unif A) P) f := by
  have key : given (unif A) P = (unif {a // P a}).map Subtype.val := by
    obtain ⟨a0, h0⟩ := ‹Nonempty {a // P a}›
    rw [given, dif_pos ⟨a0, h0, by simp⟩]
    ext a
    have hN : (Fintype.card A : ℝ≥0∞) ≠ 0 := by simp
    have hs : ∑' b, {x | P x}.indicator (unif A) b = Fintype.card {a // P a} * (Fintype.card A : ℝ≥0∞)⁻¹ := by
      rw [tsum_fintype, Fintype.card_subtype]
      simp [Set.indicator, ← Finset.sum_filter]
    rw [PMF.filter_apply, hs, PMF.map_apply, tsum_fintype]
    by_cases h : P a
    · rw [Finset.sum_eq_single ⟨a, h⟩ (fun b _ hb => if_neg fun e => hb (Subtype.ext e.symm)) (by simp)]
      simp only [Set.indicator, Set.mem_ofPred_eq, h, if_true, PMF.uniformOfFintype_apply]
      rw [ENNReal.mul_inv (by simp) (by simp), inv_inv, mul_left_comm, ENNReal.inv_mul_cancel hN (by simp), mul_one]
    · rw [Finset.sum_eq_zero fun b _ => if_neg fun e : a = b.1 => h (e ▸ b.2)]
      simp [Set.indicator, h]
  rw [key, mean_map]
end Unif
end Nunatak.Engine.Slips.Signer
