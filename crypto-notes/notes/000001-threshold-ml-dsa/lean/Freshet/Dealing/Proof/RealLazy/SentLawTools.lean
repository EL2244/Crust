import Common.Tools.Mean
import Common.Tools.Prog
import Common.Hops.Proof.LawVia
/-! # Uniform draws: bijections, masks, and loops over a set of parties

Means under uniform laws pass along bijections; a family in which some places are fixed is a masked uniform family; and a
loop that draws one value for each member of a set gives a uniform function on the set. Programs with a state that they
leave alone are read at a fixed oracle as distributions. -/
noncomputable section
namespace Freshet.Dealing.RealLazy
open Common Classical Function
open scoped ENNReal

section Means
variable {α β γ δ ε : Type}
theorem mean_bij [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {f : α → β} (hf : Bijective f) (φ : β → ℝ≥0∞) :
    mean (unif α) (fun a => φ (f a)) = mean (unif β) φ := mean_unif_congr (Equiv.ofBijective f hf) φ
theorem mean_comm3 (p : PMF α) (q₁ : PMF β) (q₂ : PMF γ) (q₃ : PMF δ) (g : α → β → γ → δ → ℝ≥0∞) :
    mean p (fun a => mean q₁ fun b => mean q₂ fun c => mean q₃ fun d => g a b c d) =
      mean q₁ fun b => mean q₂ fun c => mean q₃ fun d => mean p fun a => g a b c d := by
  rw [mean_comm]; congr 1; funext b; rw [mean_comm]; congr 1; funext c; rw [mean_comm]
/-- A place of a uniform function may be drawn afresh. -/
theorem mean_update_unif {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [Nonempty β] (j : ι) (Φ : (ι → β) → ℝ≥0∞) :
    mean (unif β) (fun x => mean (unif (ι → β)) fun v => Φ (update v j x)) = mean (unif (ι → β)) Φ := by
  have inv : Involutive fun p : β × (ι → β) => (p.2 j, update p.2 j p.1) := fun p => by simp
  have h := mean_bij inv.bijective (fun p : β × (ι → β) => Φ p.2)
  rw [mean_unif_prod, mean_unif_prod] at h
  simpa using h
/-- A family in which the places of `p` are fixed is a masked uniform family. -/
theorem each_ite {n : ℕ} [Fintype β] [Nonempty β] (p : Fin n → Prop) [DecidablePred p] (z : β) (Φ : (Fin n → β) → ℝ≥0∞) :
    mean (each n fun b => if p b then PMF.pure z else unif β) Φ =
      mean (unif (Fin n → β)) fun v => Φ fun b => if p b then z else v b := by
  rw [unif_pi]
  induction n with
  | zero =>
    simp only [each_zero, mean_pure']
    congr 1; funext b; exact b.elim0
  | succ n ih =>
    simp only [each_succ, mean_bind', mean_pure', ih]
    by_cases h : p 0
    · rw [if_pos h, mean_pure, ← mean_const (unif β) (mean _ _)]
      congr 1; funext a; congr 1; funext v; congr 1; funext b
      refine Fin.cases ?_ (fun b => ?_) b <;> simp [h]
    · rw [if_neg h]
      congr 1; funext a; congr 1; funext v; congr 1; funext b
      refine Fin.cases ?_ (fun b => ?_) b <;> simp [h]
/-- A loop that draws one value for each member of `C` gives a uniform function on `C`. -/
theorem mean_fold_draw {N : ℕ} (C : Finset (Fin N)) [Fintype β] [Nonempty β] (f : β → γ) (L : List (Fin N))
    (acc : C → γ) (Φ : (C → γ) → ℝ≥0∞) :
    mean (L.foldlM (fun (acc : C → γ) j =>
      if h : j ∈ C then (unif β).map fun x => update acc ⟨j, h⟩ (f x) else PMF.pure acc) acc) Φ =
      mean (unif (C → β)) fun v => Φ fun c => if c.1 ∈ L then f (v c) else acc c := by
  induction L generalizing acc with
  | nil => simp
  | cons j L ih =>
    rw [List.foldlM_cons, mean_bind']
    simp only [ih]
    by_cases h : j ∈ C
    · rw [dif_pos h, mean_map]
      by_cases hL : j ∈ L
      · rw [← mean_const (unif β) (mean (unif (C → β)) _)]
        congr 1; funext x; congr 1; funext v; congr 1; funext c
        by_cases hc : c.1 ∈ L
        · simp [hc]
        · have : c ≠ ⟨j, h⟩ := by rintro rfl; exact hc hL
          have h2 : c.1 ≠ j := fun e => this (Subtype.ext e)
          simp [hc, h2, update_of_ne this]
      · rw [← mean_update_unif ⟨j, h⟩ fun v : C → β => Φ fun c => if c.1 ∈ j :: L then f (v c) else acc c]
        congr 1; funext x; congr 1; funext v; congr 1; funext c
        by_cases e : c = ⟨j, h⟩
        · subst e; simp [hL]
        · have h2 : c.1 ≠ j := fun e' => e (Subtype.ext e')
          simp [h2, update_of_ne e]
    · rw [dif_neg h, mean_pure]
      congr 1; funext v; congr 1; funext c
      have h2 : c.1 ≠ j := fun e => h (e ▸ c.2)
      simp [h2]
/-- A loop that sets each place to a given value. -/
theorem fold_set {N : ℕ} (R : Fin N → β) (L : List (Fin N)) (acc : Fin N → β) :
    L.foldlM (m := PMF) (fun acc j => PMF.pure (update acc j (R j))) acc =
      PMF.pure fun j => if j ∈ L then R j else acc j := by
  induction L generalizing acc with
  | nil => simp; rfl
  | cons i L ih =>
    rw [List.foldlM_cons]
    show (PMF.pure _).bind _ = _
    rw [PMF.pure_bind, ih]
    congr 1; funext j
    by_cases hj : j ∈ L
    · simp [hj]
    · by_cases e : j = i
      · subst e; simp [hj]
      · simp [hj, e]
end Means

section Still
variable {Z σ α β : Type} {V : Z → Type} (g : (z : Z) → V z)
/-- At the fixed oracle `g` the program leaves its state alone, and its result has the law `μ`. -/
def Still (m : StateT σ (Prog Z V) α) (μ : PMF α) : Prop := ∀ st, fixed g (m.run st) = μ.map (·, st)
variable {g}
theorem Still.pure (a : α) : Still g (pure a : StateT σ (Prog Z V) α) (PMF.pure a) :=
  fun st => (PMF.pure_map (·, st) a).symm
theorem Still.bind {m : StateT σ (Prog Z V) α} {μ : PMF α} {f : α → StateT σ (Prog Z V) β} {ν : α → PMF β}
    (h : Still g m μ) (h' : ∀ a, Still g (f a) (ν a)) : Still g (m >>= f) (μ.bind ν) := fun st => by
  rw [st_bind, Hop.fixed_bind, h st, PMF.bind_map, PMF.map_bind]
  congr 1; funext a; exact h' a st
theorem Still.congr {m : StateT σ (Prog Z V) α} {μ μ' : PMF α} (h : Still g m μ) (e : μ = μ') : Still g m μ' := e ▸ h
theorem Still.sample (p : PMF α) : Still g (StateT.lift (sample p) : StateT σ (Prog Z V) α) p := fun _ => rfl
theorem Still.foldlM {ι : Type} {f : α → ι → StateT σ (Prog Z V) α} {φ : α → ι → PMF α}
    (h : ∀ a i, Still g (f a i) (φ a i)) (L : List ι) (a : α) : Still g (L.foldlM f a) (L.foldlM φ a) := by
  induction L generalizing a with
  | nil => exact Still.pure a
  | cons i L ih => rw [List.foldlM_cons, List.foldlM_cons]; exact (h a i).bind fun b => ih b
end Still
end Freshet.Dealing.RealLazy
