import Pingo.Game.Inner.Drawn
import Pingo.Game.Inner.Nonces.Spread

/-! # Pingo: the directions that stage 7 has not drawn

`lift` draws the salt and the rounded direction of each attempt from the held distribution, or takes them from a record
once a proof has used it. -/
noncomputable section
namespace Pingo.Game
open Classical Function MeasureTheory
open Common Common.Subgaussian Relation JointTest JointTest.Proof
open scoped ENNReal
variable {Γ : Family}

/-- Two hosts that a family of kernels relates, where each step may choose the next kernel. -/
theorem run_noted {Q α σ τ ρ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    (K : ρ → τ → PMF σ) {Inv : ρ → τ → Prop}
    (step : ∀ x e t, Inv e t → ∀ (F : R x × σ → ℝ≥0∞) (G : R x × τ → ℝ≥0∞),
      (∀ a e' t', Inv e' t' → mean (K e' t') (fun s => F (a, s)) ≤ G (a, t')) →
      mean (K e t) (fun s => mean (h x s) F) ≤ mean (h' x t) G)
    {φ : α × σ → ℝ≥0∞} {φ' : α × τ → ℝ≥0∞} (last : ∀ a e t, Inv e t → mean (K e t) (fun s => φ (a, s)) ≤ φ' (a, t))
    (p : Prog Q R α) {e : ρ} {t : τ} (ht : Inv e t) :
    mean (K e t) (fun s => mean (lawWith h p s) φ) ≤ mean (lawWith h' p t) φ' := by
  induction p generalizing e t with
  | ret a => simp only [lawWith, mean_pure]; exact last a e t ht
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    rw [mean_comm]
    exact mean_mono _ fun b _ => ih b ht
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    exact step x e t ht (fun r => mean (lawWith h (k r.1) r.2) φ) _ fun a _ _ ht' => ih a ht'

theorem mean_pi_update {ι X : Type} [Fintype ι] [DecidableEq ι] (P : ι → PMF X) (i : ι) (q : PMF X) (g : (ι → X) → ℝ≥0∞) :
    mean (pi (update P i q)) g = mean q fun a => mean (pi P) fun v => g (update v i a) := by
  have e : update P i q = fun k => (P k).bind fun c => update (fun _ => PMF.pure c) i q k := funext fun k => by
    by_cases h : k = i
    · subst h; simp only [update_self, PMF.bind_const]
    · simp only [update_of_ne h, PMF.bind_pure]
  have e' (y : ι → X) : (fun k => update (fun _ => PMF.pure (y k)) i q k) = update (fun k => PMF.pure (y k)) i q :=
    funext fun k => by simp only [update_apply]
  rw [e, pi_bind, mean_comm]
  simp only [e', pi_one, mean_bind, mean_map]
theorem mem_pi {ι X : Type} [Fintype ι] {P : ι → PMF X} {v : ι → X} (h : v ∈ (pi P).support) (i : ι) : v i ∈ (P i).support :=
  Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i)

/-- A rounded direction and the hidden state. -/
abbrev Seen (Γ : Family) := (Fin 257 → ℤ) × Γ.draws.Held
abbrev Notes (Γ : Family) := Idx Γ → Option (Seen Γ)
def St.early (s : St Γ) (v : Idx Γ → Option (Secret Γ)) : St Γ :=
  { s with att := fun p b k j => v (p, b, k, j), late := fun _ _ _ _ => none }
def secretOf (a : Late Γ) (salt : Salt) (r : Seen Γ) : Secret Γ := ⟨leafOf r.1 a.u, salt, r.2, a.nonce, a.score⟩
def cellLaw (x : Option (Late Γ)) (ρ : Option (Seen Γ)) : PMF (Option (Secret Γ)) := x.elim (.pure none) fun a =>
  (unif Salt).bind fun salt => (ρ.elim a.held .pure).map fun r => some (secretOf a salt r)
def cellsOf (e : Notes Γ) (s : St Γ) : PMF (Idx Γ → Option (Secret Γ)) := pi fun i => cellLaw (s.cell i) (e i)
/-- The state of stage 6, given the state of stage 7 and the record. -/
def lift (e : Notes Γ) (s : St Γ) : PMF (St Γ) := (cellsOf e s).map s.early
/-- The mean over all cells but one. -/
def apart (e : Notes Γ) (s : St Γ) (i : Idx Γ) (g : (Idx Γ → Option (Secret Γ)) → ℝ≥0∞) (c : Option (Secret Γ)) : ℝ≥0∞ :=
  mean (cellsOf e s) fun v => g (update v i c)
variable {e : Notes Γ} {s : St Γ}
theorem mean_cells (i : Idx Γ) (g) : mean (cellsOf e s) g = mean (cellLaw (s.cell i) (e i)) (apart e s i g) := by
  rw [cellsOf, ← update_eq_self i (fun i => cellLaw (s.cell i) (e i)), mean_pi_update]; rfl
/-- A state and a record that differ in one cell. -/
theorem mean_cells' (i : Idx Γ) {e' : Notes Γ} {s' : St Γ} (h : ∀ k ≠ i, s'.cell k = s.cell k ∧ e' k = e k) (g) :
    mean (cellsOf e' s') g = mean (cellLaw (s'.cell i) (e' i)) (apart e s i g) := by
  have : (fun k => cellLaw (s'.cell k) (e' k)) = update (fun k => cellLaw (s.cell k) (e k)) i (cellLaw (s'.cell i) (e' i)) :=
    funext fun k => by
      by_cases q : k = i
      · subst q; rw [update_self]
      · rw [update_of_ne q, (h k q).1, (h k q).2]
  rw [cellsOf, this, mean_pi_update]; rfl
theorem cells_nonce {v} (h : v ∈ (cellsOf e s).support) (i : Idx Γ) : (v i).elim 0 (·.nonce) = (s.cell i).elim 0 (·.nonce) := by
  have := mem_pi h i
  cases q : s.cell i with
  | none => rw [q, cellLaw, Option.elim_none, PMF.mem_support_pure_iff] at this; rw [this]; rfl
  | some a =>
    simp only [q, cellLaw, Option.elim_some, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at this
    obtain ⟨_, -, _, -, w⟩ := this
    rw [← w]; rfl
theorem cell_keep (s : St Γ) (pid b k j a) (i : Idx Γ) :
    (s.keep pid b k j a).cell i = if i = (pid, b, k, j) then some a else s.cell i := rfl
theorem early_put (s : St Γ) (v) (pid b k j c a) :
    (s.early (update v (pid, b, k, j) c)).toTruth.put pid b k j a = (s.early (update v (pid, b, k, j) (some a))).toTruth := by
  simp only [Truth.put, St.early, update_apply]
  congr 1; funext p b' k' j'; split_ifs <;> rfl
end Pingo.Game
