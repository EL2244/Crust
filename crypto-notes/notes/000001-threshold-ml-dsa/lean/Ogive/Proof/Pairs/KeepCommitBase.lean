import Ogive.Proof.Pairs.GoodFrameLists
import Ogive.Proof.Pairs.BaseVals
/-! # A move of one keeper -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Common Common.Hop Keeper
open Ogive.Front (Shadow)
variable {slots : Bool} {Γ : Setting} {a : Rho × Mat} {s : Pair} {g : Table slots Γ} {v : Vals slots Γ} {ℓ ℓ' : Trace slots Γ}
  {σ₀ : Pairs.State slots Γ} {σ : State slots Γ} {t t' : Shadow (.pairs slots) Γ} {i : Γ.Party} {α : Type}
/-- The state with a new keeper for the party i. -/
abbrev State.put (σ : State slots Γ) (i : Γ.Party) (k : Keeper slots Γ) : State slots Γ := { σ with keepers := update σ.keepers i k }
theorem read_put (k : Keeper slots Γ) :
    (σ.put i k).read s v = { σ.read s v with keepers := update (σ.read s v).keepers i (k.map (After.read v)) } := by
  simp only [State.read]
  congr 1; funext j; by_cases e : j = i
  · subst e; simp only [update_self]
  · simp only [update_of_ne e]
theorem put_self : σ.put i (σ.keepers i) = σ := by simp only [State.put, update_eq_self]
theorem eval_at (σ₀ : Pairs.State slots Γ) (step : Pairs.Keeper slots Γ → Pairs.Code slots Γ (α × Pairs.Keeper slots Γ)) :
    eval g (σ₀.at i step) = ((eval g (step (σ₀.keepers i))).1, { σ₀ with keepers := update σ₀.keepers i (eval g (step (σ₀.keepers i))).2 }) := eval_map ..
theorem tabled_run (h : Tabled g ℓ t) (l : List (Ora slots Γ)) : Tabled g (l.map .pub ++ ℓ) (grown g t l) :=
  h.grow (l := l) (fun _ => rfl) fun z => by simp
/-- With no key, public calls keep Good. -/
theorem Good.idle_run (h : Good a s g v σ₀ (σ, t) ℓ) (k : σ.key = none) (l : List (Ora slots Γ)) : Good a s g v σ₀ (σ, grown g t l) (l.map .pub ++ ℓ) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h.idle k
  refine ⟨h.read, tabled_run h.table l, fun _ => ⟨h₁, h₂, h₃, h₄, h₅, fun x m => ?_, h₇⟩, h.dealt, fun r e => by rw [k] at e; cases e⟩
  rcases List.mem_append.1 m with m | m
  · obtain ⟨z, -, rfl⟩ := List.mem_map.1 m; exact ⟨z, rfl⟩
  · exact h₆ x m
/-- A move in which one keeper runs real code. -/
theorem keeps_run {p : Pairs.Code slots Γ (α × Keeper slots Γ)} {step₀ : Pairs.Keeper slots Γ → Pairs.Code slots Γ (α × Pairs.Keeper slots Γ)}
    (h : Good a s g v σ₀ (σ, t) ℓ) (c : Clean ℓ g v) (e : step₀ ((σ.keepers i).map (After.read v)) = onKeeper (After.read v) <$> p)
    (n : NoDraw p) (o : ∀ z ∈ asked g p, Askable z) (idle : σ.key = none → (eval g p).2 = σ.keepers i)
    (acts : ∀ rest, σ.key = some rest → Clean ((asked g p).map .pub ++ ℓ) g v →
      Acts (Deed a s rest g v ((asked g p).map .pub ++ ℓ) (σ.put i (eval g p).2) (grown g t (asked g p)) i) (σ.keepers i) (eval g p).2) :
    Tri (answers a.2 s g v) (Lawful · g) (Clean · g v) (run p t) ℓ fun r ℓ' =>
      r.1.1 = (eval g (σ₀.at i step₀)).1 ∧ Good a s g v (eval g (σ₀.at i step₀)).2 (σ.put i r.1.2, r.2) ℓ' := by
  have e₀ : eval g (σ₀.at i step₀) = ((eval g p).1, (σ.put i (eval g p).2).read s v) := by
    have e' : step₀ ((σ.read s v).keepers i) = onKeeper (After.read v) <$> p := e
    rw [eval_at, read_put, h.read]; dsimp only; rw [e', eval_map]
  rw [e₀]
  refine safe_run n c o fun c' => ⟨rfl, ?_⟩
  rcases k : σ.key with _ | rest
  · have := h.idle_run k (asked g p)
    rw [h.read] at this
    simpa only [idle k, put_self] using this
  · exact h.frame k c.sound c' (Frame.keeper (List.subset_append_right _ _) (acts rest k c') new_pub rfl rfl rfl rfl) rfl (tabled_run h.table _) rfl rfl
/-- A move on one keeper, as a reply. -/
theorem safe_at {step : Keeper slots Γ → Code slots Γ (α × Keeper slots Γ)} {P : α × All slots Γ → Trace slots Γ → Prop}
    (h : Tri (answers a.2 s g v) (Lawful · g) (Clean · g v) (step (σ.keepers i) t) ℓ fun r ℓ' => P (r.1.1, σ.put i r.1.2, r.2) ℓ') :
    Safe a.2 s g v ((fun y => (y.1.1, y.1.2, y.2)) <$> σ.at i step t) ℓ P := safe_iff.2 (tri_map.2 (tri_codeMap.2 h))
end Ogive.Pairs.Sym
