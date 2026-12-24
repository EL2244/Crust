import MoulinUnaided.Proof.Whole.Channels.AfterBase
noncomputable section
namespace MoulinUnaided.Whole.CheckLayer
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.LatticeCommit (ComKeys ComKey Value Bits com sigma fit gap gaps)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (val_pure val_bind val_map val_sample avg_comm avg_add avg_const avg_mono avg_map avg_bind')
open scoped ENNReal
variable {G : Setup} {α γ τ υ Q : Type} {R : Q → Type} {h : Inner G τ R}

abbrev Pay (G : Setup) (τ υ γ : Type) := γ → Notes G × τ → υ → ℝ≥0∞

abbrev Kept (G : Setup) := ℕ → Party G → Moulin.F × Bits
def Kept.set (κ : Kept G) (p : ℕ × Party G) (o : Moulin.F × Bits) : Kept G := update κ p.1 (update (κ p.1) p.2 o)
theorem Kept.set_self (κ : Kept G) (p o) : κ.set p o p.1 p.2 = o := by simp [Kept.set]
theorem Kept.set_comm (κ : Kept G) {p p' : ℕ × Party G} (e : p ≠ p') (o o') : (κ.set p o).set p' o' = (κ.set p' o').set p o := by
  obtain ⟨a, b⟩ := p
  obtain ⟨a', b'⟩ := p'
  by_cases h : a = a'
  · subst h
    simp only [Kept.set, update_self, update_idem, update_comm fun h : b = b' => e (h ▸ rfl)]
  · simp only [Kept.set, update_of_ne h, update_of_ne (Ne.symm h), update_comm h]
variable {d d' : ℕ × Party G → PMF (Moulin.F × Bits)}
variable (d) in
def fill : List (ℕ × Party G) → Kept G → PMF (Kept G) | [], κ => .pure κ | p :: P, κ => (d p).bind fun o => fill P (κ.set p o)
theorem fill_congr {P : List (ℕ × Party G)} (e : ∀ p ∈ P, d p = d' p) (κ : Kept G) : fill d P κ = fill d' P κ := by
  induction P generalizing κ with
  | nil => rfl
  | cons p P ih =>
    rw [fill, fill, e p List.mem_cons_self]
    exact congrArg _ (funext fun o => ih (fun p hp => e p (List.mem_cons_of_mem _ hp)) _)
theorem fill_set {P : List (ℕ × Party G)} {p} (hp : p ∉ P) (κ : Kept G) (o) : fill d P (κ.set p o) = (fill d P κ).map (·.set p o) := by
  induction P generalizing κ with
  | nil => exact (PMF.pure_map (fun x : Kept G => x.set p o) κ).symm
  | cons p' P ih =>
    rw [fill, fill, PMF.map_bind]
    refine congrArg _ (funext fun o' => ?_)
    rw [Kept.set_comm _ (List.ne_of_not_mem_cons hp), ih (List.not_mem_of_not_mem_cons hp)]
theorem fill_erase {P : List (ℕ × Party G)} (hP : P.Nodup) {p} (hp : p ∈ P) (κ : Kept G) :
    fill d P κ = (d p).bind fun o => fill d (P.erase p) (κ.set p o) := by
  induction P generalizing κ with
  | nil => cases hp
  | cons p' P ih =>
    by_cases e : p' = p
    · subst e; rw [List.erase_cons_head, fill]
    · rw [List.erase_cons_tail (by simpa using e), fill]
      simp only [fill, ih hP.of_cons ((List.mem_cons.1 hp).resolve_left (Ne.symm e)), Kept.set_comm _ e]
      exact PMF.bind_comm _ _ _
variable (h) in
def Lists (w : τ) (P : List (ℕ × Party G)) : Prop := P.Nodup ∧ ∀ p, p ∈ P ↔ Pend (h.get w) p.1 p.2
theorem Inner.Still.lists {w w' : τ} (s : h.Still (fun _ => False) w w') {P} (hP : Lists h w P) : Lists h w' P :=
  ⟨hP.1, fun p => (hP.2 p).trans (s.pend _ _ id).symm⟩
end MoulinUnaided.Whole.CheckLayer
