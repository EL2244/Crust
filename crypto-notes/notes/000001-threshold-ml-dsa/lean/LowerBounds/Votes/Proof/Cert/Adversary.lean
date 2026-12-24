import LowerBounds.Votes.Proof.Cert.Count
import LowerBounds.Votes.Proof.Cert.Hops
/-! The greedy process as an adversary. -/

namespace LowerBounds.Votes.Cert
open Finset
open scoped BigOperators Classical

noncomputable section

variable {Ω Party S X Pub O Y : Type} [Fintype Ω] [Fintype X] [Fintype O] [Fintype Y] {m : ℕ}
variable {W : World Ω Party S X Pub m}

namespace World
variable (W : World Ω Party S X Pub m)

omit [Fintype X] in
theorem filter_eq_lt {θ : ℝ} {E : Finset Ω} {q : Fin m × X} (h : W.cand θ E = some q) :
    (E.filter fun u => W.x q.1 u = q.2).card < E.card := by
  obtain ⟨hnd, -, -⟩ := W.cand_some h
  apply card_lt_card; rw [filter_ssubset]
  by_contra hall; push Not at hall
  exact hnd fun u hu u' hu' => by rw [hall u hu, hall u' hu']

omit [Fintype X] in
theorem filter_ne_lt {θ : ℝ} {E : Finset Ω} {q : Fin m × X} (h : W.cand θ E = some q) :
    (E.filter fun u => ¬ W.x q.1 u = q.2).card < E.card := by
  obtain ⟨-, ⟨ω3, h3, hx3⟩, -⟩ := W.cand_some h
  apply card_lt_card; rw [filter_ssubset]
  exact ⟨ω3, h3, by simp [hx3]⟩

omit [Fintype X] in
theorem filter_st_lt {E : Finset Ω} {a : Fin m} (ha : ¬ W.Det E a) (σ : S) :
    (E.filter fun u => W.st (W.own a) u = σ).card < E.card := by
  apply card_lt_card; rw [filter_ssubset]
  by_contra hall; push Not at hall
  exact ha fun u hu u' hu' => W.own_det a u u' ((hall u hu).trans (hall u' hu').symm)

def fp (θ : ℝ) (ω : Ω) (p : Fin m → Y) (F : Pt m X O → Y) (E : Finset Ω) : Prop :=
  match h : W.cand θ E with
  | some q => (W.x q.1 ω ≠ q.2 ∧ F (.inl q) = p q.1) ∨ fp θ ω p F (W.cstep θ E ω)
  | none =>
    match h' : W.firstU E with
    | some a => fp θ ω p F (W.addSt E (W.own a) ω)
    | none => False
termination_by E.card
decreasing_by
  all_goals first
    | exact W.cstep_lt h ω
    | exact W.addSt_lt (W.firstU_some h').1 ω

theorem fp_some {θ : ℝ} {ω : Ω} {p : Fin m → Y} {F : Pt m X O → Y} {E : Finset Ω} {q : Fin m × X}
    (h : W.cand θ E = some q) :
    W.fp θ ω p F E ↔ (W.x q.1 ω ≠ q.2 ∧ F (.inl q) = p q.1) ∨ W.fp θ ω p F (W.cstep θ E ω) := by
  rw [fp]; split <;> simp_all

theorem fp_state {θ : ℝ} {ω : Ω} {p : Fin m → Y} {F : Pt m X O → Y} {E : Finset Ω} {a : Fin m}
    (h : W.cand θ E = none) (h' : W.firstU E = some a) :
    W.fp θ ω p F E ↔ W.fp θ ω p F (W.addSt E (W.own a) ω) := by
  rw [fp]; split <;> simp_all <;> split <;> simp_all

theorem fp_stop {θ : ℝ} {ω : Ω} {p : Fin m → Y} {F : Pt m X O → Y} {E : Finset Ω}
    (h : W.cand θ E = none) (h' : W.firstU E = none) : ¬ W.fp θ ω p F E := by
  rw [fp]; split <;> simp_all <;> split <;> simp_all

end World

def xOf (W : World Ω Party S X Pub m) (ω₀ : Ω) (E : Finset Ω) : Fin m → X :=
  fun a => W.x a (if h : E.Nonempty then h.choose else ω₀)

def advT {s QV QE : ℕ} (Sc : Scheme W O Y s QV QE) (θ : ℝ) (capT g : ℕ) (ω₀ : Ω) (d : Pub) (π : Fin m → Y)
    (E : Finset Ω) (nt ns : ℕ) : Adv Party S (Pt m X O) Y (Cert s) :=
  match h : W.cand θ E with
  | some q =>
    if nt < capT then
      .call (.inl q) fun y =>
        if y = π q.1 then advT Sc θ capT g ω₀ d π (E.filter fun u => W.x q.1 u = q.2) (nt + 1) ns
        else advT Sc θ capT g ω₀ d π (E.filter fun u => ¬ W.x q.1 u = q.2) (nt + 1) ns
    else .out fun _ => false
  | none =>
    match h' : W.firstU E with
    | some a =>
      if ns < g then
        .rd (W.own a) fun σ => advT Sc θ capT g ω₀ d π (E.filter fun u => W.st (W.own a) u = σ) nt (ns + 1)
      else .out fun _ => false
    | none => Adv.ofAlg (Sc.enc d (xOf W ω₀ E))
termination_by E.card
decreasing_by
  all_goals first
    | exact W.filter_eq_lt h
    | exact W.filter_ne_lt h
    | exact W.filter_st_lt (W.firstU_some h').1 _

end
end LowerBounds.Votes.Cert
