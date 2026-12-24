import RobustTables.Proof.Luck.Flat
import RobustTables.Proof.Sound.Paths

/-! # Each end of a run is the end of a path of the coordinator under fixed functions -/
noncomputable section
namespace RobustTables.Rate
open Common Common.KeyOnly MoulinTables Finset Function Classical Firm

/-- An end under random tables is an end under some fixed functions, which agree with the table and lie in the supports elsewhere. -/
theorem fixed_of_lazy {Z α : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {c : Prog Z V α} {T : Tab V} {r : α} (h : r ∈ (lazy ν c T).support) :
    ∃ g : (z : Z) → V z, (∀ z v, T z = some v → g z = v) ∧ (∀ z, T z = none → g z ∈ (ν z).support) ∧ r ∈ (fixed g c).support := by
  induction c generalizing T with
  | ret a => exact ⟨fun z => (T z).getD (ν z).support_nonempty.some, fun z v e => by simp only [e, Option.getD_some],
      fun z e => by simp only [e, Option.getD_none]; exact (ν z).support_nonempty.some_mem, h⟩
  | draw l k ih =>
    obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨g, a₁, a₂, a₃⟩ := ih b h
    exact ⟨g, a₁, a₂, (PMF.mem_support_bind_iff ..).2 ⟨b, hb, a₃⟩⟩
  | ask x k ih =>
    rw [lazy] at h
    cases e : T x with
    | some v =>
      rw [e] at h
      obtain ⟨g, a₁, a₂, a₃⟩ := ih v h
      exact ⟨g, a₁, a₂, by rw [fixed, a₁ x v e]; exact a₃⟩
    | none =>
      rw [e] at h
      obtain ⟨v, hv, h⟩ := (PMF.mem_support_bind_iff ..).1 h
      obtain ⟨g, a₁, a₂, a₃⟩ := ih v h
      have gx : g x = v := a₁ x v (update_self ..)
      refine ⟨g, fun z u hz => a₁ z u ?_, fun z hz => ?_, by rw [fixed, gx]; exact a₃⟩
      · rwa [update_of_ne fun a => by subst a; rw [e] at hz; cases hz]
      · by_cases a : z = x
        · subst a; rwa [gx]
        · exact a₂ z (by rwa [update_of_ne a])

variable {p : Profile} {X : Firm p} (C C' : Finset p.Party) (Q : ℕ) (key : Key) (g : X.Fixed) (Z : X.Cheats)
/-- A path of code of the coordinator under fixed functions, with no premise on luck. -/
abbrev Carried {α : Type} (A : X.Office α) (u : Both' Z) (a : α) (u' : Both' Z) : Prop := Path (fun z => Carries C C' Q key g Z (.inl z)) A u a u'
variable {C C' Q key Z}
/-- **Each end of a run is the end of a path of the coordinator.** -/
theorem ends_path {H ν next n r} (h : r ∈ (ends C Z C' Q H ν key next n).support) :
    ∃ g : X.Fixed, g.hash = H ∧ Carried C C' Q key g Z (coordinator X Q next n) ({ own := Z.start }, {}, {}, {}) r.1.1 (r.1.2, r.2.1) := by
  rw [ends, Luck.flat] at h
  obtain ⟨g, -, a, h⟩ := fixed_of_lazy h
  obtain ⟨⟨y, s⟩, h, h'⟩ := mem_fixed_bind.1 h
  obtain ⟨m, -, e⟩ := mem_fixed_bind.1 h'
  rw [mem_fixed_pure.1 e]
  refine ⟨g, funext fun x => (PMF.mem_support_pure_iff ..).1 (a (.inl (.inl (.inl x))) rfl), ?_⟩
  have e : played C C' Q key (together C Z Q next n) = (together C Z Q next n).serve (host C C' Q key) ({}, {}, {}) :=
    congrArg (Prog.serve · _ _) (funext fun x => funext fun s => by cases x <;> rfl)
  rw [e, mem_fixed_serve] at h
  exact path_serve.1 h

end RobustTables.Rate
