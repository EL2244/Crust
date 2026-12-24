import Common.Threshold.Proof.Fixed
import Common.Tools.Law

/-! # The possible results beside a random oracle are those beside some fixed function -/
noncomputable section
namespace MoulinCores.Witness
open Common Function Classical
variable {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))

/-- The function `g` agrees with the table. -/
def Extends (g : (z : Z) → V z) (T : Tab V) : Prop := ∀ z v, T z = some v → g z = v

theorem Extends.update {g : (z : Z) → V z} {T : Tab V} {z : Z} (h : Extends g T) : Extends g (update T z (some (g z))) := fun y v e => by
  by_cases hy : y = z
  · subst hy; rw [update_self] at e; exact Option.some.inj e
  · rw [update_of_ne hy] at e; exact h y v e

theorem fixed_of_lazy {p : Prog Z V α} {T : Tab V} {a : α} (h : a ∈ (lazy ν p T).support) :
    ∃ g, Extends g T ∧ a ∈ (fixed g p).support := by
  induction p generalizing T with
  | ret b => exact ⟨fun z => (T z).getD (ν z).support_nonempty.some, fun z v e => by simp [e], h⟩
  | draw l k ih =>
    obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    obtain ⟨g, e, h⟩ := ih b h
    exact ⟨g, e, (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, h⟩⟩
  | ask z k ih =>
    rw [lazy] at h
    split at h
    · next v hv =>
      obtain ⟨g, e, h⟩ := ih v h
      exact ⟨g, e, by rw [fixed, e z v hv]; exact h⟩
    · next hv =>
      obtain ⟨v, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
      obtain ⟨g, e, h⟩ := ih v h
      refine ⟨g, fun y w hy => e y w ?_, by rw [fixed, e z v (update_self ..)]; exact h⟩
      rwa [update_of_ne (by rintro rfl; simp [hv] at hy)]

theorem lazy_of_fixed {g : (z : Z) → V z} (hg : ∀ z, g z ∈ (ν z).support) {p : Prog Z V α} {T : Tab V} (e : Extends g T) {a : α}
    (h : a ∈ (fixed g p).support) : a ∈ (lazy ν p T).support := by
  induction p generalizing T with
  | ret b => exact h
  | draw l k ih =>
    obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, ih b e h⟩
  | ask z k ih =>
    rw [lazy]
    split
    · next v hv => rw [← e z v hv]; exact ih _ e h
    · exact (PMF.mem_support_bind_iff _ _ _).2 ⟨g z, hg z, ih _ e.update h⟩

/-- A result is possible beside the random oracle `H` exactly if it is possible beside some function in its place. -/
theorem mem_law {p : P α} {a : α} : a ∈ (law p fun _ => none).support ↔ ∃ H : Bytes → Out, a ∈ (fixed H p).support := by
  rw [law_eq_lazy]
  exact ⟨fun h => (fixed_of_lazy _ h).imp fun _ h => h.2, fun ⟨H, h⟩ =>
    lazy_of_fixed _ (fun _ => PMF.mem_support_uniformOfFintype _) (fun _ _ e => by simp at e) h⟩

/-- A win under each function in place of the hash is a sure win beside the random oracle. -/
theorem pr_one {p : P Prop} (h : ∀ H : Bytes → Out, ∀ a ∈ (fixed H p).support, a) : Pr p = 1 := by
  have : law p (fun _ => none) True = 1 := by
    rw [PMF.apply_eq_one_iff]
    refine Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨PMF.support_nonempty _, fun a ha => ?_⟩
    obtain ⟨H, ha⟩ := mem_law.1 ha
    exact eq_true (h H a ha)
  rw [Pr, this]; rfl

end MoulinCores.Witness
