import Freshet.Proof.Views.Agree
import Freshet.Proof.Views.Moves
/-! # Two locks: notes that a growing table does not change

Once the points that the binding of each full digest of the target and the pad of each honest finalize vote read are in
the table, more values in the table change none of them (`Settled`), and the reduction's notes stay as they are
(`absParts_stable`). -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}

/-- The bindings and pads of the target's views do not change as the table grows. -/
def Settled (a : Rho × Mat) (κ : ℕ) (s : State St) (T : PTab St) : Prop :=
  ∀ T', Extends T T' → (∀ v, v / St.L = κ → bindingOf a s T' v = bindingOf a s T v) ∧
    (∀ i v, v / St.L = κ → padOf s T' i v = padOf s T i v ∧ padPoint s T' i v = padPoint s T i v)

theorem Extends.trans {Z : Type} {V : Z → Type} {T T' T'' : Tab V} (h : Extends T T') (h' : Extends T' T'') :
    Extends T T'' := fun z v e => h' z v (h z v e)

theorem Settled.mono {a : Rho × Mat} {κ : ℕ} {s : State St} {T T' : PTab St} (h : Settled a κ s T) (e : Extends T T') :
    Settled a κ s T' := fun T'' e' => by
  obtain ⟨hb, hp⟩ := h T'' (e.trans e')
  obtain ⟨hb', hp'⟩ := h T' e
  exact ⟨fun v hv => (hb v hv).trans (hb' v hv).symm,
    fun i v hv => ⟨(hp i v hv).1.trans (hp' i v hv).1.symm, (hp i v hv).2.trans (hp' i v hv).2.symm⟩⟩

/-- **The notes stay as the table grows.** -/
theorem absParts_stable (a : Rho × Mat) (κ : ℕ) (b : Pair) {s : State St} {T T' : PTab St} (h : Settled a κ s T)
    (e : Extends T T') :
    extraOf St a κ b s T' = extraOf St a κ b s T ∧ coreOf St a κ b s T' = coreOf St a κ b s T ∧
      ∀ z, TargetPending St κ s T' z ↔ TargetPending St κ s T z := by
  obtain ⟨hb, hp⟩ := h T' e
  refine ⟨?_, ?_, fun z => ?_⟩
  · simp only [extraOf]
    congr 1
    · funext v; split_ifs with hv
      · rw [hb v hv]
      · rfl
    · funext i v; split_ifs with hv
      · rw [hb v hv.1, (hp i v hv.1).1]
      · rfl
  · have hs : ∀ n, slotView a κ s T' n = slotView a κ s T n := fun n => by
      have e : (fun p : ℕ × Core.Binding => p.1 / St.L = κ ∧ ∃ m : Fin St.L, (m : ℕ) = n ∧
          bindingOf a s T' p.1 = some (m, p.2)) =
          (fun p => p.1 / St.L = κ ∧ ∃ m : Fin St.L, (m : ℕ) = n ∧ bindingOf a s T p.1 = some (m, p.2)) := by
        funext p; apply propext; constructor
        · rintro ⟨hv, m, hm, hbm⟩; exact ⟨hv, m, hm, (hb p.1 hv) ▸ hbm⟩
        · rintro ⟨hv, m, hm, hbm⟩; exact ⟨hv, m, hm, (hb p.1 hv).symm ▸ hbm⟩
      simp only [slotView, e]
    simp only [coreOf, hs]
  · simp only [TargetPending]
    constructor
    · rintro ⟨i, v, M, hv, hi, h3, ho, hpp⟩; exact ⟨i, v, M, hv, hi, h3, ho, (hp i v hv).2 ▸ hpp⟩
    · rintro ⟨i, v, M, hv, hi, h3, ho, hpp⟩; exact ⟨i, v, M, hv, hi, h3, ho, (hp i v hv).2.symm ▸ hpp⟩
end Freshet.Views
