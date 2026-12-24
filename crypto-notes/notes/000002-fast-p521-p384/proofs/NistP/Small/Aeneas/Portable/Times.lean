import NistP.Small.Aeneas.Portable.Ops
import NistP.Small.Net
/-! # Products that become atoms -/
namespace NistP.Small.Aeneas.Port
open NistP.SmallBase NistP.SmallBase.Trace
variable {p : ℕ} {D : Ideal} {ι : ℕ → List ℕ} {ρ : ℕ → ZMod p} {A : Atoms} {k : ℕ}

theorem times_eval (H : Agrees D ι ρ A) {a b r} (e : times A.look k a b = some r) : r.eval ρ = a.eval ρ * b.eval ρ := by
  simp only [times, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨q, h, e⟩ := e
  rw [← mul_eval H h]
  split at e
  · split at e
    · cases e; rfl
    · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
      obtain ⟨i, hi, rfl⟩ := e
      simp [Poly.eval, Mono.eval, look_eval H hi, Atom.eval]
  · cases e; rfl

theorem fits_real' [NeZero p] (B : D.Basic) (H : Agrees D ι ρ A) {free} {E : Expected} (N : E.Natural) (F : ∀ f, free f → ∀ a, D.pre f a)
    {T r} (f : fits free [] (E (sig A k)) T) (h : (E (real p D ι)).Holds D r) : (T.map (·.eval D ι ρ)).Holds D r := by
  let S : Sig (Both ρ) (BothD D ι ρ) := { pairs H B with
    mul a b := ⟨((sig A k).mul a.1.1 b.1.1, a.1.2 * b.1.2), fun q e => by
      simp only [sig, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
      obtain ⟨x, hx, y, hy, e⟩ := e; rw [times_eval H e, a.2 x hx, b.2 y hy]⟩ }
  have a := N (S := S) (T := sig A k) (f := (·.1.1)) (g := (·.1.1)) (by constructor <;> intros <;> first | rfl | constructor <;> intros <;> rfl)
  have b := N (S := S) (T := real p D ι) (f := (·.1.2)) (g := (·.1.2)) (by constructor <;> intros <;> first | rfl | constructor <;> intros <;> rfl)
  exact fits_sound F (E S) T [] (by simp) (by rw [a]; exact f) (by rw [b]; exact h)

end NistP.Small.Aeneas.Port
