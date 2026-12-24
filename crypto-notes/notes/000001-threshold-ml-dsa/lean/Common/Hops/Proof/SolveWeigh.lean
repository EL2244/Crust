import Common.Hops.Statement.Boxes
import Quantum.Proof.BaseTop
import Common.Hops.Proof.Via
/-! # Weighed routines: they are plain, they bind, and they compose -/
noncomputable section
namespace Common.Hop.Made
open Classical Quantum
variable {Q Q' Q'' Z Z₀ Z₁ β γ T' : Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type} {V₀ : Z₀ → Type} {V₁ : Z₁ → Type}
  {o' : Q' → Bool} {o'' : Q'' → Bool} {k m : ℕ}

theorem weigh_mono {f : Prog (Q' ⊕ Z) (Two R' V) β} {m' : ℕ} (u : Weigh o' k f m) (l : m ≤ m') : Weigh o' k f m' := by
  induction f generalizing m m' with
  | ret b => trivial
  | draw p g ih => exact u
  | ask y g ih =>
    rcases y with x | z
    · exact ⟨u.1, u.2.1.trans l, fun r => ih r (u.2.2 r) (Nat.sub_le_sub_right l _)⟩
    · exact ⟨u.1.trans l, fun r => ih r (u.2 r) (Nat.sub_le_sub_right l _)⟩
theorem weigh_plain {f : Prog (Q' ⊕ Z) (Two R' V) β} (u : Weigh o' 1 f m) : Law.Plain (Sum.elim o' fun _ => true) f m := by
  induction f generalizing m with
  | ret b => trivial
  | draw p g ih => exact u
  | ask y g ih =>
    rcases y with x | z
    · exact ⟨u.1, u.2.1, fun r => ih r (u.2.2 r)⟩
    · exact ⟨rfl, u.1, fun r => ih r (u.2 r)⟩
theorem weigh_just {f : Prog (Q' ⊕ Z) (Two R' V) β} (u : Weigh o' k f m) : Just (Sum.elim o' fun _ => true) f := by
  induction f generalizing m with
  | ret b => trivial
  | draw p g ih => exact u
  | ask y g ih =>
    rcases y with x | z
    · exact ⟨u.1, fun r => ih r (u.2.2 r)⟩
    · exact ⟨rfl, fun r => ih r (u.2 r)⟩
theorem weigh_bind {f : Prog (Q' ⊕ Z) (Two R' V) β} {g : β → Prog (Q' ⊕ Z) (Two R' V) γ} {n : ℕ} (u : Weigh o' k f m)
    (v : ∀ b, Weigh o' k (g b) n) : Weigh o' k (f.bind g) (m + n) := by
  induction f generalizing m with
  | ret b => exact weigh_mono (v b) (Nat.le_add_left ..)
  | draw p c ih => exact u
  | ask y c ih =>
    rcases y with x | z
    · exact ⟨u.1, u.2.1.trans (Nat.le_add_right ..), fun r => weigh_mono (ih r (u.2.2 r)) (by have := u.2.1; omega)⟩
    · exact ⟨u.1.trans (Nat.le_add_right ..), fun r => weigh_mono (ih r (u.2 r)) (by have := u.1; omega)⟩
theorem weigh_right {f : Prog (Q'' ⊕ Z₁) (Two R'' V₁) β} (u : Weigh o'' k f m) : Weigh o'' k (right (V₀ := V₀) f) m := by
  induction f generalizing m with
  | ret b => trivial
  | draw p g ih => exact u
  | ask y g ih =>
    rcases y with x | z
    · exact ⟨u.1, u.2.1, fun r => ih r (u.2.2 r)⟩
    · exact ⟨u.1, fun r => ih r (u.2 r)⟩
/-- A routine whose calls below weigh K, under routines of weight K. -/
theorem weigh_both {ans' : T' → (y : Q') → Prog (Q'' ⊕ Z₁) (Two R'' V₁) (R' y)} {t : T'} {K : ℕ}
    (h : ∀ y, o' y → Weigh o'' k (ans' t y) K) {f : Prog (Q' ⊕ Z₀) (Two R' V₀) β} (u : Weigh o' K f m) :
    Weigh o'' k (f.via (readsBoth ans' t)) m := by
  induction f generalizing m with
  | ret b => trivial
  | draw p g ih => exact u
  | ask y g ih =>
    rcases y with x | z
    · exact weigh_mono (weigh_bind (weigh_right (h x u.1)) fun r => ih r (u.2.2 r)) (by have := u.2.1; omega)
    · exact ⟨u.1, fun r => ih r (u.2 r)⟩
end Common.Hop.Made
