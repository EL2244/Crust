import Refine.Flat.Proof.Listing
import Refine.Flat.Proof.Points
/-! # The rounds over the primes, one at a time -/
noncomputable section
namespace Refine.Flat
open Tape
open Aggregate.Flat (Ext after)
variable {σ L F G : Type} [Field L] [CommRing F] [CommRing G] (T : Tape σ L) (A : Ext F) (B : Ext G) (dig : Bool) (g : ℕ)

theorem after_affine (u z v m₀ m₂ x : G) : after (u * z + v) m₀ m₂ x = u * x * z + after v m₀ m₂ x := by
  unfold after; ring
theorem Pt.zeros {α β : Type} [Inhabited α] [Zero β] {R : α → β → Prop} {x : α} (h : R x 0) {n : ℕ} :
    Pt R (List.replicate n x) n 0 :=
  ⟨List.length_replicate, fun i hi => by rw [getElem!_pos _ i (by simpa using hi), List.getElem_replicate]; exact h⟩

/-- The messages and the coins of one round. -/
def oneRound : Soft σ ((F × F) × (G × G) × F × G) := do
  let a ← T.readOf A; let b ← T.readOf A
  let c ← ifDigest dig (T.readOf B); let d ← ifDigest dig (T.readOf B)
  T.grind g
  let x ← T.drawOf A
  let y ← ifDigest dig (T.drawOf B)
  pure ((a, b), (c, d), x, y)
/-- The state after a round at coordinate k. -/
def moved (step : ℕ → F → F → F → F → F) (k : ℕ) (st : (F × (ℕ → F)) × G × (ℕ → G)) (o : (F × F) × (G × G) × F × G) :
    (F × (ℕ → F)) × G × (ℕ → G) :=
  ((step k st.1.1 o.1.1 o.1.2 o.2.2.1, Function.update st.1.2 k o.2.2.1), after st.2.1 o.2.1.1 o.2.1.2 o.2.2.2,
    Function.update st.2.2 k o.2.2.2)
theorem down_succ {n i : ℕ} (h : i < n) : (List.range (n - i)).reverse = (n - 1 - i) :: (List.range (n - (i + 1))).reverse := by
  rw [show n - i = n - 1 - i + 1 by omega, List.range_succ, List.reverse_append, show n - (i + 1) = n - 1 - i by omega]; rfl
theorem bothRounds_down (step : ℕ → F → F → F → F → F) {n i : ℕ} (h : i < n) (st) :
    T.bothRounds A B dig g step (List.range (n - i)).reverse st = oneRound T A B dig g >>= fun o =>
      T.bothRounds A B dig g step (List.range (n - (i + 1))).reverse (moved step (n - 1 - i) st o) := by
  rw [down_succ h]
  simp only [bothRounds, oneRound, moved, bind_assoc, pure_bind]
/-- The messages and the coin of a round on a digit. -/
def digitRound : Soft σ (G × G × G) := do
  let c ← T.readOf B; let d ← T.readOf B; let y ← T.drawOf B
  pure (c, d, y)
section
variable {T B} {s s₁ s₂ s₃ : σ} {x y z : G} {m₁ m₂ m₃ : Prop}
theorem digitRound_some (e₁ : T.readOf B s = some (x, s₁, m₁)) (e₂ : T.readOf B s₁ = some (y, s₂, m₂))
    (e₃ : T.drawOf B s₂ = some (z, s₃, m₃)) : digitRound T B s = some ((x, y, z), s₃, m₁ ∨ m₂ ∨ m₃) := by
  rw [digitRound, Soft.bind_some e₁, Soft.bind_some e₂, Soft.bind_some e₃]; simp [Soft.pure_apply]
theorem digitRound_first (e₁ : T.readOf B s = none) : digitRound T B s = none := Soft.bind_none e₁ _
theorem digitRound_second (e₁ : T.readOf B s = some (x, s₁, m₁)) (e₂ : T.readOf B s₁ = none) : digitRound T B s = none := by
  rw [digitRound, Soft.bind_some e₁, Soft.bind_none e₂]; rfl
end
theorem digitRounds_down {n i : ℕ} (h : i < n) (st) :
    T.digitRounds B (List.range (n - i)).reverse st = digitRound T B >>= fun o => T.digitRounds B
      (List.range (n - (i + 1))).reverse (after st.1 o.1 o.2.1 o.2.2, Function.update st.2 (n - 1 - i) o.2.2) := by
  rw [down_succ h]
  simp only [digitRounds, digitRound, bind_assoc, pure_bind]
/-- The first draws. -/
def firstDraws (n g₂ : ℕ) : Soft σ ((ℕ → F) × (ℕ → F) × G) := do
  T.grind g₂
  let tf ← many (T.drawOf A) n
  T.grindSub g₂
  let ρ ← many (T.drawOf A) 8
  let ρ' ← ifDigest dig (T.drawOf B)
  pure (tf, ρ, ρ')
theorem primes_eq (n db g₂ : ℕ) (start : G → G) : T.primes A B dig n db g₂ g start = (do
    let f ← firstDraws T A B dig n g₂
    let a ← T.bothRounds A B dig g (fun k c m₁ m₂ x => c - f.1 k * (m₁ + m₂) + x * (m₁ + x * m₂)) (List.range n).reverse
      ((0, 0), start f.2.2, 0)
    let b ← T.bothRounds A B dig g (fun _ => after) (List.range 8).reverse ((a.1.1, 0), a.2.1, 0)
    let c ← T.digitRounds B (List.range (if dig then db else 0)).reverse (b.2.1, 0)
    pure ⟨f.2.1, a.1.2, b.1.2, b.1.1, f.2.2, a.2.2, b.2.2, c.2, c.1⟩) := by
  cases dig <;> simp [primes, firstDraws]

end Refine.Flat
