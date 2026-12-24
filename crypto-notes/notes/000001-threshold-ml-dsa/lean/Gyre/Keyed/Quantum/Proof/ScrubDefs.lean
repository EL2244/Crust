import Gyre.Keyed.Quantum.Proof.ScrubWay
import Gyre.Keyed.Quantum.Proof.ScrubLog
/-! # The tags that the table may hold, and the two halves of the step from game 1 to game 2 -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted.Scrub
open Common Gyre.Circuit Gyre.Engine Classical Finset Function
open scoped ENNReal
variable {p : Setup} {π : Primitives}

/-- The place of a tag of member `l` for dealer `i` in the table of honest code. -/
abbrev PT (sid : Digest) (i l : Party p) (y : Digest) : Late.In (kinds p π) ⊕ Side p π := .inr (.inr (.inl (.tag 0 sid i l y)))
/-- The member is corrupt, the dealer has disclosed, or the member has made the tag. -/
def Permit (m : Mem p π) (sid : Digest) (i l : Party p) (y : Digest) : Prop := l ∈ p.C ∨ (sid, i) ∈ m.opened ∨
  ∃ w ∈ m.state.procs, w.party = l ∧ w.batch.map (·.sid) = some sid ∧ y ∈ w.said ∧ (w.keys i).isSome
def Clean (m : Mem p π) (U : Part p π) : Prop :=
  (∀ x ∈ m.state.procs, Fit x) ∧ ∀ sid i l y, U (PT sid i l y) ≠ none → Permit m sid i l y
/-- What follows reads the list as a set. -/
def Blind {α β : Type} (K : α × Mem p π × Log p π → Tabs p π β) (φ : β → ℝ≥0∞) : Prop :=
  ∀ a m l l' U, LogEq l l' → val law₂ (K (a, m, l)) φ U ≤ val law₂ (K (a, m, l')) φ U
/-- One step of game 1 wins at most `N / 2 ^ 256` more often than one step of game 2, and a read of the oracle no more often. -/
def NearStep : Prop := ∀ (p : Setup) (π : Primitives) (z : Seeds p.N π) (ω : Late.Draws (kinds p π)) enc mat Γ H E
  (x : In p π ⊕ Move p π) (m : Mem p π) (l : Log p π) (U : Part p π), Good 2 z ω enc (m, l) U → Clean m U →
  ∀ (β : Type) (K : Two In.Out (fun _ => Sent p π) x × Mem p π × Log p π → Tabs p π β) (φ : β → ℝ≥0∞), (∀ b, φ b ≤ 1) → Blind K φ →
    val law₂ (host 1 z ω enc mat Γ H E x (m, l) >>= K) φ U ≤
      val law₂ (host 2 z ω enc mat Γ H E x (m, l) >>= K) φ U + x.isRight.toNat * (p.N * (2 ^ 256)⁻¹)
/-- Game 2 keeps the table clean until a clash. -/
def CleanStep : Prop := ∀ (p : Setup) (π : Primitives) (z : Seeds p.N π) (ω : Late.Draws (kinds p π)) enc mat Γ H E
  (x : In p π ⊕ Move p π) (m : Mem p π) (l : Log p π) (U : Part p π), Clean m U →
  ∀ r ∈ (lawWith (ro law₂) (host 2 z ω enc mat Γ H E x (m, l)) U).support, Clash r.1.2.2 ∨ Clean r.1.2.1 r.2
/-- A read touches the place of a tag only if it reads that tag, as honest code or at a shown key. -/
theorem look_tags (z : Seeds p.N π) (ν : ℕ → Digest) (all inlaid : Prop) (m : Mem p π) (x : In p π) :
    Path (fun a => ∀ sid i l y, a = PT sid i l y → (∃ k, x = .tag k sid i l y) ∧ (all ∨ m.Shown sid i l)) (fun _ _ => True) (fun _ => True)
      (look z ν all inlaid m x) := by
  generalize hP : (fun a => ∀ sid i l y, a = PT (π := π) sid i l y → (∃ k, x = .tag k sid i l y) ∧ (all ∨ m.Shown sid i l)) = P
  have one (c : Late.In (kinds p π) ⊕ Side p π) (hc : ∀ sid i l y, c ≠ PT sid i l y) :
      Path P (fun _ _ => True) (fun _ => True) (call (R := Two Late.In.Out Side.Out) c) :=
    ⟨hP ▸ fun sid i l y e => (hc sid i l y e).elim, fun _ _ => trivial⟩
  have dr (a : Address p) : Path P (fun _ _ => True) (fun _ => True) (drawn (π := π) a) := one _ fun _ _ _ _ e => by cases e
  have col (k sid d b i l) : Path P (fun _ _ => True) (fun _ => True) (column (p := p) (π := π) k sid d b i l) := by
    unfold column; exact Path.each' fun _ => one _ fun _ _ _ _ e => by cases e
  have pb (y : In p π) : Path P (fun _ _ => True) (fun _ => True) (pub y) := by
    cases y with
    | pad => unfold pub; dsimp only; split; exact col ..; exact one _ fun _ _ _ _ e => by cases e
    | _ => exact one _ fun _ _ _ _ e => by cases e
  cases x with
  | mask =>
    unfold look; dsimp only; split
    · exact one _ fun _ _ _ _ e => by cases e
    · exact pb _
  | kappa | half | tagKey | stream =>
    unfold look; dsimp only; split
    · refine (dr _).bind fun _ _ => ?_
      split
      · exact (one _ fun _ _ _ _ e => by cases e).map fun _ _ => trivial
      · exact pb _
    · exact pb _
  | tag =>
    unfold look; dsimp only; split
    · next h =>
      refine (dr _).bind fun _ _ => (one _ fun _ _ _ _ e => by cases e).bind fun _ _ => ?_
      split
      · exact ⟨hP ▸ fun _ _ _ _ e => by cases e; exact ⟨⟨_, rfl⟩, h.2⟩, fun _ _ => trivial⟩
      · exact pb _
    · exact pb _
  | pad =>
    unfold look; dsimp only; split
    · refine (dr _).bind fun _ _ => (one _ fun _ _ _ _ e => by cases e).bind fun _ _ =>
        (dr _).bind fun _ _ => (one _ fun _ _ _ _ e => by cases e).bind fun _ _ => ?_
      split
      · exact col ..
      · exact pb _
    · exact pb _
  | nonce => trivial
  | coin => exact pb _
  | hash => exact pb _
end Gyre.Keyed.Typed.Lifted.Scrub
