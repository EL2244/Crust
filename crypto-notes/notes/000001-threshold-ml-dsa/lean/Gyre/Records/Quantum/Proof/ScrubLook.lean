import Gyre.Records.Quantum.Proof.ScrubBase
/-! # The places of the private table that a read touches -/
noncomputable section
namespace Gyre.Records.Typed.Lifted.Scrub
open Common Gyre.Circuit Classical Finset Function Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start Path lawWith_serve_eq)
open Gyre.Keyed.Typed (flat embed opens)
open scoped ENNReal
variable {p : Setup} {π : Primitives}

/-- A place in the table of honest code. -/
abbrev PV (x : In p π) : Late.In (kinds p π) ⊕ Side p π := .inr (.inr (.inl x))
/-- A read of `x` touches the place of a tag only if it reads that tag, as honest code or at a shown key. It touches the place of a mask or a gift
only if it reads that mask or gift, and sees all. -/
def Touches (sees : Prop) (m : Mem p π) (x : In p π) : In p π → Prop
  | .tag _ sid i l y => (∃ k, x = .tag k sid i l y) ∧ (sees ∨ m.Shown sid i l)
  | .mask b K ct sid i l κ => sees ∧ x = .mask b K ct sid i l κ
  | .give K ct sid V i j => sees ∧ x = .give K ct sid V i j
  | _ => True
theorem look_priv (z : Seeds p.N π) (ν : ℕ → Digest) (honest all inlaid : Prop) (m : Mem p π) (x : In p π) :
    Path (fun a => ∀ y, a = PV y → Touches (honest ∨ all) m x y) (fun _ _ => True) (fun _ => True) (look z ν honest all inlaid m x) := by
  generalize hP : (fun a => ∀ y, a = PV (π := π) y → Touches (honest ∨ all) m x y) = P
  have one (c : Late.In (kinds p π) ⊕ Side p π) (hc : ∀ y, c ≠ PV y) :
      Path P (fun _ _ => True) (fun _ => True) (call (R := Two Late.In.Out Side.Out) c) :=
    ⟨hP ▸ fun y e => (hc y e).elim, fun _ _ => trivial⟩
  have pv (y : In p π) (hy : Touches (honest ∨ all) m x y) : Path P (fun _ _ => True) (fun _ => True) (priv y) :=
    ⟨hP ▸ fun _ e => by cases e; exact hy, fun _ _ => trivial⟩
  have dr (a : Address) : Path P (fun _ _ => True) (fun _ => True) (drawn (p := p) (π := π) a) :=
    (one _ fun _ e => by cases e).map fun _ _ => trivial
  have col (k sid d b i l) : Path P (fun _ _ => True) (fun _ => True) (column (p := p) (π := π) k sid d b i l) := by
    unfold column; exact Path.each' fun _ => one _ fun _ e => by cases e
  have pb (y : In p π) : Path P (fun _ _ => True) (fun _ => True) (pub y) := by
    cases y with
    | pad => unfold pub; dsimp only; split; exact col ..; exact one _ fun _ e => by cases e
    | _ => exact one _ fun _ e => by cases e
  have iff {α : Type} {c : Prop} {i : Decidable c} {a b : Tabs p π α} (ha : c → Path P (fun _ _ => True) (fun _ => True) a)
      (hb : Path P (fun _ _ => True) (fun _ => True) b) : Path P (fun _ _ => True) (fun _ => True) (@ite _ c i a b) := by
    split
    exacts [ha ‹_›, hb]
  cases x with
  | mask => unfold look; exact iff (fun h => pv _ ⟨h.1, rfl⟩) (pb _)
  | give K ct sid V i j => unfold look; exact iff (fun h => (pv (.give K ct sid V i j) ⟨h.1, rfl⟩).map fun _ _ => trivial) (pb _)
  | kappa | half | tagKey | stream =>
    unfold look; exact iff (fun _ => (dr _).bind fun _ _ => iff (fun _ => (pv _ (by trivial)).map fun _ _ => trivial) (pb _)) (pb _)
  | tag =>
    unfold look
    refine iff (fun h => (dr _).bind fun _ _ => (pv _ (by trivial)).bind fun _ _ => iff (fun _ => pv _ ⟨⟨_, rfl⟩, ?_⟩) (pb _)) (pb _)
    have := h.2
    split at this <;> tauto
  | pad =>
    have dif {α : Type} {c : Prop} {i : Decidable c} {a : c → Tabs p π α} {b : ¬ c → Tabs p π α}
        (ha : ∀ h, Path P (fun _ _ => True) (fun _ => True) (a h)) (hb : ∀ h, Path P (fun _ _ => True) (fun _ => True) (b h)) :
        Path P (fun _ _ => True) (fun _ => True) (@dite _ c i a b) := by
      split
      exacts [ha _, hb _]
    unfold look
    exact dif (fun _ => (dr _).bind fun _ _ => (pv _ (by trivial)).bind fun _ _ => (dr _).bind fun _ _ => (pv _ (by trivial)).bind fun _ _ =>
      iff (fun _ => col ..) (pb _)) fun _ => pb _
  | nonce => trivial
  | coin => exact pb _
  | hash => exact pb _
theorem pub_priv (x : In p π) : Path (fun a => ∀ y, a ≠ PV y) (fun _ _ => True) (fun _ => True) (pub x) := by
  cases x with
  | pad =>
    unfold pub; dsimp only; split
    · unfold column; exact Path.each' fun _ => ⟨fun _ e => (by cases e), fun _ _ => trivial⟩
    · exact ⟨fun _ e => (by cases e), fun _ _ => trivial⟩
  | _ => exact ⟨fun _ e => (by cases e), fun _ _ => trivial⟩
theorem keysAt_priv (x : Proc p π) (sid M) : Path (fun a => ∀ y, a ≠ PV y) (fun _ _ => True) (fun _ => True) (keysAt x sid M) :=
  ⟨fun _ e => (by cases e), fun _ _ _ => trivial⟩
end Gyre.Records.Typed.Lifted.Scrub
