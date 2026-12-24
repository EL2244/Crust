import RangeKeys.Statement.ListsRoot
import RangeKeys.Witness.SteadyStatement
/-! # Under a root, the approvers' policy on lists is needed -/
noncomputable section
namespace RangeKeys.ListsRoot.Control
open Common ShortLived Classical Finset Function NilasRoot RangeKeys.ListsRoot RangeKeys.Lists
variable {G : Setting} {Y : Pool G} {X : Full.Dealing G} {α : Type}

abbrev none₀ : NilasRoot.Oracles := ⟨Empty, fun _ => Unit, fun _ => .pure ()⟩
/-- A root that cannot be forged: a string is valid if it was signed. -/
abbrev ideal : Root (sharedH.sum none₀) where
  I := Unit
  Q := Bytes
  σ := List Bytes
  R _ := Unit
  first := pure ((), [])
  host m s := pure ((), m :: s)
  Key := Unit
  names m := some ((), m)
  took _ _ := true
  Witness := Unit
  valid _ m _ s := pure (m ∈ s)
  enough _ _ l := l ≠ []
/-- A policy of the approvers, and the join under it. -/
abbrev Policy (Y : Pool G) (X : Full.Dealing G) := Unit × (leaf Y X).I → Bytes → Card Y → Prop
abbrev J (hl : Policy Y X) : Join := under Y X none₀ ideal hl
variable (hl : Policy Y X)
def aH (p : P α) : Prog ((J hl).all.Z ⊕ (J hl).game.Q) (Two (J hl).all.V (J hl).game.R) α :=
  p.via fun x => call (R := Two (J hl).all.V (J hl).game.R) (Sum.inl (Sum.inl x))
/-- The adversary holds a key pair `k` of its own, names a list with no honest place, vouches for the key 0 and has it certified. -/
def outsider (k : G.Γ.PK × G.Γ.SK) (σ₀ : G.Γ.Sig) (who : Fin G.D ↪ Party G) :
    (J hl).game.Adversary (Output (J hl) × Card Y) := fun i => do
  let a := i.2.1
  let v ← aH hl (G.Γ.sign k.2 (Y.str (fun _ => none, [], []) ⟨a.1, 0, 0⟩))
  let mu ← aH hl (digest call (⟨a.1, a.2, 0⟩ : PK) [])
  let o : Out ← aH hl (call (mu ++ w1Encode 0))
  let c : Card Y := ⟨(fun _ => none, [], []), fun _ => k.1, a.1, 0, who, fun _ => v.getD σ₀⟩
  let m := formatted Root.rangeContext c.fields.bytes
  let _ ← call (R := Two (J hl).all.V (J hl).game.R) (Sum.inr (.approve m c))
  pure (⟨(), m, (), ⟨a.2, [], [⟨take 48 o, 0, 0⟩]⟩⟩, c)
/-- **The policy on lists is needed.** Under a root that cannot be forged and identity keys that always sign, this program, which
uses no secret of an honest party, misleads a verifier for sure if approvers admit every list, and never if they admit only
sound lists. -/
def PolicyNeeded : Prop := ∀ (G : Setting) (Y : Pool G) (X : Full.Dealing G) E w, Y.Fit E w →
  ∀ (k : G.Γ.PK × G.Γ.SK) σ₀ who, ((∀ H, SignsUnder G H) → (∀ H, k ∈ (fixed H G.Γ.keygen).support) →
    misled (Y := Y) (X := X) (Z₀ := none₀) (root := ideal) (outsider (fun _ _ _ => True) k σ₀ who) = 1) ∧
  ∀ hl : Policy Y X, OwnLists hl → misled (Y := Y) (X := X) (Z₀ := none₀) (root := ideal) (outsider hl k σ₀ who) = 0
end RangeKeys.ListsRoot.Control
