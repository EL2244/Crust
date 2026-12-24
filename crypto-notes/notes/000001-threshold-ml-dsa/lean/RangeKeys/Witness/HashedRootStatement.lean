import RangeKeys.Statement.HashedRoot
import RangeKeys.Statement.HashedPlain
import RangeKeys.Witness.RootStatement
/-! # Under a root, with digests as names: the premises can be met, the policy is needed, and other sizes are not covered -/
noncomputable section
namespace RangeKeys.HashedRoot.Control
open Common ShortLived Classical Finset Function NilasRoot RangeKeys.HashedRoot RangeKeys.Hashed
open RangeKeys.Lists (SignsUnder)
open RangeKeys.ListsRoot.Control (none₀ ideal)
variable {G : Setting} {B : Book G} {X : Full.Dealing G} {α : Type}

/-- A policy of the approvers, and the join under a root that cannot be forged. -/
abbrev Policy (B : Book G) (X : Full.Dealing G) := Unit × (leaf B X).I → Bytes → Card B → Prop
abbrev J (hl : Policy B X) : Join := under B X none₀ ideal hl
variable (hl : Policy B X)
def aH (p : P α) : Prog ((J hl).all.Z ⊕ (J hl).game.Q) (Two (J hl).all.V (J hl).game.R) α :=
  p.via fun x => call (R := Two (J hl).all.V (J hl).game.R) (Sum.inl (Sum.inl x))
/-- The adversary holds a key pair `k` of its own. It names the list `x`, vouches for the key 0, has it certified and signs `msg` under
it. It opens no session. -/
def outsider (x : Members B ⊕ Bytes) (msg : Bytes) (k : G.Γ.PK × G.Γ.SK) (σ₀ : G.Γ.Sig) (who : Fin G.D ↪ Party G) :
    (J hl).game.Adversary (Output (J hl) × Card B) := fun i => do
  let a := i.2.1
  let d : Dig ← call (R := Two (J hl).all.V (J hl).game.R) (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Name.list x)))))
  let v ← aH hl (G.Γ.sign k.2 (B.str d ⟨a.1, 0, 0⟩ []))
  let mu ← aH hl (digest call (⟨a.1, a.2, 0⟩ : PK) msg)
  let o : Out ← aH hl (call (mu ++ w1Encode 0))
  let c : Card B := ⟨x, fun _ => k.1, a.1, 0, [], who, fun _ => v.getD σ₀⟩
  let m := formatted Root.rangeContext (HashedRoot.Fields.bytes ⟨d, a.1, 0, []⟩)
  let _ ← call (R := Two (J hl).all.V (J hl).game.R) (Sum.inr (.approve m c))
  pure (⟨(), m, (), ⟨a.2, msg, [⟨take 48 o, 0, 0⟩]⟩⟩, c)
/-- **The policy on lists is needed.** On the list with no honest place, this program misleads a verifier for sure if approvers admit
every list and identity keys always sign, while `broken`, which bounds `misled` in `UnderRoot`, is 0. It never misleads a verifier if
approvers admit lists of this size only when sound. -/
def PolicyNeeded : Prop := ∀ (G : Setting) (B : Book G) (X : Full.Dealing G) E w, B.Fit E w →
  ∀ msg (k : G.Γ.PK × G.Γ.SK) σ₀ who, ((∀ H, SignsUnder G H) → (∀ H, k ∈ (fixed H G.Γ.keygen).support) →
    let A := outsider (B := B) (X := X) (fun _ _ _ => True) (.inl default) msg k σ₀ who
    misled (Z₀ := none₀) (root := ideal) A = 1 ∧ (J fun _ _ _ => True).broken A = 0) ∧
  ∀ hl : Policy B X, OwnLists hl → misled (B := B) (X := X) (Z₀ := none₀) (root := ideal) (outsider hl (.inl default) msg k σ₀ who) = 0
/-- The policy that admits sound lists of this size with the honest parties' own keys, and all other lists. -/
def freely (B : Book G) (X : Full.Dealing G) : Policy B X := fun i _ c => (∃ b, c.list = .inr b) ∨ c.Own i.2.2
/-- **Other sizes are not covered.** This policy meets the premise of the claims. Under it, on the bytes of another list, the same
program has any message accepted for sure with no session opened, and `misled` is 0. -/
def ForeignPasses : Prop := ∀ (G : Setting) (B : Book G) (X : Full.Dealing G), OwnLists (freely B X) ∧
  ∀ b msg (k : G.Γ.PK × G.Γ.SK) σ₀ who, (∀ H, SignsUnder G H) → (∀ H, k ∈ (fixed H G.Γ.keygen).support) →
    let A := outsider (freely B X) (.inr b) msg k σ₀ who
    (J (freely B X)).game.adv (fun o => accepted (fun o' s => o'.signed.msg = msg ∧ o'.signed.sigs ≠ [] ∧ s.2.2.2.1 = .empty) o.1) A = 1 ∧
      misled A = 0
/-- **The premises of `HashedRoot.AtRows` hold together**, apart from those on the root: 128 parties with ML-DSA-65 identity keys, 1,024
identities, `2^40` sessions, plain encodings (`Sized` gives the cut), the specification's sampler, `2^128` calls, `2^90` moves, and the
2,004 calls a step of a stock root (`NilasRoot.UnderStock`). -/
def Met : Prop := ∀ pre : Bytes,
  let row : Row := ⟨67, [1, 7], [1, 3], [1, 7, 49, 346], [1, 7, 49, 85], 12, 27100, 553, 48537⟩
  let G := Witness.committee 128 1 553 ∅ row []
  let B := Plain.book G 1024 (2 ^ 40) pre; let X := Sampler.dealing (Plain.setting G) row 8
  Plain.Sized G 2002 ∧ B.Fit (Plain.first G) 2002 ∧ X.Fit ∧ Encoded B ∧ (∀ pk m s, NoDraw (G.Γ.verify pk m s)) ∧
    OwnLists (B := B) (X := X) (fun (i : Unit × _) (_ : Unit) c => c.Own i.2.2) ∧ (Plain.setting G).OnRow row ∧
    2 * (2 ^ 128 + (2004 + G.D * 2002 + 1) * (2 ^ 90 + 1)) + B.more 2002 (2 ^ 90) 2 ≤ 2 ^ 130
end RangeKeys.HashedRoot.Control
