import Potluck.Spec.Scheme
import Faest.Spec.Instances
/-!
# A FAEST′ signature is bound to one message, even if the signer is malicious (`prop:mbs` of the paper)

This is what change C3 of `Scheme.lean` is for.
The bound is statistical: the adversary is classical, its computation is unbounded, and
nothing is assumed about AES. It needs `TablesOK`.
The propositions are proved in `Potluck/Binding/Main.lean`.
-/
namespace Faest.Binding
open Prog hiding pure bind

/-- The hashes whose tag is `random` go to the random oracle. The others are the fixed function `H`. -/
def partly {m : Nat} {α : Type} (random : Tag → Bool) (H : Query → BitVec m) (p : Prog (RO m) α) : Prog (RO m) α :=
  p.lift (S := RO m) fun q => if random q.tag then ask (S := RO m) q else .pure (H q)

/-- The adversary outputs any public key, two messages and one signature. -/
abbrev Adversary (C : Ctx) := Prog C.O (PK C.P × Bits × Bits × Bits)

def game (C : Ctx) (A : Adversary C) : Prog C.O Bool := do
  let (pk, msg, msg', σ) ← A
  let ok ← C.verifyBits' pk msg σ
  let ok' ← C.verifyBits' pk msg' σ
  pure (msg != msg' && ok && ok')

/-- The adversary and the two verifications together make at most `q0` queries to `H₂⁰` and `q3` to `H₂³`. These two hashes
are random oracles. Each of the others is a random oracle or a fixed function, and may be queried without limit. -/
def MessageBound : Prop :=
  ∀ (s : ParamSet) (T : Tables s.params) (skWithX : Bool),
    let C := faest s T skWithX
    C.TablesOK → ∀ (random : Tag → Bool) (H : Query → C.Ans), random .H20 = true → random .H23 = true →
    ∀ (A : Adversary C) (q0 q3 : Nat),
      (game C A).AtMost (fun x : Query => x.tag = .H20) q0 → (game C A).AtMost (fun x : Query => x.tag = .H23) q3 →
      probROM (partly random H (game C A)) ≤
        (C.P.lam : Rat) * q3 / 2 ^ (C.P.lam + 1) + (q0 : Rat) ^ 2 / 2 ^ (2 * C.P.lam + 1)

/-- The verifications add at most two queries to each of these hashes. -/
def VerifyCost : Prop := ∀ (C : Ctx) (A : Adversary C) (t : Tag) (q : Nat), t = .H20 ∨ t = .H23 →
  A.AtMost (fun x : Query => x.tag = t) q → (game C A).AtMost (fun x : Query => x.tag = t) (q + 2)

/-- The game can be won: if `H₂³` is zero and the other hashes are random, one output wins for certain. -/
def Winnable : Prop := ∀ (s : ParamSet) (T : Tables s.params) (skWithX : Bool),
  ∃ out, probROM (partly (fun t => t != .H23) (fun _ => 0) (game (faest s T skWithX) (pure out))) = 1

end Faest.Binding
