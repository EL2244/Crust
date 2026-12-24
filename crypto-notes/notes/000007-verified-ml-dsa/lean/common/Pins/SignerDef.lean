import Complete.Stmt
import Signer.Spec
/-! Signers that show their key or give no signature, their adversaries, and the terms of the bounds as numbers. -/
namespace MlDsa.Signer.Test
open Skel
variable {X : Type} (x : X)

def octets (b : Bytes) : Octets := b.map (Fin.ofNat 256)
/-- The public part of the first reply. -/
def said : Ans → Bytes
  | .seen l => (l.findSome? fun | .reply a _ => some a | _ => none).getD []
  | _ => []
/-- The specification, but key generation shows the private key first. -/
noncomputable def leaky (_ : X) : Exec := fun e ins => (Spec.exec e ins).map fun l => .reveal (reply l).2 :: l
/-- Signs by itself with the key that was shown. -/
noncomputable def after (M : Octets) (rnd : Bytes) : Ans → Prog (Cmd × X) Ans Forgery
  | .seen (.reveal sk :: _) => ((lift (Spec.sign false false sk M.nat rnd)).mapQ (·, x)).map fun l => (0, M, octets (reply l).1)
  | _ => Prog.fail
noncomputable def thief (M : Octets) (rnd : Bytes) : Prog (Cmd × X) Ans Forgery := .ask (.make, x) (after x M rnd)
/-- The specification, but each signing call replies σ. -/
noncomputable def mute (σ : Bytes) (_ : X) : Exec
  | .keygen, ins => Spec.exec .keygen ins
  | _, _ => .ret [.reply σ []]
/-- A key, then a call on M' or, with ext, on its μ. -/
noncomputable def once (ext : Bool) (M : Octets) (rnd : Seed) : Prog (Cmd × X) Ans Octets := .ask (.make, x) fun a =>
  ((lift (do hash .shake256 ((← hash .shake256 (said a) 64) ++ M.nat) 64)).mapQ (·, x)).bind fun μ =>
    .ask (.sign 0 false ext (if ext then octets μ else M) rnd, x) fun _ => .ret M
/-- The terms beside the advantages, for q queries, of which s in superposition, 2^10 keys and 2^64 signing calls. -/
def rest (q : Nat) : Rat := let c : Rat := all q (2 ^ 10) (2 ^ 64); c / 2 ^ 255 + c ^ 2 / 2 ^ 510
def restC (q s : Nat) : Rat := let c : Rat := all q (2 ^ 10) (2 ^ 64)
  2 * (c / 2 ^ 255 + c ^ 2 / 2 ^ 396 + c ^ 3 / 2 ^ 448) + 2 * (s : Rat) ^ 2 / 2 ^ 254
def restQ (q : Nat) : Rat := restC q q
/-- The bound of Answers. -/
def miss (q k n : Nat) : Rat := let c : Rat := all q k n; k * (1 / 2 ^ Params.keyBits + c / 2 ^ Params.callBits + c ^ 2 / 2 ^ 240)
end MlDsa.Signer.Test
