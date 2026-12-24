import Sponge.SignerStmt
/-! A broken signer over the permutation, and an adversary that always forges under its keys. -/
namespace MlDsa.Signer.Weak
open Skel Sponge Sig.Encode Problems

/-- The public key with t₁ = 0, and the signature with z = 0, no hints and c̃ cut from x. -/
def key : Bytes := Sig.Codec.pkEncode (.replicate 32 0) fun _ _ => 0
def forged (x : Bytes) : Bytes := sigEncode (sigC x) (fun _ _ => 0) fun _ _ => false
def ones : St := fun _ => 1
/-- Each call shows one value of π and replies with the key. -/
def runOn (key : Bytes) (π : St → St) : Exec := fun _ _ => .ret [.reveal (bytesOf (π ones)), .reply key []]
def run {X : Type} (π : St → St) (_ : X) : Exec := runOn key π

variable {X : Type} (x : X)
abbrev Moves (X : Type) := Prog ((Cmd × X) ⊕ PQ) (Ans ⊕ St)
def soak : Nat → St → Bytes → Moves X St
  | 0, s, _ => .ret s
  | n + 1, s, P => .ask (.inr (true, mix s (P.take 136))) fun | .inr t => soak n t (P.drop 136) | _ => Prog.fail
/-- 64 bytes of SHAKE256, by calls of the permutation. -/
def shake (M : Bytes) : Moves X Bytes :=
  (soak (M.length / 136 + 1) (fun _ => 0) (Keccak.pad 136 0x1F M)).map fun s => (bytesOf s).take 64
/-- Makes a key and stops unless the inverse takes the value shown back. After one command of each other kind it forges on the byte 1. -/
noncomputable def forgerOn (key w : Bytes) : AdvP X := .ask (.inl (.make, x)) fun
  | .inl (.seen (.reveal y :: _)) => .ask (.inr (false, mix (fun _ => 0) y)) fun s => open Classical in
    if s ≠ .inr ones then Prog.fail else
    .ask (.inl (.again 0, x)) fun _ => .ask (.inl (.expose 1, x)) fun _ => .ask (.inl (.sign 0 false false [0] fun _ => 0, x)) fun _ => do
      let μ ← shake ((← shake key) ++ [1])
      let c ← shake (μ ++ w)
      pure (0, [1], (forged c).map (.ofNat 256))
  | _ => Prog.fail
noncomputable def forger : AdvP X := forgerOn x key (w1Encode fun _ _ => 0)
/-- Asks the commands and calls of l in turn, tosses a coin b and puts out o b. -/
def line (l : List ((Cmd × X) ⊕ PQ)) (o : Bool → Forgery) : AdvP X :=
  l.foldr (fun c A => .ask c fun _ => A) (.coin (.unif [false, true]) fun b => .ret (o b))
end MlDsa.Signer.Weak
