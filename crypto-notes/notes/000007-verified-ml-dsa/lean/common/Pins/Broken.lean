import Sponge.WeakDef
/-! A broken signer, and an adversary that sends a list of commands and then forges. -/
namespace MlDsa.Signer
open Skel

/-- Each key is pk, and each signature is empty. -/
def broken (pk : Bytes) (_ : Unit) : Exec | .keygen, _ => .ret [.reply pk []] | .sign .., _ => .ret [.reply [] []]
/-- The commands l, then the output of forge as a signature on M under key g. -/
def sends (forge : Orc Octets) (g : Nat) (M : Octets) (l : List Cmd) : Prog (Cmd × Unit) Ans Forgery :=
  l.foldr (fun c k => .ask (c, ()) fun _ => k) (((lift forge).mapQ (·, ())).map fun σ => (g, M, σ))
/-- A signature on M under the key with t₁ = 0. -/
def forge (M : Octets) : Orc Octets := do
  let μ ← hash .shake256 ((← hash .shake256 Weak.key 64) ++ M.nat) 64
  let c ← hash .shake256 (μ ++ Sig.Encode.w1Encode fun _ _ => 0) 64
  pure ((Weak.forged c).map (.ofNat 256))
end MlDsa.Signer
