import Signer.Spec
/-! The algorithms of FIPS 204, showing more: t₀, and in each attempt c~, w1, the places where z and LowBits fail their tests, and z and h
once both tests pass on all rows and the test on the hint, whose result is shown, passes too. -/
namespace MlDsa.Signer.Leaky
open Skel Classical Spec
open Problems (Mat polysQ)
open Sig.Polys (toq matVec)

noncomputable def keygen (ξ : Bytes) : Orc Events := (Spec.keygen ξ).map fun l => .reveal ((reply l).2.drop 896) :: l
def bits (l : List Bool) : Ev := .reveal (l.map (·.toNat))
def shows (p : Pass) (w1 : Bytes) (fz fr : List Bool) : Events :=
  [.reveal p.ct, .reveal w1, bits fz, bits fr] ++ if p.okZ && p.okR then Pass.bit p.okH :: if p.okH then p.rest else [] else []
noncomputable def pass (A : Mat) (s t₀ : Nat → Int) (μ ρ : Bytes) (κ : Nat) : Orc (Pass × Events) := do
  let y ← mask ρ κ
  let w := matVec A (polysQ y)
  let ct ← hash .shake256 (μ ++ high w) 32
  let b ← Fips.sampleInBall ct
  let c := toq (.ofCoeffs b.1)
  let z := cent fun l => polysQ y l + c * polysQ s l
  let r := fun i => w i - c * polysQ s (4 + i)
  let ct₀ := fun i => c * polysQ t₀ i
  let p : Pass := ⟨ct, decide (256 ≤ b.2), !(failZ 0 z).or, !(failR r).or, decide (hintOk ct₀ r), z, hint ct₀ r⟩
  pure (p, shows p (high w) (failZ 0 z) (failR r))
def events (l : List (Pass × Events)) : Events := l.flatMap (·.2) ++ [.reply (l.getLast?.elim [] (·.1.sig)) []]
noncomputable def signMu (sk μ rnd : Bytes) : Orc Events := do
  let A ← Fips.expandA (sk.take 32)
  if Short A then return [.reply [] []]
  let ρ ← hash .shake256 ((sk.drop 32).take 32 ++ rnd ++ μ) 64
  let l ← upTo (·.1.stops) (pass (Fips.matrix A) (unpacked 3 2 sk 128) (unpacked 13 4096 sk 896) μ ρ) 1024 0
  return events l
noncomputable def sign (ext : Bool) (sk M rnd : Bytes) : Orc Events :=
  if ext then if M.length = 64 then signMu sk M rnd else pure [.reply [] []]
  else do signMu sk (← hash .shake256 ((sk.drop 64).take 64 ++ M) 64) rnd
noncomputable def exec : Exec
  | .keygen, [_, _, _, ξ] => keygen ξ
  | .sign _ ext, [_, M, sk, rnd] => sign ext sk M rnd
  | _, _ => pure []
end MlDsa.Signer.Leaky
