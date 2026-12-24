import Common.Hops.Gains
import Common.Laws
import Rime.Mldsa87.Proof.Forge
import Rime.Model.Protocol
/-! # ML-DSA-87: from a forgery on μ to key-only forgery under the standard's key

The simulation of signing ends with a forgery on a value μ under a uniform key. End.Renames turns it into a forgery on
a message. End.Keys moves from a uniform key to a key of a given law, and End.Hides makes the same move and also hides
the low part of the key from the forger. Each of these two steps starts from the uniform key and costs one term of
MLWE. -/
noncomputable section
namespace Rime.Mldsa87
open Classical Finset Shared.Games Common
/-- A key-only forger: given ρ, A and a vector t, it calls the hash and outputs a string and a decoded signature. -/
abbrev KeyOnly := (Key × Mat) × Vec 8 Fq → P (Bytes × Sig)
/-- The public key of ρ, A and the high part of t. -/
def keyOf (i : (Key × Mat) × Vec 8 Fq) : PK := ⟨i.1.1, i.1.2, high i.2⟩
/-- The hash as rename shows it. At an input μ ‖ w of 1,088 bytes it first computes the digest d of the message μ with the
empty context under tr, and then answers by the hash at d ‖ w. Other inputs pass unchanged. -/
def renamed (tr y : Bytes) : P Out :=
  if y.length = 1088 then do call (take 64 (← call (tr ++ format [] (y.take 64))) ++ y.drop 64) else call y
/-- It runs a forger on μ over the renamed hash, and outputs the message μ with the empty context and the same signature. -/
def rename (D : KeyOnly) : KeyOnly := fun i => do
  let tr := take 64 (← call (keyOf i).encode)
  let r ← (D i).via (renamed tr)
  pure (format [] r.1, r.2)
/-- Verify accepts the string and the signature under the key of i, with at most 75 hints. -/
def acceptedMsg (i : (Key × Mat) × Vec 8 Fq) (r : Bytes × Sig) : P Prop := do
  pure ((← verify call (keyOf i) r.1 r.2) ∧ #{k | r.2.h k} ≤ 75)
/-- The distinguisher of MLWE that draws ρ, runs the forger on f t for the challenge t, and accepts if Verify accepts. It
keeps the hash as an oracle of its own. -/
def judge (f : Vec 8 Fq → Vec 8 Fq) (D : KeyOnly) (x : Mat × Vec 8 Fq) : Closed Bool :=
  aside (fun _ => unif Out) <| Hop.lower do
    let rho ← sample (unif Key); let i := ((rho, x.1), f x.2)
    (decide ·) <$> (D i >>= acceptedMsg i)
/-- The vector 2^13 t₁, which is all that the standard's public key shows of t. -/
def shownHigh (t : Vec 8 Fq) : Vec 8 Fq := fun k => ((high t k).val * 2 ^ 13 : Fq)
/-- It draws a uniform vector with the high part of the given one, as an exact conditional law, and runs the forger on it. -/
def fillLow (D : KeyOnly) : KeyOnly := fun i => do D (i.1, ← sample (given (unif (Vec 8 Fq)) (high · = high i.2)))
namespace End
/-- A forgery on μ gives a forgery on a message under a uniform key, up to one step to a function of small range, with two
calls for a call and range 2^512. -/
def Renames : Prop := ∀ (D : KeyOnly) (v : Gains), v.Bounds (fun _ => true) D →
  forgeMu D ≤ forge (fun _ => unif _) (rename D) + v.factor 2 2 (2 ^ 512)
/-- A forgery under a uniform t gives one under t = A s₁ + s₂ for (s₁, s₂) drawn from χ, where the forger sees all of t,
or a distinguisher of MLWE at χ. -/
def Keys : Prop := ∀ (χ : PMF Pair) (D : KeyOnly),
  forge (fun _ => unif _) D ≤ forge (fun A => χ.map (image A)) D + mlweAt χ (judge id D)
/-- The same, where the forger under χ sees only 2^13 t₁ of t and draws a low part itself. At the key law of ML-DSA-87 the
first term is key-only forgery under the standard's public key. -/
def Hides : Prop := ∀ (χ : PMF Pair) (D : KeyOnly), forge (fun _ => unif _) D ≤
  forge (fun A => χ.map fun s => shownHigh (image A s)) (fillLow D) + mlweAt χ (judge shownHigh (fillLow D))
end End
end Rime.Mldsa87
