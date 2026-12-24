import Common.Hops.Gains
import Common.Laws
import Rime.Model.Protocol
import Rime.Proof.EndProblems
/-! # Rime: from forgery with an external μ to key-only forgery of ML-DSA-65

rename turns a forger with an external μ into a forger on a message. Keys and Hides pass from a uniform key to a key
of a given law, at one term of MLWE. In Keys the forger sees all of t, and in Hides the standard's public key alone. -/
open Common
noncomputable section
namespace Rime
open Classical Finset Shared.Games Common
/-- A key-only forger gets ρ, the matrix and a vector t, calls the hash, and returns a string and a signature. -/
abbrev KeyOnly := (Key × Mat) × Vec 6 Fq → P (Bytes × Sig)
/-- The public key with the high part of t. -/
def keyOf (i : (Key × Mat) × Vec 6 Fq) : PK := ⟨i.1.1, i.1.2, high i.2⟩
/-- The hash, where the first 64 bytes of an input of 832 bytes give way to the digest, under tr, of these bytes as a
message with an empty context. -/
def renamed (tr y : Bytes) : P Out :=
  if y.length = 832 then do call (take 64 (← call (tr ++ format [] (y.take 64))) ++ y.drop 64) else call y
/-- The forger on a message. It runs D on the renamed hash and hands in the μ of D as the message. -/
def rename (D : KeyOnly) : KeyOnly := fun i => do
  let tr := take 64 (← call (keyOf i).encode)
  let r ← (D i).via (renamed tr)
  pure (format [] r.1, r.2)
/-- The signature verifies and has at most 55 hints. -/
def accepted (i : (Key × Mat) × Vec 6 Fq) (r : Bytes × Sig) : P Prop := do
  pure ((← verify call (keyOf i) r.1 r.2) ∧ #{k | r.2.h k} ≤ 55)
/-- The distinguisher of MLWE that shows f t to the forger, keeps the hash as a private oracle, and says whether the
forgery is accepted. -/
def judge (f : Vec 6 Fq → Vec 6 Fq) (D : KeyOnly) (x : Mat × Vec 6 Fq) : Closed Bool :=
  aside (fun _ => unif Out) <| Hop.lower do
    let rho ← sample (unif Key); let i := ((rho, x.1), f x.2)
    (decide ·) <$> (D i >>= accepted i)
/-- The vector 2^13 t1, which is all that the standard's public key shows of t. -/
def shownHigh (t : Vec 6 Fq) : Vec 6 Fq := fun k => ((high t k).val * 2 ^ 13 : Fq)
/-- It draws a uniform vector with the given high part, and runs the forger on it. -/
def fillLow (D : KeyOnly) : KeyOnly := fun i => do D (i.1, ← sample (given (unif (Vec 6 Fq)) (high · = high i.2)))
namespace End
def Renames : Prop := ∀ (D : KeyOnly) (v : Gains), v.Bounds (fun _ => true) D →
  forgeMu D ≤ forge (fun _ => unif _) (rename D) + v.factor 2 2 (2 ^ 512)
def Keys : Prop := ∀ (χ : PMF Pair) (D : KeyOnly),
  forge (fun _ => unif _) D ≤ forge (fun A => χ.map (Common.image A)) D + mlweAt χ (judge id D)
def Hides : Prop := ∀ (χ : PMF Pair) (D : KeyOnly), forge (fun _ => unif _) D ≤
  forge (fun A => χ.map fun s => shownHigh (Common.image A s)) (fillLow D) + mlweAt χ (judge shownHigh (fillLow D))
end End
end Rime
