import Rime.Model.Protocol
/-! # Rime: the problems as the proof writes them

Rime.Statement.Problems gives the same advantages over Common.Hardness, and Rime.Proof.Bridges ties the two forms. -/
noncomputable section
namespace Rime
open Classical Function Shared.Games Common
/-- SelfTargetMSIS with FIPS 204's hash, called as Verify calls it. The solver gets a uniform matrix A and vector t, and
returns μ, w1 and z. It wins if μ has 64 bytes and, for the challenge c that the hash gives on μ and w1, both z and
523,776 w1 - (A z - c t) have infinity norm at most 724,481. -/
def selfTarget (B : Mat × Vec 6 Fq → P (Bytes × Vec 6 (ZMod 16) × Vec 5 Fq)) : ℝ := Pr do
  let (A, t) ← sample (unif (Mat × Vec 6 Fq)); let (mu, w1, z) ← B (A, t)
  let c := sampleInBall (← call (take 48 (← call (mu ++ w1Encode w1))))
  pure (mu.length = 64 ∧ size (centred z) ≤ 724481 ∧
    size (centred ((fun k => (523776 * (w1 k).val : Fq)) - (A.app z - scale c t))) ≤ 724481)
/-- A context and a message. -/
abbrev Signed := Bytes × Bytes
/-- A forger gets the public key and a signing oracle on a context, a message and rnd. -/
abbrev Forger (L : Scheme) := L.VK → Prog (Signed × Key) (fun _ => Option L.Sig) (Option (Signed × L.Sig))
/-- Forgery under one key of the identity scheme. The forger names the 32 bytes rnd of each signature, and a pair of
context and message counts as signed only if the signer returned a signature. This asks more than EUF-CMA of the
hedged signer. The bounds use it twice for each honest party. -/
def euf (L : Scheme) (B : Forger L) : ℝ := odds do
  let k := L.gen (← sample (unif Key))
  let r ← (B k.1).serve (fun x l => let s := L.sign k.2 x.1.1 x.1.2 x.2; pure (s, if s.isSome then x.1 :: l else l)) []
  pure (decide (∃ y ∈ r.1, L.verify k.1 y.1.1 y.1.2 y.2 ∧ y.1 ∉ r.2))
/-- IND-CCA for one key and one challenge. The distinguisher gets the key, a ciphertext, and the shared key or a uniform
one. Its oracle decapsulates all other ciphertexts. -/
def cca (K : Kem) (D : K.EK × K.CT × Key → Prog K.CT (fun _ => Option Key) Bool) : ℝ :=
  let game (real : Bool) := odds do
    let k := K.gen (← sample (unif Dig)); let c := K.enc k.1 (← sample (unif Key)); let u ← sample (unif Key)
    (D (k.1, c.1, if real then c.2 else u)).via fun y => pure (if y = c.1 then none else some (K.dec k.2 y))
  |game true - game false|
/-- A random function answers each use of F uniformly. -/
def Use.law : (u : Use) → PMF u.Ans
  | id .. | nonce _ | mask .. | sd _ | rnd _ | coins _ | piece _ | seeds _ | dither _ | tag .. => unif _
/-- F under a hidden uniform key against a random function, where the distinguisher asks for whole uses of F by classical
calls. -/
def prf (F : Prf) (D : Prog Use Use.Ans Bool) : ℝ :=
  |odds (do let K ← sample (unif Key); D.via fun u => pure (F.use K u)) - (lazy Use.law D (fun _ => none) true).toReal|
def streams (F : Prf) (D : Prog Unit (fun _ => Strings) Bool) : ℝ :=
  |odds (D.via fun _ => (fun x : Key × Dig => F.use x.1 (.nonce x.2)) <$> sample (unif _)) - odds (D.via fun _ => sample (unif _))|
end Rime
