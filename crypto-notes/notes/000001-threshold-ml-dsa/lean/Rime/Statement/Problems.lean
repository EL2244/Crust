import Common.Hardness
import Common.Hops.Game
import Common.Ladder.Statement.Forgery
import Rime.Proof.Problems
import Rime.Statement.Identity
/-! # Rime: the problems

Each term of the bound is the advantage of one named program against one problem. The lattice problems and ML-DSA-65's
key-only game are those of Common.Hardness, in the random oracle model. A program of the proof that calls no oracle is
read as a program in that world that makes no call. -/
noncomputable section
namespace Rime
open Classical Finset Function Common


/-- A program of the proof with no calls, as a program in a world. -/
def noCalls {W : Common.World} (p : Closed Bool) : W.Prog Prop := (fun b => b = true) <$> p.via fun e => e.elim

/-- **MLWE** at the law χ of one piece of the key: tell A s₁ + s₂ from a uniform vector, for a uniform matrix A and
(s₁, s₂) drawn from χ. For the stock rows χ is ML-DSA-65's key law, coefficients uniform on [-4, 4], and this is
ML-DSA-65's own instance (Common.World.mlwe65). For the Gaussian rows χ is a discrete Gaussian of variance 54 to 64 on s₁
and 2.15 to 2.34 on s₂. This is an instance of its own, with no known reduction from ML-DSA-65's. -/
def mlweAdv (χ : PMF Pair) (D : Mat × Vec 6 Fq → Closed Bool) : ℝ :=
  |Common.World.rom.mlwe χ fun a t => noCalls (D (a.2, t))|

/-- **SelfTargetMSIS** of ML-DSA-65 at its own bound (Common.World.stmsis65), for a solver that reads the matrix and
the target. The bound is 724,481, and the hash is called twice, as Verify calls it. -/
def stmsisAdv (B : Mat × Vec 6 Fq → Prog Bytes (fun _ => Out) (Bytes × Vec 6 (ZMod 16) × Vec 5 Fq)) : ℝ :=
  Common.World.rom.stmsis65 fun a t => B (a.2, t)

/-- **Key-only forgery of stock ML-DSA-65**: UF-NMA under the standard's public key, which shows t₁ alone. As in
Common.Hardness, A is uniform and apart from ρ, and the key is an ideal draw. The forger D
reads all of t, so it is run on t₁ with a low part drawn at random. -/
def nmaAdv (D : Ladder.KeyOnly Common.World.rom) : ℝ := Common.World.rom.nma65 false (Ladder.withRefill D)

/-- ML-DSA-65's own MLWE, for the distinguisher that runs the same forger and the verifier on the challenge. It moves a
uniform key to a stock key. -/
def stockMlweAdv (D : Ladder.KeyOnly Common.World.rom) : ℝ :=
  |Common.World.rom.mlwe65 (Ladder.toMlwe Common.World.rom false 55 (Ladder.withRefill D))|

/-- **EUF-CMA of the identity scheme** (hedged ML-DSA-87 in the specification), for one key. The signer draws the 32 bytes
rnd of each signature, a message holds its context as FIPS 204 formats it, and it counts as signed once it is handed
to the signer (Identity.scheme of Rime/Statement/Identity.lean). -/
def identityAdv (L : Scheme) (B : (Identity.scheme L).Forger (Bytes × L.Sig)) : ℝ := (Identity.scheme L).euf Env.closed B

/-- Forgery of an identity key in a game that asks more of the scheme. The forger names rnd, and a message counts as
signed only if the signer returned a signature. -/
def namedRndAdv (L : Scheme) (B : Forger L) : ℝ := Rime.euf L B

/-- ML-KEM-1024 as a key encapsulation mechanism with no oracle: keys from a uniform 64-byte seed, and encapsulation on
32 uniform bytes, as FIPS 203's internal functions take them. -/
def mlkem (K : Rime.Kem) : Common.Kem Empty (fun _ => Unit) Key where
  EK := K.EK
  DK := K.DK
  CT := K.CT
  keygen := do pure (K.gen (← sample (unif Dig)))
  encaps ek := do pure (K.enc ek (← sample (unif Key)))
  decaps dk c := pure (K.dec dk c)

/-- **IND-CCA of ML-KEM-1024**, for one key, one challenge and decapsulation of other ciphertexts. The solver for key
generation decapsulates up to 2 (N - 1) times (CallCounts of Rime/Statement/Further.lean). -/
def ccaAdv (K : Rime.Kem) (D : K.EK × K.CT × Key → Prog K.CT (fun _ => Option Key) Bool) : ℝ :=
  |(mlkem K).cca Env.closed fun x => (fun b => b = true) <$> (D x).via fun c => call (Sum.inr c)|

/-- The blocks of F that one use reads, as calls of F at (purpose, counter, label). No two uses read one byte of a
block. -/
def blocks : (u : Use) → Prog (Empty ⊕ (ℕ × ℕ × Dig)) (Two (fun _ => Unit) fun _ => Block) u.Ans
  | .id c lab => (fun b => b.cut 0 64) <$> call (Sum.inr (1, c, lab))
  | .nonce lab => each 320 fun i => call (Sum.inr (2, i.val, lab))
  | .mask m lab => each 99 fun i => call (Sum.inr (3, 256 * m + i.val, lab))
  | .sd lab => (fun b => b.cut 0 48) <$> call (Sum.inr (4, 2, lab))
  | .rnd lab => (fun b => b.cut 0 32) <$> call (Sum.inr (4, 3, lab))
  | .coins lab => each 160 fun i => (fun b => b.cut 0 8) <$> call (Sum.inr (5, i.val, lab))
  | .piece lab => each 320 fun i => call (Sum.inr (7, i.val, lab))
  | .seeds lab => each 160 fun i => (fun b => (b.cut 0 48, b.cut 48 48)) <$> call (Sum.inr (8, i.val, lab))
  | .dither lab => each 320 fun i => call (Sum.inr (9, i.val, lab))
  | .tag c lab => (fun b => b.cut (if c = 2 then 48 else if c = 3 then 32 else 0) 80) <$> call (Sum.inr (4, c, lab))

/-- **F as a PRF**: tell F under one uniform 32-byte key, on (purpose, counter, label), from a random function to
136-byte blocks. In the specification F is KMACXOF256. -/
def prfAdv (F : Prf) (D : Prog Use Use.Ans Bool) : ℝ :=
  |Common.prf Env.closed (fun K (x : ℕ × ℕ × Dig) => pure (F K x.1 x.2.1 x.2.2)) ((fun b => b = true) <$> D.via blocks)|
end Rime
