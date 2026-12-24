import Mathlib.Probability.ProductMeasure
import Common.Hardness
import Fips204.Statement.Model
/-!
# The standard's own key generation and hedged signer

The security games of these notes (Common.Stock) draw the key and each nonce of ML-DSA-65 uniformly, as the published
proofs do. FIPS 204 instead derives the seed of the matrix, the key and a signing seed K from 32 bytes xi with the hash H,
and the nonces of a call from rho'' = H(K, rnd, mu) with 32 fresh bytes rnd (the hedged signer, the standard's default). The
claim Derived says that a forger against the signer on uniform draws gives a forger against the standard's own algorithms,
and DerivedBack says the converse, each with the loss that the definition loss names.

The scope is narrower than the standard as written. The standard's algorithms are Sign_internal and Verify_internal on
messages M' of whole bytes, with the loops of SampleInBall, RejBoundedPoly and the signer bounded by b as Appendix C allows;
the steps to Algorithms 2 to 5 (contexts, and HashML-DSA, which needs collision resistance of the pre-hash) and to unbounded
loops are not taken here. H is a random function whose answers have 1,024 bytes, and forgers are classical programs whose
calls are counted; Fips204.DerivedQuantum states the same for quantum forgers, for whom the search for a secret point costs
a term of 2 √(d q / 2^256) in root form, for q calls in d layers. G, which ExpandA reads, is any
fixed function, such as SHAKE128 itself, and that ExpandA rarely passes its bound under G is an assumption on G
(matrixFails). The public key may show t0 too (full), as the published proofs allow. The games live in world G b; a bound
stated in World.rom with this matrix carries over to world G b by a forger that draws the tail itself
(Common.Ladder.SideOracles has this step for any program; no claim states it for the forgery games on this matrix); the further step from a bound for each
World.plain H E to World.rom, a mean over H, is not proved
here. Deterministic signing, a flawed generator of xi or rnd, and an external mu are not covered. Both claims are proved
(Fips204.Main.derived and derivedBack).
-/
noncomputable section
namespace Fips204
open Common MeasureTheory

/-- An answer of H: 1,024 bytes. -/
abbrev Long := Fin 1024 → Fin 256
/-- The functions of the standard when H reads the table T and G is fixed. -/
def xofOf (T : Bytes → Long) (G : Bytes → ℕ → Fin 256) : Xof := ⟨fun x i => if h : i < 1024 then T x ⟨i, h⟩ else 0, G⟩
/-- ExpandA of ML-DSA-65 under G at rho, out of the transform, or 0 where the bound is passed. -/
def matrixOf (G : Bytes → ℕ → Fin 256) (b : Bound) (rho : Rho) : Mat :=
  ((expandA ml65 ⟨fun _ _ => 0, G⟩ b (List.ofFn rho)).map toMat).getD 0
/-- The seed and the matrix: rho uniform, and A its ExpandA under G. -/
def matrixLaw (G : Bytes → ℕ → Fin 256) (b : Bound) : PMF (Rho × Mat) := (fun rho => (rho, matrixOf G b rho)) <$> unif Rho
/-- The last 768 bytes of an answer of H, which the ideal signer never reads. -/
abbrev Tail := Fin 768 → Fin 256
/-- The world of the ideal games beside the standard. H is a random oracle that answers with 256 bytes, a second random oracle
gives the other 768 bytes of each answer, and the matrix is ExpandA of a uniform seed. -/
def world (G : Bytes → ℕ → Fin 256) (b : Bound) : World :=
  { World.romWith (fun _ : Bytes => unif Tail) with matrix := sample (matrixLaw G b) }

/-- ML-DSA-65 as the standard computes it with H := T: KeyGen_internal (Algorithm 6) on a uniform seed xi, the hedged
Sign_internal (Algorithm 7) with 32 uniform bytes rnd at each call, and Verify_internal (Algorithm 8). If a bound is
passed, KeyGen gives empty keys, under which nothing verifies. If full holds, the public key shows t0 too. -/
def standard (full : Bool) (G : Bytes → ℕ → Fin 256) (b : Bound) (T : Bytes → Long) : SigScheme Bytes (fun _ => Long) where
  PK := Bytes × Vector R 6
  SK := Bytes
  Sig := Bytes
  keygen := do
    let xi ← sample (unif (Fin 32 → Fin 256))
    let k := (keyGenInternal ml65 (xofOf T G) b (List.ofFn xi)).getD ([], [])
    pure ((k.1, if full then (skDecode ml65 k.2).t0 else Vector.replicate 6 (Vector.replicate 256 0)), k.2)
  sign sk M := do
    let rnd ← sample (unif (Fin 32 → Fin 256))
    pure (signInternal ml65 (xofOf T G) b sk M (List.ofFn rnd))
  verify pk M s := pure (verifyInternal ml65 (xofOf T G) b pk.1 M s = some true)

/-- A forger against the standard: it calls H, and asks for signatures on messages M'. -/
abbrev RealForger := Bytes × Vector R 6 → Prog (Bytes ⊕ Bytes) (Two (fun _ => Long) fun _ => Option Bytes) (Bytes × Bytes)
/-- The uniform distribution on tables of H. -/
def tables : Measure (Bytes → Long) := Measure.infinitePi fun _ => (PMF.uniformOfFintype Long).toMeasure
/-- The chance of a forgery against the standard, existential or strong, when H is a uniformly random function. -/
def realChance (strong full : Bool) (G : Bytes → ℕ → Fin 256) (b : Bound) (B : RealForger) : ℝ :=
  (∫⁻ T, ENNReal.ofReal (if strong then (standard full G b T).suf (Env.fixed T) B
    else (standard full G b T).euf (Env.fixed T) B) ∂tables).toReal

/-! ## The reduction -/

/-- A vector of the games as a vector of the standard. -/
def ofVec {n : ℕ} {α : Type} (v : Vec n α) : Vector (Vector α 256) n :=
  Vector.ofFn fun i => Vector.ofFn fun k => v (finProdFinEquiv (i, k))
/-- A signature of the standard, decoded for the games. A string of another length, or one whose hint does not decode,
becomes a signature with an empty c~, which no verifier of the games accepts. -/
def decodeSig (s : Bytes) : Sig :=
  match sigDecode ml65 s with
  | (ct, z, some h) => if s.length = ml65.sigLen then ⟨ct, Common.modq (toVec z), toVec h⟩ else ⟨[], 0, fun _ => false⟩
  | (_, _, none) => ⟨[], 0, fun _ => false⟩
/-- A signature of the games, encoded by the standard. -/
def encodeSig (s : Sig) : Bytes := sigEncode ml65 s.ct (ofVec (centred s.z)) (ofVec s.h)
/-- The key of the games that a public key of the standard stands for: the seed, its matrix, and t1 2^d plus t0. -/
def keyOf (G : Bytes → ℕ → Fin 256) (b : Bound) (pk : Bytes × Vector R 6) : (Rho × Mat) × Vec 6 Fq :=
  let rho : Rho := fun i => pk.1.getD i 0
  ((rho, matrixOf G b rho), fun i => ((toVec (pkDecode ml65 pk.1).2 i * 8192 + toVec pk.2 i : ℤ) : Fq))
/-- The forger against the standard that runs a forger B of the ideal game once. It answers B's calls of H and of the
second oracle with the first 256 and the last 768 bytes of its own, passes signing requests on and decodes the answers, and
encodes B's forgery. -/
def toReal (full : Bool) (L : ℕ) (G : Bytes → ℕ → Fin 256) (b : Bound) (B : ((world G b).mldsa full Stock.key L 55).Forger (Bytes × Sig)) :
    RealForger := fun pk =>
  (fun r => (r.1, encodeSig r.2)) <$> (B (keyOf G b pk)).via fun
    | .inl (.inl y) => (fun o i => o (Fin.castLE (by decide) i) : Long → Out) <$> call (Sum.inl y)
    | .inl (.inr y) => (fun o i => o (Fin.natAdd 256 i) : Long → Tail) <$> call (Sum.inl y)
    | .inr m => Option.map decodeSig <$> call (Sum.inr m)
/-- A public key of the standard, and t0 if full holds, for the key of the games. -/
def pkOf (full : Bool) (k : (Rho × Mat) × Vec 6 Fq) : Bytes × Vector R 6 :=
  (pkEncode ml65 (List.ofFn k.1.1) (ofVec fun i => ((high k.2 i).val : ℤ)),
    if full then ofVec (low k.2) else Vector.replicate 6 (Vector.replicate 256 0))
/-- The forger of the ideal game that runs a forger B' against the standard once. It answers B''s calls of H with the 256
bytes of H and the 768 bytes of the second oracle, passes signing requests on and encodes the answers, and decodes B''s
forgery. -/
def toIdeal (full : Bool) (L : ℕ) (G : Bytes → ℕ → Fin 256) (b : Bound) (B' : RealForger) : ((world G b).mldsa full Stock.key L 55).Forger (Bytes × Sig) := fun k =>
  (fun r => (r.1, decodeSig r.2)) <$> (B' (pkOf full k)).via fun
    | .inl y => (fun (o : Out) (t : Tail) => (Fin.append o t : Long)) <$> call (Sum.inl (Sum.inl y)) <*> call (Sum.inl (Sum.inr y))
    | .inr m => Option.map encodeSig <$> call (Sum.inr m)

/-! ## The loss -/

/-- The chance that ExpandA passes its bound at a uniform seed, under G. -/
def matrixFails (G : Bytes → ℕ → Fin 256) (b : Bound) : ℝ :=
  ((unif Rho).toOuterMeasure {rho | expandA ml65 ⟨fun _ _ => 0, G⟩ b (List.ofFn rho) = none}).toReal
/-- The chance that ExpandS passes its bound when H is a random function. ExpandS reads H at rho' and the two bytes of
r < 11 alone, so eleven uniform answers suffice. -/
def keyFails (b : Bound) : ℝ :=
  ((unif (Fin 11 → Long)).toOuterMeasure {T | expandS ml65
    ⟨fun x i => if h : i < 1024 then T (Fin.ofNat 11 (x.getD 64 0).val) ⟨i, h⟩ else 0, fun _ _ => 0⟩
    b (List.replicate 64 0) = none}).toReal
/-- The chance that SampleInBall runs out of the bytes of one uniform answer of H, under the bound b. -/
def ballFails (b : Bound) : ℝ :=
  ((unif Long).toOuterMeasure {o | sampleInBall ml65
    ⟨fun _ i => if h : i < 1024 then o ⟨i, h⟩ else 0, fun _ _ => 0⟩ b [] = none}).toReal
/-- The loss for a forger with at most qH calls of H (of both oracles, in the ideal games) and qS requests, and a signer of
at most L passes. The terms pay for: a bound passed in ExpandA (an assumption on G) or ExpandS; a repeated rnd or rho'' among
the requests, or a rho'' equal to rho' (qS^2/2^256 covers these); SampleInBall running out at a point that the signer, the
verifier or the forger reads (qS L + qH + 1); and a call of H at a point that holds a secret, the seed, K, rho' or some rho'',
by the forger or by the signer's and verifier's own calls at tr ‖ M' (qH + qS + 1). -/
def loss (G : Bytes → ℕ → Fin 256) (b : Bound) (qH qS L : ℕ) : ℝ :=
  matrixFails G b + keyFails b + qS ^ 2 / 2 ^ 256 + (qS * L + qH + 1) * ballFails b +
    (qH + qS + 1) * (2 / 2 ^ 256 + (11 + qS) / 2 ^ 512)

/-- **Derived values.** Let SampleInBall read at most 256 bytes, RejBoundedPoly at most 1,024 (the length of an answer), and
the signer make L = b.tries ≤ 13,107 passes, so that its two-byte counter never repeats. A forger of the ideal game with at
most qH calls of H and qS requests gives a forger of the standard, existential or strong, whose success is at least the ideal
one less the loss. The forger of the standard makes as many calls as the ideal one. -/
def Derived : Prop := ∀ (strong full : Bool) (G : Bytes → ℕ → Fin 256) (b : Bound) (qH qS : ℕ)
  (B : ((world G b).mldsa full Stock.key b.tries 55).Forger (Bytes × Sig)),
  b.ball ≤ 256 → b.bounded ≤ 1024 → b.tries ≤ 13107 → (∀ k, (B k).Calls (·.isLeft) qH ∧ (B k).Calls (·.isRight) qS) →
  ((if strong then (world G b).suf65 full b.tries B else (world G b).euf65 full b.tries B) ≤
    realChance strong full G b (toReal full b.tries G b B) + loss G b qH qS b.tries) ∧
  ∀ k, (toReal full b.tries G b B k).Calls (·.isLeft) qH ∧ (toReal full b.tries G b B k).Calls (·.isRight) qS
/-- **Derived values, read the other way.** A forger of the standard with at most qH calls of H and qS requests gives a
forger of the ideal game whose success is at least its own less the loss, under the same premises. With Derived, the
standard with bounded loops and the signer on uniform draws are equally hard to forge, up to the loss. The ideal forger
makes two calls (H and the tail) for each call of H, and as many requests. -/
def DerivedBack : Prop := ∀ (strong full : Bool) (G : Bytes → ℕ → Fin 256) (b : Bound) (qH qS : ℕ) (B' : RealForger),
  b.ball ≤ 256 → b.bounded ≤ 1024 → b.tries ≤ 13107 → (∀ k, (B' k).Calls (·.isLeft) qH ∧ (B' k).Calls (·.isRight) qS) →
  (realChance strong full G b B' ≤ (if strong then (world G b).suf65 full b.tries (toIdeal full b.tries G b B')
    else (world G b).euf65 full b.tries (toIdeal full b.tries G b B')) + loss G b qH qS b.tries) ∧
  ∀ k, (toIdeal full b.tries G b B' k).Calls (·.isLeft) (2 * qH) ∧ (toIdeal full b.tries G b B' k).Calls (·.isRight) qS

/-- **The loss is small.** At the least bounds of Appendix C (and L = 814 passes), for at most 2^128 calls of H and 2^64
requests, the loss is at most the chance that ExpandA passes its bound under G, plus 2^-126. For a random G that chance is
at most 30 times the rate of RejNTTPoly, under 2^-251 (Fips204.Rare). -/
def LossSize : Prop := ∀ (G : Bytes → ℕ → Fin 256) (qH qS : ℕ), qH ≤ 2 ^ 128 → qS ≤ 2 ^ 64 →
  loss G Bound.least qH qS Bound.least.tries ≤ matrixFails G Bound.least + 1 / 2 ^ 126

end Fips204
