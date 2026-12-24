import Common.Seeded
import Fips204.Statement.Derived
/-!
# The standard's derived values under fixed hash functions

Fips204.Derived treats H as a random oracle. Here H and G are fixed functions, such as SHAKE256 and SHAKE128, which a forger
computes itself. The standard derives its secrets by four uses of H, and each is a pseudorandomness problem:

1. the expansion H(xi ‖ 6 ‖ 5) of the seed into rho, rho' and K, as a generator on 32 uniform bytes;
2. ExpandS, as a generator on rho' whose output should look like a uniform short key;
3. rho'' = H(K ‖ rnd ‖ mu), as a function keyed by K;
4. ExpandMask, as a generator on rho'' whose output should look like uniform nonces, once for each request.

The claims bound the gap between the standard's game and the game on uniform draws in World.plain. The terms are the
advantages of written-out distinguishers against these problems, qS^2/2^256 for a value rnd ‖ mu that repeats among qS
requests, the chance over rho that ExpandA under G does not end within its bound, and the success of a program that searches
for an input on which SampleInBall does not end within its bound. For fixed H and G each term is an assumption on the written
program alone: programs with an answer built in exist, but nobody knows one. The claims do not make the ideal game under a
fixed H hard. They carry a bound from one game to the other.

Each program runs the forger once. At each request it prepares the nonces and commitment hashes of all L = b.tries passes,
so it does up to L times the work of one pass, where the standard's signer stops at the first pass that is accepted. The
distinguishers compute H themselves at the public inputs.

The scope is that of Derived: Sign_internal and Verify_internal on messages of whole bytes, loops bounded by b, and classical
programs. The claims hold for each L, but problem 4 is an assumption only for L ≤ 13,107, since ExpandMask's two-byte
counter repeats after that.
-/
noncomputable section
namespace Fips204.Fixed
open Common
variable (X : Xof) (b : Bound) (strong full : Bool) {Q : Type} {V : Q → Type}

/-! ## The two games -/

/-- ML-DSA-65 as the standard computes it on the functions X: KeyGen_internal on a uniform seed, the hedged Sign_internal
with 32 uniform bytes rnd at each call, and Verify_internal. If a bound is passed, KeyGen gives empty keys, under which
nothing verifies. If full holds, the public key shows t0 too. -/
def standardAt : SigScheme Empty fun _ => Unit where
  PK := Bytes × Vector R 6
  SK := Bytes
  Sig := Bytes
  keygen := do
    let xi ← sample (unif (Fin 32 → Fin 256))
    let k := (keyGenInternal ml65 X b (List.ofFn xi)).getD ([], [])
    pure ((k.1, if full then (skDecode ml65 k.2).t0 else Vector.replicate 6 (Vector.replicate 256 0)), k.2)
  sign sk M := do
    let rnd ← sample (unif (Fin 32 → Fin 256))
    pure (signInternal ml65 X b sk M (List.ofFn rnd))
  verify pk M s := pure (verifyInternal ml65 X b pk.1 M s = some true)
/-- A forger against the standard. Its only calls are requests for signatures. -/
abbrev Forger := Bytes × Vector R 6 → Prog (Empty ⊕ Bytes) (Two (fun _ => Unit) fun _ => Option Bytes) (Bytes × Bytes)
/-- The chance of an existential or strong forgery against the standard. -/
def chance (B : Forger) : ℝ := if strong then (standardAt X b full).suf .closed B else (standardAt X b full).euf .closed B

/-- The world of the ideal games: the first 256 bytes of H, and ExpandA under G at a uniform seed. -/
abbrev plain : World := World.plain X.out (matrixOf X.G b)
abbrev IdealForger := (Rho × Mat) × Vec 6 Fq → Prog (Empty ⊕ Bytes) (Two (fun _ => Unit) fun _ => Option Sig) (Bytes × Sig)
/-- The chance of a forgery against the signer on uniform draws, with as many passes as the standard's. -/
def ideal (B : IdealForger) : ℝ := if strong then (plain X b).suf65 full b.tries B else (plain X b).euf65 full b.tries B

/-- Runs an ideal forger against the standard: it decodes the key and the signer's answers, and encodes the forgery. -/
def toReal (B : IdealForger) : Forger := fun pk =>
  (fun r => (r.1, encodeSig r.2)) <$> (B (keyOf X.G b pk)).via fun
    | .inl e => e.elim
    | .inr m => Option.map decodeSig <$> call (Sum.inr m)
/-- Runs a forger of the standard in the ideal game: it encodes the key and the answers, and decodes the forgery. -/
def toIdeal (B : Forger) : IdealForger := fun k =>
  (fun r => (r.1, decodeSig r.2)) <$> (B (pkOf full k)).via fun
    | .inl e => e.elim
    | .inr m => Option.map encodeSig <$> call (Sum.inr m)

/-! ## The standard's game with its secrets given -/

section Signer
variable (A : Vector (Vector Rq 5) 6) (s1 : Vector R 5) (s2 t0 : Vector R 6) (mu : Bytes)
/-- The commitment hash c~ of the nonce y (lines 12 to 15 of Algorithm 7). -/
def commitment (y : Vector R 5) : Bytes :=
  X.h (mu ++ w1Encode ml65 (((matrixVectorNTT A ((modq y).map ntt)).map intt).map (·.map (highBits ml65)))) 48
/-- One pass of Algorithm 7 on the nonce y: none if SampleInBall runs out, and some none if the pass is rejected. -/
def pass (y : Vector R 5) : Option (Option Bytes) := do
  let ct := commitment X A mu y
  let c := ntt (toRq (← sampleInBall ml65 X b ct))
  let times {n : ℕ} (v : Vector R n) := (scalarVectorNTT c ((modq v).map ntt)).map intt
  let z := add (modq y) (times s1)
  let r := sub ((matrixVectorNTT A ((modq y).map ntt)).map intt) (times s2)
  if norm (centre z) ≥ ml65.gamma1 - ml65.beta ∨ norm (r.map (·.map (lowBits ml65))) ≥ ml65.gamma2 - ml65.beta then return none
  let h := Vector.zipWith (Vector.zipWith (makeHint ml65)) (neg (times t0)) (add r (times t0))
  if norm (centre (times t0)) ≥ ml65.gamma2 ∨ weight h > ml65.omega then return none
  return some (sigEncode ml65 ct (centre z) h)
/-- The loop of Algorithm 7 on a list of nonces. -/
def passes : List (Vector R 5) → Option Bytes
  | [] => none
  | y :: ys => (pass X b A s1 s2 t0 mu y).bind fun r => r.elim (passes ys) some
end Signer

/-- A source of nonces. It gets the number of the request and the string rnd ‖ mu, and gives the nonces of all passes. -/
abbrev Source (V : Q → Type) := ℕ → Bytes → Prog Q V (List (Vector R 5))
/-- The signing oracle. It keeps the log, and the commitment hashes of all the nonces that it was given. -/
def signer (src : Source V) (A : Vector (Vector Rq 5) 6) (s1 : Vector R 5) (s2 t0 : Vector R 6) (tr : Bytes) :
    (x : Empty ⊕ Bytes) → List (Bytes × Option Bytes) × List Bytes →
      Prog Q V (Two (fun _ => Unit) (fun _ => Option Bytes) x × List (Bytes × Option Bytes) × List Bytes)
  | .inl e, _ => e.elim
  | .inr M, (log, points) => do
    let mu := X.h (tr ++ M) 64
    let rnd ← sample (unif (Fin 32 → Fin 256))
    let ys ← src log.length (List.ofFn rnd ++ mu)
    let sig := passes X b A s1 s2 t0 mu ys
    pure (sig, (M, sig) :: log, ys.map (commitment X A mu) ++ points)
/-- The game from the seed rho of the matrix, the value s in the place of ExpandS, and a source of nonces. It returns whether
the forger won, and the inputs of SampleInBall: the commitment hashes of the nonces and of the forgery. -/
def play (B : Forger) (src : Source V) (rho : Bytes) (s : Option (Vector R 5 × Vector R 6)) : Prog Q V (Prop × List Bytes) :=
  match expandA ml65 X b rho, s with
  | some A, some (s1, s2) => do
    let t := add ((matrixVectorNTT A ((modq s1).map ntt)).map intt) (modq s2)
    let pk := pkEncode ml65 rho (t.map (·.map fun r => (power2Round r).1))
    let t0 := t.map (·.map fun r => (power2Round r).2)
    let ((m, sig), log, points) ← (B (pk, if full then t0 else Vector.replicate 6 (Vector.replicate 256 0))).serve
      (signer X b src A s1 s2 t0 (X.h pk 64)) ([], [])
    pure (verifyInternal ml65 X b pk m sig = some true ∧ if strong then (m, some sig) ∉ log else m ∉ log.map Prod.fst,
      (sigDecode ml65 sig).1 :: points)
  | _, _ => pure (False, [])

/-! ## The four problems -/

/-- ExpandMask at rho'' for all passes. -/
def masks (rho'' : Bytes) : List (Vector R 5) := (List.range b.tries).map fun i => expandMask ml65 X rho'' (5 * i)
/-- Uniform nonces on (-gamma1, gamma1] for all passes, and a uniform key on [-4, 4]. -/
def uniformMasks : PMF (List (Vector R 5)) :=
  (fun ys => List.ofFn fun i => ofVec (ys i)) <$> each b.tries fun _ => boxInt 5 (-524287) 1048575
def uniformKey : PMF (Option (Vector R 5 × Vector R 6)) := (fun s => some (ofVec s.1, ofVec s.2)) <$> Stock.key
/-- The standard's source under the signing seed K. -/
def derived (K : Bytes) : Source V := fun _ x => pure (masks X b (X.h (K ++ x) 64))
variable (B : Forger)
/-- The game on a uniform rho and a uniform key. -/
def onUniformKey (src : Source V) : Prog Q V (Prop × List Bytes) := do
  let rho ← sample (unif Rho)
  play X b strong full B src (List.ofFn rho) (← sample uniformKey)
abbrev Closed := Prog Empty fun _ => Unit

/-- Problem 1: the challenge is rho ‖ rho' ‖ K. -/
def seedD (x : Fin 128 → Fin 256) : Closed Prop :=
  let x := List.ofFn x
  Prod.fst <$> play X b strong full B (derived X b (part x 96 32)) (part x 0 32) (expandS ml65 X b (part x 32 64))
/-- Problem 2: rho and K are uniform, and the challenge is the key. -/
def keyD (s : Option (Vector R 5 × Vector R 6)) : Closed Prop := do
  let rho ← sample (unif Rho); let K ← sample (unif (Fin 32 → Fin 256))
  Prod.fst <$> play X b strong full B (derived X b (List.ofFn K)) (List.ofFn rho) s
/-- Problem 3: rho'' is the answer of the challenge oracle at rnd ‖ mu. -/
def nonceD : Prog (Empty ⊕ Bytes) (Two (fun _ => Unit) fun _ => Dig) Prop :=
  Prod.fst <$> onUniformKey X b strong full B fun _ x => (fun r : Dig => masks X b (List.ofFn r)) <$> call (Sum.inr x)
/-- Problem 4 at request j: earlier requests get uniform nonces, request j gets the challenge, and later ones get ExpandMask
at a uniform rho''. -/
def maskD (j : ℕ) (ys : List (Vector R 5)) : Closed Prop :=
  Prod.fst <$> onUniformKey X b strong full B fun i _ => if i < j then sample (uniformMasks b) else if i = j then pure ys
    else (fun r : Dig => masks X b (List.ofFn r)) <$> sample (unif Dig)
/-- The sum of the advantages, for a forger with at most qS requests. Each is signed: the chance of the answer true on the
derived value less that on the uniform one. Dig is the type of 64 bytes. -/
def advantage (qS : ℕ) : ℝ :=
  prg .closed (fun xi : Fin 32 → Fin 256 => pure fun i : Fin 128 => X.H (List.ofFn xi ++ [6, 5]) i) (unif _)
    (seedD X b strong full B) +
  prg .closed (fun rho' : Dig => pure (expandS ml65 X b (List.ofFn rho'))) uniformKey (keyD X b strong full B) +
  prf .closed (fun (K : Fin 32 → Fin 256) x => pure fun i : Fin 64 => X.H (List.ofFn K ++ x) i) (nonceD X b strong full B) +
  ∑ j ∈ Finset.range qS, prg .closed (fun rho'' : Dig => pure (masks X b (List.ofFn rho''))) (uniformMasks b)
    (maskD X b strong full B j)
/-- The success of the search: among the inputs that the game on uniform draws returns, L for each request and one for the
forgery, there is one on which SampleInBall does not end within b.ball bytes. -/
def runsOut : ℝ := Env.closed.Pr ((fun r => ∃ ct ∈ r.2, sampleInBall ml65 X b ct = none) <$>
  (onUniformKey X b strong full B fun _ _ => sample (uniformMasks b) : Closed _))

/-- **Derived values under fixed functions.** Let SampleInBall read at most 256 bytes. An ideal forger with at most qS
requests gives a forger of the standard whose success is at least the ideal one, up to the advantages, a repeated rnd, the
chance that ExpandA under G does not end within its bound, and the search. That forger makes at most qS requests. -/
def Forward : Prop := ∀ (X : Xof) (b : Bound) (strong full : Bool) (qS : ℕ) (B : IdealForger), b.ball ≤ 256 →
  (∀ k, (B k).Calls (·.isRight) qS) →
  ideal X b strong full B ≤ chance X b strong full (toReal X b B) - advantage X b strong full (toReal X b B) qS +
    qS ^ 2 / 2 ^ 256 + matrixFails X.G b + runsOut X b strong full (toReal X b B) ∧
  ∀ pk, (toReal X b B pk).Calls (·.isRight) qS
/-- **The converse.** A forger of the standard gives an ideal forger, up to the same terms but for ExpandA's. For
each forger of the standard with at most qS requests, the distinguisher of problem 3 calls its oracle at most qS times. -/
def Back : Prop := ∀ (X : Xof) (b : Bound) (strong full : Bool) (qS : ℕ) (B : Forger), b.ball ≤ 256 →
  (∀ k, (B k).Calls (·.isRight) qS) →
  chance X b strong full B ≤ ideal X b strong full (toIdeal full B) + advantage X b strong full B qS +
    qS ^ 2 / 2 ^ 256 + runsOut X b strong full B ∧
  (nonceD X b strong full B).Calls (·.isRight) qS

end Fips204.Fixed
