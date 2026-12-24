import Gyre.Async.Statement.Sumcheck.Prover
/-! # Box P as the parameters of the game

The game leaves the proofs of box P to its parameters `masked`, `forms`, `chkMasked`, `chkForms`, `mulMasked` and
`mulForms`. This module writes them out as rules P1 to P3 do, with the claims, weights and S_0 of rules D5, K6 and M2
(`Ctx.withBoxP`). The structure `BoxP` names what the specification leaves to the plan and to the hash H. These are
the count c of rounds, the wires of the masks of the proofs of rules K6 and M2, and the challenges. Each is any
function of what its call hashes.

The game reads one ring A for the values of F_q and of K, so the challenges lie in A. In `Ctx.withBoxP`, one value of
A, such as an opening, stands under one claim of rule D5 for the claims on its coordinates (`dealClaims`).
`Ctx.withBoxPOn` takes any list of claims for rule D5. The module Gyre.Async.Statement.Sumcheck.Coordinates gives it
one claim for each coordinate, as rule D5 has.

The index s of a claim is its place in the list of claims. In rule M2 it is its place in the list of the step, and its
column and place g follow from it as in `colsOf`. The specification fixes its own numbering of the indices, and no
statement here reads that numbering. -/

set_option linter.unusedSectionVars false

namespace Gyre.Async.Whole

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A]

/-- The calls of a chain after the calls that give the weights. Rule R10 chains each call to the one before it. -/
structure Calls (A : Type) where
  /-- The call that gives the challenge r_k of round k. By rule P1 it hashes the masked values up to round k. -/
  rnd : List A → A
  /-- The call that gives ζ, the first challenge other than 1. By rule P2 it hashes all the masked values. -/
  zeta : List A → A

/-- What box P takes from the plan and from the hash H. This covers the counts of rounds, the mask wires and the
challenges of the proofs of rules D5, K6 and M2. -/
structure BoxP (A P : Type) where
  /-- The count c of rounds of a proof of a dealing that comes after the DEALs of the given shapes. -/
  dealRounds : Sid P A → List Shape → ℕ
  /-- The count c of rounds of a proof for a step and run, after the DEALs of the given shapes. In run 1 the shapes are
  those of DEAL 1 alone. -/
  rounds : Sid P A → List Shape → Step → ℕ → ℕ
  /-- The wire of mask n of the proof of rule K6 or M2 for a step, run and member j, for each place n below 2c + 4. By
  rule P4, the plan gives these masks to this step, run and position. The masks of a dealer are not read from here:
  they are its dealt values, the wires `.mask n` (rule D1). -/
  mask : Sid P A → List Shape → Step → ℕ → ℕ → ℕ → Wire
  /-- The challenge θ_k of call 0 of rule D5 for dealer i. Call 0 reads the session, the shapes of the earlier DEALs, the
  counts N and the roots. The specification lists what it hashes as sid, b, the hashes of DEAL 1 to b − 1, i, N, c and
  the roots. An instance in which θ comes from call 0 reads the roots of the positions alone. -/
  dealTheta : Sid P A → ℕ → List Shape → List ℕ → List (List (Leaf P A)) → ℕ → A
  /-- The later calls of the proof of dealer i in rule D5. They read the same inputs as `dealTheta`, together with the
  root of the totals. -/
  dealCalls : Sid P A → ℕ → List Shape → List ℕ → List (List (Leaf P A)) → Calls A
  /-- The calls of the proof of member j in a check (rule K6). They read the session, the shape, what the step reads in
  public, the step, j, the digest and U_j. -/
  chkCalls : Sid P A → Shape → Pub P A → Step → ℕ → Option (Digest P A) → List A → Calls A
  /-- The challenge with a given index from call 1 of rule M2. Call 1 hashes U_0 to U_f after call 0, and it reads the
  hashes of the vectors, as call 0 does. The weights of the columns come from the game parameter `weight`, not from
  here. -/
  mulTheta : Sid P A → List Shape → Pub P A → Step → ℕ → List (List A × ℕ) → List A → ℕ → A
  /-- The calls of the proof of rule M2 after call 1. They read the hashes of the vectors and U_0 to U_f. -/
  mulCalls : Sid P A → List Shape → Pub P A → Step → ℕ → List (List A × ℕ) → List A → Calls A

/-- The product of θ_b over the bits b below m that are one in s (rules D5 and M2). Here s is an index of m bits. -/
def bitProd (m : ℕ) (θ : ℕ → A) (s : ℕ) : A := ∏ b ∈ Finset.range m, if s.testBit b then θ b else 1

/-- Three affine forms. They are either x, y and z of a claim x y = z, or x, y and l of a value x y − l. -/
abbrev Triple (K A ι : Type) [CommRing K] [CommRing A] [Algebra K A] := AForm K A ι × AForm K A ι × AForm K A ι

/-- The triple with index t in the list. An index beyond the list gives three zero forms, so unused indices have x = y =
0, as box P requires. -/
def tripleAt {ι : Type} (L : List (Triple K A ι)) (t : ℕ) : Triple K A ι := L.getD t (0, 0, 0)

/-- The sum of w_t times the third form, over the triples of the list. -/
def thirdSum {ι : Type} (w : ℕ → A) (L : List (Triple K A ι)) : AForm K A ι :=
  ∑ t ∈ Finset.range L.length, w t • (tripleAt L t).2.2

/-- The inverse of 2 that the parameters hold, mapped into A. -/
def half (c : Ctx K A P) : A := algebraMap K A (c.I.inv 2)

/-- The claims of rule D5 for dealer i. The first dealing has claims for each chunk k:

- x y = z for r (r − 1) = 0 on the opening.
- 0 · 0 equals the first part of Com(chunk; opening), less the commitment of the output at position i.
- 0 · 0 equals the second part of Com(chunk; opening), less the commitment of the output at position i.

Each value of A stands for its coordinates. Later dealings hold no share and no opening (rule D1), so they have no
claims. Where the output has no commitment at position i, the claims read the commitment (0, 0), and `Ctx.Claims`
fails there. -/
def dealClaims (c : Ctx K A P) (s : Sid P A) (i : ℕ) (prev : List Shape) : List (Triple K A Val) :=
  if prev = [] then (List.range s.chunks).flatMap fun k =>
    [(projF (.opn k), projF (.opn k) - constF 1, 0),
      (0, 0, (c.b1 ∘ₗ (projF (.opn k) : AForm K A Val).1, -((Ctx.comOf s i k).getD 0).1)),
      (0, 0, (c.b2 ∘ₗ (projF (.opn k) : AForm K A Val).1, -((Ctx.comOf s i k).getD 0).2) + projF (.share k))]
  else []

/-- A list of claims for the proof of each dealer, given by session, dealer and the shapes of the earlier DEALs. -/
abbrev DealClaims (K A P : Type) [CommRing K] [CommRing A] [Algebra K A] :=
  Sid P A → ℕ → List Shape → List (Triple K A Val)

variable (c : Ctx K A P) (B : BoxP A P)

/-- The weights w_s of rule D5. Each w_s is the product of the challenges θ_k over the bits of s that are one, with
`dealRounds` bits. -/
def dealW (s : Sid P A) (i : ℕ) (prev : List Shape) (N : List ℕ) (roots : List (List (Leaf P A))) : ℕ → A :=
  bitProd (B.dealRounds s prev) (B.dealTheta s i prev N roots)

/-- The masked values of an honest dealer on the claims `cl` (rule D5), computed from its values x at 0. The masks are the
dealt wires `.mask n`. A dealing with no proof has no masked values. -/
def dealMasked (cl : DealClaims K A P) (s : Sid P A) (i : ℕ) (prev : List Shape) (N : List ℕ)
    (roots : List (List (Leaf P A))) : (Val → A) → List A :=
  if s.proves prev then chainMasked (B.dealRounds s prev) (B.dealCalls s i prev N roots).rnd
    (fun t => dealW B s i prev N roots t • (tripleAt (cl s i prev) t).1) (fun t => (tripleAt (cl s i prev) t).2.1) .mask
  else fun _ => []

/-- The forms of the ends of the proof of a dealer on the claims `cl` (rule D5). Here S_0 is the sum of w_s z_s. A dealing
with no proof has ends of 0. -/
def dealForms (cl : DealClaims K A P) (s : Sid P A) (i : ℕ) (prev : List Shape) (N : List ℕ)
    (roots : List (List (Leaf P A))) : List A → ℕ → Form K A Val :=
  if s.proves prev then
    chainForm (half c) (B.dealRounds s prev) (B.dealCalls s i prev N roots).rnd (B.dealCalls s i prev N roots).zeta
      (fun t => dealW B s i prev N roots t • (tripleAt (cl s i prev) t).1) (fun t => (tripleAt (cl s i prev) t).2.1)
      (thirdSum (dealW B s i prev N roots) (cl s i prev)) .mask
  else fun _ _ => ⟨0, 0⟩

/-- The map that keeps the wires of DEAL 1 and of the output, as a linear map. -/
def onFirstL : (Wire → A) →ₗ[K] (Wire → A) where
  toFun := onFirst
  map_add' x y := by
    funext w
    cases w <;> simp only [onFirst, Pi.add_apply] <;> split_ifs <;> simp
  map_smul' a x := by
    funext w
    cases w <;> simp only [onFirst, Pi.smul_apply, RingHom.id_apply] <;> split_ifs <;> simp

/-- A form of the circuit restricted to the wires of DEAL 1 and of the output (rule X3). -/
def firstF (φ : Form K A Wire) : AForm K A Wire := (φ.lin ∘ₗ onFirstL, φ.cst)

/-- The list of a step in box K, with its values v = x y − l given as the triples (x, y, l). Only a step `pre k`
multiplies, and every other step has an empty list. -/
def listOf (s : Sid P A) (η : Shape) (vals : List (Step × List A)) : Step → List (Triple K A Wire)
  | .pre k => (c.circ.prods s η vals k).map fun p => (firstF p.1, firstF p.2.1, firstF p.2.2)
  | _ => []

/-- The weights w_v of the digest that a check names (rule K4). The weights are 0 when the check names no digest. -/
def digestWeights (dg : Option (Digest P A)) : ℕ → A := (dg.map c.digestW).getD 0

/-- The value S_0 of rule K6. It is U_j plus the sum of w_v l, less the sum of j^i ν_i for i from 1 to f. -/
def chkSum (s : Sid P A) (η : Shape) (pub : Pub P A) (st : Step) (j : ℕ) (dg : Option (Digest P A)) (u : A) :
    AForm K A Wire :=
  constF u + thirdSum (digestWeights c dg) (listOf c s η pub.vals st) -
    ∑ i ∈ Finset.range s.f, (j : A) ^ (1 + i) • projF (c.circ.nu s η st (1 + i))

/-- The masked values of the proof of member j in a check (rule K6). Its claims are the x y of the list, with the weights
w_v of the digest, and it runs in run 1. -/
def chkMaskedP (s : Sid P A) (η : Shape) (pub : Pub P A) (st : Step) (j : ℕ) (dg : Digest P A) (u : A) :
    (Wire → A) → List A :=
  chainMasked (B.rounds s [η] st 1) (B.chkCalls s η pub st j (some dg) [u]).rnd
    (fun t => digestWeights c (some dg) t • (tripleAt (listOf c s η pub.vals st) t).1)
    (fun t => (tripleAt (listOf c s η pub.vals st) t).2.1) (B.mask s [η] st 1 j)

/-- The forms of the ends of the proof in the check of member j (rules K6 and P3). The proof supplies the digest, U_j and
the masked values. -/
def chkFormsP (s : Sid P A) (η : Shape) (pub : Pub P A) (st : Step) (j : ℕ) (pf : Proof P A) : ℕ → Form K A Wire :=
  chainForm (half c) (B.rounds s [η] st 1) (B.chkCalls s η pub st j pf.dg pf.ts).rnd
    (B.chkCalls s η pub st j pf.dg pf.ts).zeta
    (fun t => digestWeights c pf.dg t • (tripleAt (listOf c s η pub.vals st) t).1)
    (fun t => (tripleAt (listOf c s η pub.vals st) t).2.1) (chkSum c s η pub st j pf.dg (pf.ts.getD 0 0))
    (B.mask s [η] st 1 j) pf.masked

/-- The value ω_g of rule M2. It is the product of the challenges of call 1 over the bits of g that are one, with f + 1
bits. -/
def omegaAt (s : Sid P A) (ys : List Shape) (pub : Pub P A) (st : Step) (j : ℕ) (hs : List (List A × ℕ))
    (ts : List A) : ℕ → A :=
  bitProd (s.f + 1) (B.mulTheta s ys pub st j hs ts)

/-- The weight of the claim at place t of the list in rule M2. The claim x y of v_g has the weight of its column times
ω_g. The value at place t is v_g of column t / (f + 1), where g is the remainder. -/
def mulW (s : Sid P A) (ys : List Shape) (pub : Pub P A) (st : Step) (j : ℕ) (hs : List (List A × ℕ)) (ts : List A)
    (t : ℕ) : A :=
  c.weight s pub.deals st j hs (t / (s.f + 1)) * omegaAt B s ys pub st j hs ts (t % (s.f + 1))

/-- The value S_0 of rule M2. It is the sum of ω_g U_g, less the terms of that sum in μ, z and l. -/
def mulSum (s : Sid P A) (ys : List Shape) (pub : Pub P A) (st : Step) (j : ℕ) (hs : List (List A × ℕ))
    (ts : List A) : AForm K A Wire :=
  ∑ g ∈ Finset.range (s.f + 1),
      omegaAt B s ys pub st j hs ts g • (constF (ts.getD g 0) - projF (c.circ.mu s ys st j g)) -
    ∑ q ∈ Finset.range (((listOf c s (.first ys) pub.vals st).length + s.f) / (s.f + 1)), ∑ g ∈ Finset.range s.f,
      ∑ i ∈ Finset.range s.f,
        (c.weight s pub.deals st j hs q * omegaAt B s ys pub st j hs ts (g + 1) * (j : A) ^ (1 + i)) •
          projF (c.circ.zero s ys st q (g + 1) (1 + i)) +
    thirdSum (mulW c B s ys pub st j hs ts) (listOf c s (.first ys) pub.vals st)

/-- The masked values of the proof of prover j in rule M2, which runs in run 2. -/
def mulMaskedP (s : Sid P A) (ys : List Shape) (pub : Pub P A) (st : Step) (j : ℕ) (hs : List (List A × ℕ))
    (ts : List A) : (Wire → A) → List A :=
  chainMasked (B.rounds s ys st 2) (B.mulCalls s ys pub st j hs ts).rnd
    (fun t => mulW c B s ys pub st j hs ts t • (tripleAt (listOf c s (.first ys) pub.vals st) t).1)
    (fun t => (tripleAt (listOf c s (.first ys) pub.vals st) t).2.1) (B.mask s ys st 2 j)

/-- The forms of the ends of the proof of prover j (rules M2 and P3). The proof supplies the hashes, U_0 to U_f and the
masked values. -/
def mulFormsP (s : Sid P A) (ys : List Shape) (pub : Pub P A) (st : Step) (j : ℕ) (pf : Proof P A) :
    ℕ → Form K A Wire :=
  chainForm (half c) (B.rounds s ys st 2) (B.mulCalls s ys pub st j pf.hashes pf.ts).rnd
    (B.mulCalls s ys pub st j pf.hashes pf.ts).zeta
    (fun t => mulW c B s ys pub st j pf.hashes pf.ts t • (tripleAt (listOf c s (.first ys) pub.vals st) t).1)
    (fun t => (tripleAt (listOf c s (.first ys) pub.vals st) t).2.1) (mulSum c B s ys pub st j pf.hashes pf.ts)
    (B.mask s ys st 2 j) pf.masked

/-- The parameters `c` with the proofs of rules D5, K6 and M2 written out by box P. The dealers use the claims
`dealClaims`. All other parameters stay the same. -/
def _root_.Gyre.Async.Ctx.withBoxP : Ctx K A P :=
  { c with
    masked := dealMasked B (dealClaims c), forms := dealForms c B (dealClaims c), chkMasked := chkMaskedP c B,
    chkForms := chkFormsP c B, mulMasked := mulMaskedP c B, mulForms := mulFormsP c B }

/-- The parameters of `Ctx.withBoxP`, with the proofs of the dealers on the claims `cl` instead. All other parameters stay
the same. -/
def _root_.Gyre.Async.Ctx.withBoxPOn (cl : DealClaims K A P) : Ctx K A P :=
  { c.withBoxP B with masked := dealMasked B cl, forms := dealForms c B cl }

structure BoxP.Fits : Prop where
  deal : ∀ s i prev, (dealClaims c s i prev).length ≤ 2 ^ B.dealRounds s prev
  masks : ∀ s prev, s.proves prev = true → 2 * B.dealRounds s prev + 4 ≤ c.nmask s prev
  chk : ∀ s η vals k, c.circ.mode s η k = .mul → (c.circ.prods s η vals k).length ≤ 2 ^ B.rounds s [η] (.pre k) 1
  mul : ∀ s ys vals k, c.circ.mode s (.first ys) k = .mul →
    (c.circ.prods s (.first ys) vals k).length ≤ 2 ^ B.rounds s ys (.pre k) 2

end Gyre.Async.Whole
