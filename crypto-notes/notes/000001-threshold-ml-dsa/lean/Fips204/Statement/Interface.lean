import Fips204.Statement.Claims
/-!
# From a joint response to a stock signature

Every threshold signer for the stock verifier in these notes, but for the whole signer under threshold FHE and its forms, ends with the same public step: from
the public key, the commitment hash, a summed
response and the cells w1 of the commitment, form the hint and encode the signature. This file defines that step as the
interface's Assemble does (specs/mldsa-interface.md, section 4), and states what it guarantees.
-/
namespace Fips204
open Finset
variable (p : Params)

/-- The hint that anyone can form from public values: a one where the high bits of v differ from the cells w1. -/
def hintFor (w1 : Vector R p.k) (v : Vector Rq p.k) : Vector R2 p.k :=
  Vector.zipWith (Vector.zipWith fun a r => highBits p r ≠ a) w1 v

/-- Assemble(pk, c~, z, w1). It fails if z is too long, if a bound of the samplers is passed, if the public hint does not
give w1 back, or if the hint has more than omega ones. Else it returns the encoded signature. It makes neither of
the stock signer's other tests, on the low bits of w - c s2, which reads secrets, and on the size of c t0, which is public where t0 is. A protocol whose proof relays a stock signer must
make them (or tests that imply them) before it releases a response. No design's protocol is tied to assemble here. -/
def assemble (X : Xof) (b : Bound) (pk ct : Bytes) (z : Vector Rq p.l) (w1 : Vector R p.k) : Option Bytes := do
  if norm (centre z) ≥ p.gamma1 - p.beta then none
  let A ← expandA p X b (pkDecode p pk).1
  let c ← sampleInBall p X b ct
  let v := (sub (matrixVectorNTT A (z.map ntt))
    (scalarVectorNTT (ntt (toRq c)) ((modq ((pkDecode p pk).2.map (·.map (· * 2 ^ d)))).map ntt))).map intt
  let h := hintFor p w1 v
  if Vector.zipWith (Vector.zipWith (useHint p)) h v ≠ w1 then none
  if weight h > p.omega then none
  return sigEncode p ct (centre z) h

/-- Sound: if pk has the length of Table 2 and c~ is the hash of mu and w1, what Assemble returns verifies on mu. -/
def AssembleSound : Prop := ∀ p, Stock p → ∀ X b pk mu ct z w1 sig, pk.length = p.pkLen →
  ct = X.h (mu ++ w1Encode p w1) (p.lambda / 4) → assemble p X b pk ct z w1 = some sig →
  verifyMu p X b pk mu sig = some true

/-- Complete: each signature that Verify accepts on mu is what Assemble returns on its own c~ and z and on some w1 whose
hash with mu is c~ (the high bits that the verifier recomputes). So an accepted signature's hint is fixed by z, c and w1, and
its encoding is unique. -/
def AssembleComplete : Prop := ∀ p, Stock p → ∀ X b pk mu sig, verifyMu p X b pk mu sig = some true →
  ∃ ct z h w1, sigDecode p sig = (ct, z, some h) ∧ ct = X.h (mu ++ w1Encode p w1) (p.lambda / 4) ∧
    assemble p X b pk ct (modq z) w1 = some sig

/-- Let rho have 32 bytes, t1 lie in [0, 1023], w1 (the high bits of the commitment) lie in [0, (q - 1)/(2 gamma2)), and
z satisfy the verifier's bound, however they were made, and let ExpandA and SampleInBall end within b. Let the gap
e = A z - c t1 2^d - 2 gamma2 w1 lie in (-2 gamma2, 2 gamma2], and outside (-gamma2, gamma2] at no more than omega places.
Then Assemble succeeds. -/
def AssembleSucceeds : Prop := ∀ p, Stock p → ∀ X b rho t1 A ct (w1 : Vector R p.k) c (z : Vector Rq p.l) (e : Vector R p.k),
  rho.length = 32 → Within (-1) 1023 t1 → A ∈ expandA p X b rho → c ∈ sampleInBall p X b ct →
  Within (-1) (((q - 1) / (2 * p.gamma2) : ℕ) - 1) w1 → norm (centre z) < p.gamma1 - p.beta →
  approximation p A (centre z) c t1 = add (modq (w1.map (·.map (· * (2 * p.gamma2))))) (modq e) →
  Within (-(2 * p.gamma2)) (2 * p.gamma2) e →
  #{x : Fin p.k × Fin 256 | ¬ (-p.gamma2 < e[x.1][x.2] ∧ e[x.1][x.2] ≤ p.gamma2)} ≤ p.omega →
  (assemble p X b (pkEncode p rho t1) ct z w1).isSome

end Fips204
