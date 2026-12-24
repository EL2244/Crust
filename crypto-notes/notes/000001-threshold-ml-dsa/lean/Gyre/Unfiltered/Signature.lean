import Gyre.Unfiltered.Statement
/-! # The circuit signs: an accepted attempt gives a triple that the verifier accepts

This module states that the signing circuit produces valid signatures. It defines three things:

- `Runs`, a run of a circuit in the ideal shared arithmetic for a given hash `H`.
- `signature`, the public signature that the openings of an attempt determine.
- `Signs`, the claim that `verify` accepts this signature for every attempt that finishes on a key from key
generation.

The claim holds for every function `H`. It says nothing about how often an attempt is accepted. -/
open Common

noncomputable section
namespace Gyre.Unfiltered
open Classical Finset

/-- A run of a circuit in the ideal arithmetic, for some choice of fresh values and the hash `H`. It relates the circuit
to the list of its openings, in order, and to its result. -/
inductive Runs {α : Type} (H : Bytes → Out) : Circ Fq α → List (List Fq) → α → Prop
  /-- A circuit that returns `a` at once has no openings and the result `a`. -/
  | ret (a) : Runs H (.ret a) [] a
  /-- A request for fresh values may receive any value `v`, and the run continues with `v`. -/
  | fresh {n k vs a} (v) : Runs H (k v) vs a → Runs H (.ask (.fresh n) k) vs a
  /-- A hash request on the bytes `x` receives `H x`, and the run continues with it. -/
  | hash {x k vs a} : Runs H (k (H x)) vs a → Runs H (.ask (.hash x) k) vs a
  /-- Revealing a shared vector `v` records `v` as the next opening, and the run continues with `v`. -/
  | reveal {n v k vs a} : Runs H (k v) vs a → Runs H (.ask (.reveal n v) k) (List.ofFn v :: vs) a
  /-- A masked multiplication of `x` and `y` with mask `l` computes `x * y - l`. The run records this value as the next
  opening and continues with it. -/
  | multiply {n x y l k vs a} : Runs H (k (x * y - l)) vs a →
      Runs H (.ask (.multiply n x y l) k) (List.ofFn (x * y - l) :: vs) a

/-- The public part of step 8 of the signing protocol. It is computed from `d` and from the openings `e`, `psi` and `lam`
of steps 6 to 8. The function builds its result in four steps:

- Coefficient `k` of `w1` is the base-16 digit `k % 5` of entry `k / 5` of `e`, plus 1, minus `d k`, modulo 16.
- The challenge `ct` is the first 48 bytes of `H (mu ++ w1Encode w1)`.
- Coefficient `i` of `z` is entry `i` of `psi` divided by 8, minus 523776, minus the mask m. The mask m (code name
`lam`) is the base-32 digit `i % 4` of entry `i / 4` of `lam`, minus 16.
- The vector `r` is `A z` minus the challenge polynomial `sampleInBall (H ct)` times the high part of `t` scaled by
2^13.

A hint is set where HighBits differs from `w1`. HighBits is `useHint` with no hint, applied to `r`. The result carries
the message `m`, `ct`, `z` and these hints. -/
def signature (H : Bytes → Out) (A : Mat) (t d : Vec 6 Fq) (m mu : Bytes) (e psi lam : List Fq) : Forgery :=
  let w1 : Vec 6 (ZMod 16) := fun k => ((e.getD (k / 5) 0).val / 16 ^ (k % 5 : ℕ) % 16 : ℕ) + 1 - (d k).val
  let ct := take 48 (H (mu ++ w1Encode w1))
  let z : Vec 5 Fq := fun i =>
    ((psi.getD i 0).val / 8 : ℕ) - 523776 - (((lam.getD (i / 4) 0).val / 32 ^ (i % 4 : ℕ) % 32 : ℕ) - 16)
  let r := A.app z - scale (sampleInBall (H ct)) fun i => (high (t i) * 2 ^ 13 : Fq)
  ⟨m, ct, z, fun k => useHint false (r k) ≠ w1 k⟩

/-- On a key from key generation (`keygen`), each prepared attempt that reaches its fourth opening gives a triple that
`verify` accepts. Here `mu` is the first 64 bytes of `H (tr ++ m)`, where `tr` is the first 64 bytes of `H (pkEncode
rho t)`. The triple is a FIPS 204 signature on the formatted message `m` if three conditions hold:

- `A` is ExpandA(`rho`).
- SampleInBall finds its bytes among the 256.
- The triple has at most 55 hints, a limit that `verify` leaves out.

The claim gives no rate of acceptance. -/
def Signs : Prop := ∀ H rho A m s1 t r opened prepared e psi psi' lam,
  let mu := take 64 (H (take 64 (H (pkEncode rho t)) ++ m))
  Runs H (keygen A) opened (some (s1, t)) → Runs H (prepare A) prepared (some r) →
  Runs H (finish A t s1 r mu) [e, psi, psi', lam] none →
  verify (fun x => pure (H x)) rho A t (signature H A t r.d m mu e psi lam) = pure true

end Gyre.Unfiltered
