import Refine.Glaze.Statement.Calls
import Refine.Mldsa.Statement.Samplers
/-! # Combine, and the verifier of FIPS 204 -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R Rq real pkDecode expandA sampleInBall verifyMu w1Encode toRq)
open Mldsa (par vi used intProduct IsMatrix AllRed assembleOn ballLoop centre1)

/-- The offset U = (±X^e, X^b, 0, …), at polynomial j and coefficient i. -/
def offset (o : ℕ × ℕ) (j i : ℕ) : ℤ :=
  if j = 0 then (if o.1 < 256 then (if i = o.1 then 1 else 0) else if i = o.1 - 256 then -1 else 0)
  else if j = 1 ∧ i = o.2 then 1 else 0
/-- The offset of a pick, whose first polynomial a centred row names itself. -/
def Pick.shift (p : Pick) (j i : ℕ) : ℤ := match j, p.first with
  | 0, some u => u[i]!
  | _, _ => Glaze.offset p.offset j i
/-- Combine. The responses hold 256 l values below q each. Their sum, plus the offset, less c u_0 for a recentred key, goes
to the assembly of a signature, whose challenge is that of the commitment hash. -/
def combine (P : Fips204.Params) (A : Vector (Vector Rq P.l) P.k) (pk : Bytes) (centre : Option (List R)) (pick : Pick)
    (replies : List Bytes) : Option Bytes := do
  let v ← replies.mapM (unpack 23 (P.l * 256))
  guard (∀ r ∈ v, ∀ x ∈ r, x < q)
  let z : Vector Rq P.l := .ofFn fun j => .ofFn fun i =>
    ((pick.shift j i + ((v.map (·[j.val * 256 + i.val]!)).sum : ℕ) - centre.elim 0 fun u => (intProduct u[j.val]! pick.c)[i] : ℤ) : Fq)
  let ct := pick.ct.take (P.lambda / 4)
  assembleOn P A (centre1 (toRq (ballLoop real used P.tau ct).1)) pk ct z (.ofFn fun r => pick.w1[r.val]!)

/-- The group's public part holds the matrix A and the t1, tr and rho of its public key, and u_0 is short. -/
structure PublicIs (g : session.Group) (A : Vector (Vector Rq (par (setOf g.row.format)).l) (par (setOf g.row.format)).k) : Prop where
  format : g.public.format = g.row.format
  pk : g.public.pk.length = (par (setOf g.row.format)).pkLen
  matrix : IsMatrix g.public.a A
  t1 : AllRed g.public.t1.val (setting g).k ∧ vi g.public.t1.val _ = (pkDecode (par (setOf g.row.format)) (setting g).pk).2
  tr : (setting g).tr = real.h (setting g).pk 64
  centre : ∀ u ∈ g.centre, (setting g).l ≤ u.length ∧ ∀ x ∈ u.val, Small 40 (ip x)
  rho : bytes g.public.rho.val = (pkDecode (par (setOf g.row.format)) (setting g).pk).1
/-- A pick has the shape that steering gives. -/
def Pick.Ok (k : ℕ) (p : Pick) : Prop := p.offset.1 < 512 ∧ p.offset.2 < 256 ∧ p.w1.length = k ∧ Small 1 p.c ∧
  ∀ u ∈ p.first, Small 40 u

/-- **combine computes Combine**, on any responses. -/
def Combines : Prop := ∀ [Ext] g A, Words64 → PublicIs g A → ∀ (pick : steer.Pick) (x : Slice (Slice U8)),
  (pickOf pick).Ok (setting g).k → session.combine g pick x ⦃ r => r.map text =
    combine (par (setOf g.row.format)) A (setting g).pk (g.centre.map (·.val.map ip)) (pickOf pick) (parts x.val) ⦄
/-- **FIPS 204 accepts each signature that combine gives**, whatever the parties sent, if A is the matrix of the public key
and the commitment hash is that of mu and w1, as steering makes it. Verify has no value if SampleInBall passes its bound. -/
def Accepted : Prop := ∀ [Ext] g A, Words64 → PublicIs g A →
  let P := par (setOf g.row.format)
  A ∈ expandA P real used (pkDecode P (setting g).pk).1 → ∀ (pick : steer.Pick) (x : Slice (Slice U8)) mu σ,
    (pickOf pick).Ok (setting g).k →
    (pickOf pick).ct.take (P.lambda / 4) = real.h (mu ++ w1Encode P (vi pick.w1.val _)) (P.lambda / 4) →
    session.combine g pick x = .ok (some σ) → ∀ v ∈ verifyMu P real used (setting g).pk mu (text σ), v = true

end Refine.Glaze
