import Shamir.Spec.Composition
import Shamir.Spec.Packed
import Shamir.Spec.KeyGenListing
import Shamir.Spec.PresignListing
import Shamir.Spec.Polynomials
import Rep3.Spec.Recording
/-! # The hypotheses of Unforgeable can be met, with short streams. The proof is in Shamir/EndToEnd/Menu.lean. -/
namespace Faest.Shamir.E2E
open Rep3 hiding Batch Presigner keyGenListing

/-- Consecutive parts of at most 2^28 products, so that certifications and checks stay small. -/
def slices (ps : List Product) : List (List Product) := tab ((ps.length + 2 ^ 28 - 1) / 2 ^ 28) fun c => (ps.drop (2 ^ 28 * c)).take (2 ^ 28)

/-- For circuits without masks: each part of a round is one layer for each field, and then a check. -/
def byField : Scheduler := fun N => if N.any (·.2.masked) then byRound N else
  (byRound N).flatMap fun i => (slices i.products).flatMap fun ps =>
    [.big, .F16, .F4, .F2].map (fun F => .layer (ps.filter (·.field = F))) ++ [.check]

def ourListing (D : Scenario) {s : ParamSet} {T : Tables s.params} {sk : Bool} {n t f : Nat} {records : Bool}
    (e : D.G = ⟨faest s T sk, n, t, f, records⟩) : Job D.G → PK D.C.P → Listing
  | .keyGen, _ => keyGenListing s T sk n t f records byField (.replicate 10 .direct) D.retries
  | .presign b _, pk =>
    (e ▸ Presigner.mk D.H pk b (fun _ => .replicate (forestDepth s) .direct) false byField :
      Presigner ⟨faest s T sk, n, t, f, records⟩).listing

def Job.sessions {G : Group} : Job G → Nat | .keyGen => 0 | .presign b _ => b.size

/-- 2^25 for the f sets and 2^28 for the s sets. -/
def unit (s : ParamSet) : Nat := if s.params.L ≤ 2 ^ 12 then 2 ^ 25 else 2 ^ 28

/-- These listings with the arithmetic of the implemented check on one product in each gate, for batches of up to 1024 sessions. -/
def ourMenu (D : Scenario) {s : ParamSet} {T : Tables s.params} {sk : Bool} {n t f : Nat} {records : Bool}
    (e : D.G = ⟨faest s T sk, n, t, f, records⟩) (scheme : Scheme D.G.n) (seeded via parts : Bool) : Menu D.G :=
  ⟨scheme, seeded, 1024, fun job pk _ =>
    ⟨ourListing D e job pk, packedSettings (fun ps => (Three.single ps).plan) ⟨scheme, seeded, D.roles job, D.hash⟩ D.someone via parts
      (D.program job pk).inputs (5 * unit s * (job.sessions + 2))⟩⟩

/-- 2^29 bits (f sets) or 2^32 bits (s sets) for each session and for the instance. Members refuse larger batches, and read nothing. -/
def streamBits (s : ParamSet) {G : Group} (job : Job G) : Nat := if job.sessions ≤ 1024 then 16 * unit s * (job.sessions + 1) else 0

/-- No check has more than the 2^20 blocks that the code admits, so that each check folds as the code would. -/
def Admitted {G : Group} (L : Menu G) : Prop := ∀ job pk ident before after, job.Proper → L.allows job →
  (L.choice job pk ident).listing.Branch (before ++ .check :: after) → (Three.single (unchecked before)).blocks ≤ 2 ^ 20

/-- For up to 63 members, thresholds up to 32 and up to 64 candidates for the key, if H₅ is SHAKE128 and a dealt batch costs at most
3/2 bits of a stream for each bit that it gives. -/
def MenuExists : Prop := ∀ (D : Scenario) s T sk n t f records (e : D.G = ⟨faest s T sk, n, t, f, records⟩),
  s.params.lam = 128 → IsShake D.H → n ≤ 63 → t ≤ 32 → D.retries < 64 → (∀ job, streamBits s job ≤ D.length job) →
  ∀ (scheme : Scheme D.G.n) seeded via parts, scheme.Laws → scheme.ν ≤ 6 → 2 * scheme.ν ≤ 3 * (scheme.d + 1) →
    D.ValidMenu (ourMenu D e scheme seeded via parts) ∧ Admitted (ourMenu D e scheme seeded via parts)

/-- With Shamir's scheme, t of n ≥ 2t - 1 members and up to t - 1 corruptions, both hypotheses of Unforgeable hold. -/
def DeploymentExists : Prop := ∀ (D : Scenario) s T sk n t f (e : D.G = ⟨faest s T sk, n, t, f, false⟩),
  s.params.lam = 128 → IsShake D.H → 2 ≤ t → 2 * t - 1 ≤ n → n ≤ 63 → D.corrupt.length < t → D.retries < 64 →
  D.length = streamBits s → ∀ seeded via parts,
    let L := ourMenu D e (shamir D.G.n) seeded via parts
    (D.running L).Standard ∧ D.ValidMenu L ∧ Admitted L

end Faest.Shamir.E2E
