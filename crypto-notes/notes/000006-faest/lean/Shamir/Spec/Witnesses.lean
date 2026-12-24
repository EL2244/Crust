import Shamir.Spec.Menus
import Shamir.Spec.Sanity
import Rep3.Spec.Streams
/-! # Closed instances of the hypotheses. The proofs are in Shamir/EndToEnd/Witnesses.lean. -/
namespace Faest.Shamir
open Rep3 (Listing Product unchecked shakeHash)
open List (range range')

/-! ## Randomness that is kept for later steps -/

def zeroProduct (k : Nat) : Product := { name := [k], field := if k = 0 then .F4 else .F2, x := fun _ => 0, y := fun _ => 0 }

/-- An empty opening certifies the input without a check. Two products follow, each with its own check. -/
def keptListing : Listing :=
  .step (.opening []) fun _ => .step (.layer [zeroProduct 0]) fun _ => .step .check fun _ =>
  .step (.layer [zeroProduct 1]) fun _ => .step .check fun _ => .step (.opening []) fun _ => .done

/-- Only step 1 deals. The products of steps 6 and 28 take three bits of one dealt element. -/
def keptSupply (r : Nat) : Supply 5 where
  place _ t k p := consecutive (128 * (((r * 2048 + t) * 5 + k) * 5 + p))
  batches := if r = 1 then 2048 else 0
  origin t := Origin.onwards ⟨r - 1, match r with | 1 => 1 + t | 8 => 20 + t | 14 => 40 + t | 30 => 1600 + t | _ => 0, 0, if r = 28 then 2 else 0⟩
  hashed := .plain 0

def number : Item → Nat
  | .toss q s k => 16384 * q + 4096 * s + k
  | .reshared q s (a, b) => 16384 * q + 4096 * s + 2048 + 40 * a + b
  | .part q l => 16384 * q + 8000 + l
  | _ => 0

/-- The stock runs out after the first toss, and the refill also serves the second check. The monomials skip a first block of 256,
and the layers have different kings. In the first, two kings add up one coordinate each. -/
def keptSettings : Settings 5 where
  king before := .each fun _ b => if before.length = 1 then (if b = 0 then 0 else 2) else 3
  via before := before.length = 1
  plan before := Rep3.Three.plainPlan (unchecked before)
  first := keptSupply 0
  supply before m := keptSupply (match before.length, m with | 0, _ => 1 | 1, _ => 6 | 2, 0 => 8 | 2, _ => 14 | 3, _ => 28 | _, _ => 30)
  vars _ _ := 11
  weights _ _ fresh := ⟨.plain (bitCount fresh), (256 + ·)⟩
  refill before m :=
    let need q := needs q (Rep3.Three.plainPlan (unchecked before))
    (match before.length, m with | 2, 0 => need 2 0 | 2, 1 => (range' 1 4).flatMap (need 2) ++ (range 5).flatMap (need 4) | _, _ => []).map number
  taken _ := number
  parts _ _ := false

def KeptValid : Prop := ∀ seeded roles hash, Choice.Valid ⟨keptListing, keptSettings⟩ ⟨shamir 5, seeded, roles, hash⟩ secretProgram (2 ^ 29)

/-! ## Coordinates that are sums of several bits -/

/-- Two coordinates from the bits a and a + 1, in another basis. -/
def mixed (a : Nat) : Sums Nat := fun | 0 => [a, a + 1] | 1 => [a + 1] | _ => []

def mixedSupply (seeded : Bool) (a : Nat) : Supply 3 where
  place _ _ k p := if seeded then mixed a else consecutive (128 * (4 * (4 * a + k) + p))
  batches := if seeded then 0 else 1
  origin _ b := (mixed 0 b).map (⟨0, 0, 0, ·⟩)
  hashed := ⟨1, fun _ => mixed 0⟩

/-- A mask in F₄ is drawn and certified, and a masked product is published. -/
def mixedPath (seeded : Bool) : List (Op 3) :=
  [.draw [(.wire (.mask []), .F4)] (mixedSupply seeded 0), .certify (0, 0) 1 ⟨⟨1, fun _ => mixed 0⟩, fun _ => 1⟩ [(.wire (.mask []), .F4)],
   .layer [{ zeroProduct 0 with masked := true }] (.each fun _ _ => 0) false (mixedSupply seeded 2)]

def MixedFits : Prop := ∀ seeded roles hash, Committee.Fits ⟨shamir 3, seeded, roles, hash⟩ (2 ^ 13) (mixedPath seeded)

/-! ## Deployments -/

namespace E2E

/-- 3-of-5 and 11-of-21 with EM-128f, SHAKE128, t - 1 corruptions, 2^32 sessions, 64 candidates and short streams meet both hypotheses of Unforgeable, and the members
accept a batch of 1024 sessions. -/
def ClosedDeployments : Prop := ∀ t ∈ [3, 11], ∀ dealt seeded via parts,
  ∃ (D : Scenario) (T : _) (e : D.G = ⟨faest .em128f T true, 2 * t - 1, t, t - 1, false⟩),
    D.C.TablesOK ∧ D.H = shakeHash _ ∧ D.dealt = dealt ∧ D.corrupt.Nodup ∧ D.corrupt.length = t - 1 ∧ D.qp = 2 ^ 32 ∧
    D.retries = 63 ∧ D.length = streamBits .em128f ∧ Rep3.E2E.InjectiveBelow (2 ^ 64) D.counter ∧
    let L := ourMenu D e (shamir D.G.n) seeded via parts
    (D.running L).Standard ∧ D.ValidMenu L ∧ ∃ b : Batch D.G, b.proper ∧ b.size = 1024 ∧ L.allows (.presign b [])

end E2E
end Faest.Shamir
