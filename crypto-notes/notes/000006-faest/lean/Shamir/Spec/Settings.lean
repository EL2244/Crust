import Shamir.Spec.Party
import Rep3.Spec.Plans
/-! # Valid listings have valid settings. The proof is in Shamir/Protocol/Settings.lean. -/
namespace Faest.Shamir
open Rep3 (Program Listing Instr unchecked)
open List (range)
variable {n : Nat}

/-- The values of a step lie in blocks of 128 bits, from item number base on. The step deals batches for W double sharings. -/
def plainSupply (S : Scheme n) (W base : Nat) : Supply n :=
  ⟨fun _ t k p => consecutive (128 * (((base + t) * (S.ν + 2) + k) * (S.ν + 2) + p)), W / S.batch + 1,
    fun t => Origin.onwards ⟨0, t / S.batch, t % S.batch, 0⟩, .plain (128 * W)⟩

/-- All random values of a check with one fold. -/
def plainNeeds (before : List Instr) : List Item := (range 5).flatMap (needs before.length (Rep3.Three.plainPlan (unchecked before)))

/-- The I input bits come first, and then W + 1 items for each instruction. The stock is filled once for each check. -/
def plainSettings (S : Scheme n) (king : Fin n) (via parts : Bool) (I W : Nat) : Settings n where
  king _ := .each fun _ _ => king
  via _ := via
  plan before := Rep3.Three.plainPlan (unchecked before)
  first := plainSupply S W 0
  supply before _ := plainSupply S W (I + before.length * (W + 1))
  vars _ _ := 32
  weights _ _ fresh := ⟨.plain (bitCount fresh), (· + 1)⟩
  refill before m := if m = 0 then (range (plainNeeds before).length).map (before.length * W + ·) else []
  taken before it := before.length * W + (plainNeeds before).idxOf it
  parts _ _ := parts

/-- No instruction has more than W products and random values. -/
def Within (W : Nat) : (before rest : List Instr) → Prop
  | _, [] => True
  | before, i :: rest => i.products.length + (plainNeeds before).length + 33 ≤ W ∧ Within W (before ++ [i]) rest

def Bounded (L : Listing) (N W : Nat) : Prop := ∀ branch, L.Branch branch → branch.length ≤ N ∧ Within W [] branch

/-- A valid listing has valid settings if no certification has 2^32 elements or more. The length of the streams is linear in that of the listing. -/
def SettingsExist : Prop := ∀ (n : Nat) (G : Committee n) (L : Listing) (P : Program) king via parts, G.scheme.Laws → L.Valid P →
  (∃ N W, Bounded L N W) ∧ ∀ N W B, Bounded L N W →
    let I := (inputBits P.inputs).length
    let S := plainSettings G.scheme king via parts I W
    (∀ branch, L.Branch branch → ∀ c s w fresh, Op.certify c s w fresh ∈ S.path P.inputs branch → w.count < 2 ^ 32) →
    128 * (G.ν + 2) ^ 2 * (I + N * (W + 1)) ≤ B → Choice.Valid ⟨L, S⟩ G P B

end Faest.Shamir
