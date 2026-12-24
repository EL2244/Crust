import Shamir.Spec.Party
/-!
# Settings that leave no gaps in the streams

The double sharings of a run lie one after another on a line of bits. With seeded sharings a position on the line is a position in a
stream. Otherwise the first step deals batches for the whole line. The proof is in Shamir/Protocol/Packed.lean.
-/
namespace Faest.Shamir
open Rep3 (Program Listing Instr Product Party unchecked)
open Rep3.Three (Plan)
open List (range)
variable {n : Nat}

/-- The room for each value of the next step. Consecutive layers are in K, F₁₆, F₄ and F₂, and other steps draw elements of K or one coin. -/
def stride (before : List Instr) : Nat :=
  match (before.reverse.takeWhile (· matches .layer _)).length with | 1 => 4 | 2 => 2 | 3 => 1 | _ => 128

variable (plan : List Product → Plan)

/-- All random values of the check that follows these instructions. -/
def checkNeeds (before : List Instr) : List Item :=
  let p := plan (unchecked before)
  (range (2 * p.folds.length + 3)).flatMap (needs before.length p)

/-- The bits of the line that an instruction takes. A certification draws 33 elements. -/
def room (before : List Instr) : Instr → Nat
  | .coin _ => 1
  | .layer ps => (stride before * ps.length + 127) / 128 * 128
  | .check => 128 * ((checkNeeds plan before).length + 33)
  | _ => 128 * 33

def roomFrom : (before rest : List Instr) → Nat
  | _, [] => 0
  | before, i :: rest => room plan before i + roomFrom (before ++ [i]) rest

/-- The values of a step start at bit start of the line. The batches were dealt back steps ago, and the shares of the I input bits come first. -/
def packedSupply (S : Scheme n) (I batches back start stride : Nat) : Supply n where
  place
    | .share .., b, k, p => consecutive (S.ν * I + 128 * ((b * S.ν + k) * S.ν + p))
    | _, t, k, _ => consecutive (if batches = 0 then start + stride * t else 128 * (t * S.ν + k))
  batches := batches
  origin t := let a := start + stride * t; Origin.onwards ⟨back, a / 128 / S.batch, a / 128 % S.batch, a % 128⟩
  hashed := .plain 0

/-- Enough batches for a line of T bits. -/
def Committee.batchesFor (G : Committee n) (T : Nat) : Nat := if G.seeded then 0 else T / 128 / G.scheme.batch + 1

/-- The stock is filled once for each check. -/
def packedSettings (G : Committee n) (king : Fin n) (via parts : Bool) (inputs : Party → Nat) (T : Nat) : Settings n :=
  let S : Settings n := {
    king _ := .each fun _ _ => king
    via _ := via
    plan before := plan (unchecked before)
    first := ⟨fun _ b a p => consecutive (G.ν * (inputBits inputs).idxOf (.ofNat 3 a, b) + p), 0, fun _ _ => [], .plain 0⟩
    supply _ _ := ⟨fun _ _ _ _ _ => [], 0, fun _ _ => [], .plain 0⟩
    vars _ _ := 32
    weights _ _ fresh := ⟨.plain (bitCount fresh), (· + 1)⟩
    refill before m := if m = 0 then (range (checkNeeds plan before).length).map (roomFrom plan [] before + ·) else []
    taken before it := roomFrom plan [] before + (checkNeeds plan before).idxOf it
    parts _ _ := parts }
  { S with
    supply before _ := packedSupply G.scheme (inputBits inputs).length (if before.isEmpty then G.batchesFor T else 0)
      (S.opsFrom inputs [] before).length (roomFrom plan [] before) (stride before) }

/-- Each instruction fits its room: products have no masks and lie in the field of their layer, only coins start inside a block of 128 bits,
and no certification has 2^32 elements or more. -/
def Packed (inputs : Party → Nat) : (before rest : List Instr) → Prop
  | _, [] => True
  | before, i :: rest =>
    (∀ p ∈ i.products, p.masked = false ∧ p.field.size ≤ stride before) ∧
    ((i matches .coin _) ∨ 128 ∣ roomFrom plan [] before ∧ ((i matches .layer _) ∨ stride before = 128)) ∧
    ((freshWires inputs before).map (·.2.size)).sum + room plan before i ≤ 2 ^ 39 ∧ Packed inputs (before ++ [i]) rest

/-- A valid listing that starts with a coin and takes at most T bits of the line reads at most T bits of a stream, or the shares of the
inputs and ν² elements of K for each dealt batch. -/
def PackedSettingsValid : Prop := ∀ (n : Nat) (G : Committee n) (L : Listing) (P : Program) (plan : List Product → Plan) king via parts T B,
  G.scheme.Laws → L.Valid P → (∀ ps, (plan ps).Valid ps) → (∃ j next, L = .step (.coin j) next) →
  (∀ branch, L.Branch branch → Packed plan P.inputs [] branch ∧ roomFrom plan [] branch ≤ T) →
  (G.seeded → T ≤ B) → G.ν * ((inputBits P.inputs).length + 128 * G.ν * G.batchesFor T) ≤ B →
  Choice.Valid ⟨L, packedSettings plan G king via parts P.inputs T⟩ G P B

end Faest.Shamir
