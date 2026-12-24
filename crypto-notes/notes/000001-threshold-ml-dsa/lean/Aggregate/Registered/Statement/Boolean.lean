import Aggregate.Inner.Proof.BoolHalf.Close
import Aggregate.Registered.Statement.Trees
open Aggregate.Iop.Fields

/-!
# The registered form: the zerocheck of the circuit

The slots hold the hash of the key, and the circuit hashes it with the 27 words `w` of the one message. The rounds carry
two claims: one on the last 1,024 words of the slots, and the sample of the table.
-/

noncomputable section
namespace Aggregate.Registered
export Aggregate.Flat (Sampled)
open Classical Finset Aggregate.Circuit Aggregate.Circuit.Rounds.Prot Aggregate.Circuit.Rounds.Circ Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Inner
open Aggregate.Flat (cat middle ending)
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Circuit.Compact (W)
open Aggregate.Iop.Fields (K)

variable {E : Type} [Field E] [Algebra K E] [Fintype E] (Y : E) (n s lo : ℕ) (w : ℕ → W)

/-- The constants of the zerocheck, for a generator `Y` of the field, `s` signers and the words of the message. -/
def bool8 : Bool8 K E :=
  ⟨Fields.word 2, Fields.word 0x033ce8beddc8a656, Fields.cb 8, Fields.cb 16, Fields.cb 32, Y, s, Slot.Each.eachCirc,
    fun j i => if j < s then w i else 0⟩

/-- The closing rounds. The last run also draws the first coin of the opening, which one claim leaves unused. -/
def closing (l : Link E) (p₁ : ℕ → E) (z : E) (rt zo zt zy : ℕ → E) (f : Fin 4 → E) (cb : E) (moved : Fin 2 → E) :
    Prot (PointClaim E) :=
  let B := bool8 Y s w
  draw (Fin 7 → E) fun a => ending B n ⟨B.lag z, point a, rt, zt, zy⟩ zo
    (a 0 * f 0 + a 1 * f 1 + a 2 * f 2 + a 3 * f 3 + a 4 * cb + a 5 * moved 1 + a 6 * moved 0)
    (fun p => a 6 * Bool8.linkWeight 10 l p + a 5 * B.sampleWeight (drop n p₁) p) (fun q x => x + msgAt w q)
    (Prod.fst : E × E → E) fun p v => ⟨drop lo zo, drop 13 p, cat lo zo p, v⟩

/-- The zerocheck in all slots, for the claim `l` and the sample `v₁` at `p₁`. It leaves one claim on the table. -/
def boolean (l : Link E) (p₁ : ℕ → E) (v₁ : E) : Prot (PointClaim E) :=
  draw (Fin (n + 7) → E) fun r => send (Fin 63 → E) fun gs => draw (E × (Fin 2 → E)) fun zu =>
  middle (bool8 Y s w) n (point r) ((bool8 Y s w).skip gs zu.1) (zu.2 0 * l.val + zu.2 1 * v₁)
    (fun q (m : Fin 2 → E) => zu.2 0 * eqPt n l.pl q * m 0 + zu.2 1 * eqPt n p₁ q * m 1) (closing Y n s lo w l p₁ zu.1)
/-- Its steps, for a reading `el` of elements and `lst` of lists. No run has a nonce. -/
def booleanSteps (el : Decode E) (lst : ∀ n, Decode (Fin n → E)) : List Step :=
  let two := el.pair el
  let many {M : Type} (c : ℕ) (d : Decode M) := (List.range c).flatMap fun _ => [Step.msg d, .draw el]
  [.draw (Decode.pi (n + 7) el), .msg (lst 63), .draw (el.pair (Decode.pi 2 el))] ++ many n (two.pair two) ++
    many 1 ((el.pair (Decode.pi 2 el)).pair two) ++ many 7 two ++ many 5 (el.pair two) ++
    [.msg (Decode.pi 4 el), .draw (Decode.pi 7 el)] ++ many 19 two ++ many 1 (el.pair two) ++ many 19 two ++
    [.msg two, .draw two]

/-- The claim that leaves is true of the bits of the slots `Z`. -/
def Left (Z : ℕ → ℕ → W) (c : PointClaim E) : Prop :=
  ∀ zo q, c.pcol = drop lo zo → c.pbit = drop 13 q → c.prow = cat lo zo q → BoolProof.zh n Z zo q = c.val

/-- **The zerocheck is sound for one table,** with 127 over the size of the field in each round. -/
def BooleanSound : Prop := ∀ (E : Type) [Field E] [Algebra K E] [Fintype E] [CharP E 2] (Y : E) (n s lo : ℕ) (w : ℕ → W)
  (l : Link E) (p₁ : ℕ → E) (v₁ : E) (Z : ℕ → ℕ → W) (κ : ℚ), LinearIndependent K ![1, Y] → n ≤ 120 → s ≤ 2 ^ n →
  127 / (Fintype.card E : ℚ) ≤ κ → (∀ i j, 2 ^ 13 ≤ j → Z i j = 0) →
  ¬ (OnBlock n l Z ∧ Sampled n p₁ v₁ Z ∧ ∀ j < s, ((bool8 Y s w).inSlot j).check (Z j)) →
  Doomed (ENNReal.ofReal κ) (Left n lo Z) (boolean Y n s lo w l p₁ v₁)

end Aggregate.Registered
