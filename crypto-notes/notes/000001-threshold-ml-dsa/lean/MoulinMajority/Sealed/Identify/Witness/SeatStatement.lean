import MoulinMajority.Sealed.Identify.Progress
import MoulinMajority.Sealed.Identify.Witness.RunStatement
/-! # The events on true values of a batch and on misses can be met

At chosen oracles and draws, the coordinator with the log of `Identify/Ends` leads the run of `Witness/EndsStatement` within the budget. The batch of its phase stands, the
coordinator holds the true public parts, and the values through the honest points follow the program, with the rounding. At one table the phase gives a valid
signature for the least attempt that is not void. At another table no challenge passes the filter, so the phase stops after its third round with no finding and
counts as a miss. A control shows that `Shaped` can fail. So the events of `Identify/Batch` and `Identify/Progress` speak of entries that occur.

Limits. The three parties are honest, and the batch is plain with one attempt in the phase. In the proofs the matrix, the key, all masks and all dithers are 0, H is
constant, and the hashes, tags, seals and seed hashes of the layer are constant too. The caps of the set-up leave room for one step alone, so the runs lie outside
the premise on room of the claims. The proofs bound no chance from below, beyond 0. No run has a corrupt party, a refused attempt or a response that is too long, and none
shows values that leave the program: the controls on `Shaped`, on the product and on the rounding are on bare values.
`Witness/StandStatement` has a batch that stands beside a corrupt party. No packed batch has a witness under the layer. -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Common Common.Threshold Shared.Games Moulin Moulin.Proof
open MoulinMajority.Sessions (types startsBatch)

/-- Within the budget, the log holds a load and a phase on attempt 0. The entry is seated, its values follow the program, the rounding parties are honest,
attempt 0 is the least that is not void, and its signature is valid. -/
def Seats : Prop := ∃ (G : Setup) (D : Form G Unit) (dec : Reader G) (a : Answer G) (r : Request (types G Unit)) (o : (z : Oracle G) → Oracle.Ans G z),
  G.Ok ∧ G.n = 3 ∧ G.corrupt = ∅ ∧ Law.Calls startsBatch D.driver 0 ∧ Reads D dec ∧ Reported D ∧
  ∃ y ∈ (fixed o ((model D).play G.corrupt ((calm D a r).kept dec 2))).support, Budget y.2.log ∧ let q (i : Party G) := (y.2.state i).2
    ∃ t c p part m got, let e := Outcome.phase t c p part [0] m got
      y.1.1.2 = [.load t c p.key (some p), e] ∧ e.Formed y.2.log.pub.1 q ∧ Rounds t ∧ firstLive q t c = some 0 ∧
      fixed (fun z => o (.inl z)) (e.valid 0) = .pure True
/-- At another table the phase ends with no finding, on values that follow the program, and is a miss. So one miss has a chance above 0. -/
def Misses : Prop := ∃ (G : Setup) (D : Form G Unit) (dec : Reader G) (a : Answer G) (r : Request (types G Unit)) (o : (z : Oracle G) → Oracle.Ans G z),
  G.Ok ∧ G.n = 3 ∧ G.corrupt = ∅ ∧ Law.Calls startsBatch D.driver 0 ∧ Reads D dec ∧ Reported D ∧
  ∃ y ∈ (fixed o ((model D).play G.corrupt ((calm D a r).kept dec 2))).support, Budget y.2.log ∧ let q (i : Party G) := (y.2.state i).2
    ∃ t c p part m got, let e := Outcome.phase t c p part [0] m got
      y.1.1.2 = [.load t c p.key (some p), e] ∧ e.Formed y.2.log.pub.1 q ∧ fixed (fun z => o (.inl z)) (e.misses q m) = .pure True ∧
      0 < missing dec (calm D a r) 2 m 1
/-- Values that are no outputs of the program: with all points 0, no cell bit is 1. -/
def Unshaped : Prop := ∀ r : Row, ¬ Shaped r 0 fun τ => if τ = 0 then some 0 else none
/-- A false product: if values have the form of outputs, they lose it when 1 is added to the product of an attempt that is not void. -/
def FalseProduct : Prop := ∀ (r : Row) x told τ, told τ ≠ none → Shaped r x told → ¬ Shaped r (Function.update x (.cross τ) (x (.cross τ) + 1)) told
/-- A false rounding: with n roundings, a nonce that is close loses this when a value more than n + 1 away from 0 modulo q is added to one place. -/
def FalseRounding : Prop := ∀ (m g n : ℕ) (u d y y' : Fin m → ℤ) (δ : ℤ), 1 ≤ g → (∀ k, |u k| ≤ Moulin.P) → n + 1 < δ → δ + n + 1 < q →
  Close g n u d y → Close g n u d y' → ∀ k, (y' k : Fq) ≠ y k + δ
end MoulinMajority.Sealed.Identify
