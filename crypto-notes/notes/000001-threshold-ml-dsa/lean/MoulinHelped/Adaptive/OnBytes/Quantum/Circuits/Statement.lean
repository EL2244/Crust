import MoulinHelped.Adaptive.OnBytes.Statement
import MoulinMajority.Adaptive.Signer
import MoulinHelped.Model.Bytes.UniformRelay
/-! # The key-only solvers on bytes as circuits

The bounds on bytes under corruption during the game name the forger, the finder of keys and the signer behind it, around the adversary over ideal channels
that the relay makes. The relay has private oracles for streams that give a stated dither or stated wide masks. They are not uniform, so that relay is no
reduction in the sense of `Common.Hop.Reduction`. The relay below keeps these streams in its state. It draws them in a classical step, once they are stated,
which is at a disclosure, at a fall or at a draw of its own, and a call of an oracle reads them as data. It has the distribution of the first relay. So each
solver has the distribution of the run of written layers, and around a quantum adversary it is a named circuit with four oracle calls for each of the
adversary's.

Calls of oracles are counted, and work is not, so a layer that searches would meet the same form, and a reader checks the layers' text. As written the work
passes the price of ML-DSA-65 at the printed sizes (by hand, at M = 2^64). Each honest call of the safe walks all dithers ever stated, eight cells each, and
searches the drawn streams for each cell, which is 8 M³ = 2^195 steps. A query scans up to about 2^77.5 stated points, which is 2^205.5 steps at 2^128 queries, and a query of
the PRF indexes two lists inside its scan of shown encapsulations, which is 2^205 at 2^39 places. So the
sizes stand only for indexed tables that fill new cells alone, and no claim writes that form. The simulator below has the work that `Adaptive/Statement`
names at 2^64 batches among 128 parties. The premises here allow at most 2^61.7 such batches, and if its count grows with their square it passes the price of a
quantum attack (2^164.3) from about 2^56 batches on at the latest (an estimate from a lower bound). Its draws of tables pass that price earlier, from about 2^16
committees of 128 at 2^64 moves, unless they are lazy. The data that a call reads lie in quantum-accessible memory and grow with the moves, with no cap stated.

The draw of the streams is uniform among those that give the stated values, and among all streams if none does. Rejection is not feasible for it. The draw
for a dither is that of the static relay, for which `MoulinMajority/Counted` has an exact sampler with tables of 2^96.4 steps. The proof of
`MoulinMajority/Adaptive/OnBytes/Counted` has one for wide masks in majority Moulin, on the same tables. No claim ties them to this relay. The coins that give ρ and exact Gaussians are drawn with no error. The private oracles are random functions on byte strings, so a
circuit that must compute them assumes a quantum-secure pseudorandom function in their place, at a term that no bound has. One answer may be a stream of
2^25 bytes. The count for a move holds the most places of one host, since a fall is one move. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Circuits
open Classical Shared.Games Moulin.Proof Common MoulinMajority.Reduction
open Common (Layer)
open Moulin.Proof.Chain (Written)
open MoulinHelped.UniformRelay (kinds)
variable {G : Setup} {α : Type}

/-- The streams that have been drawn, each under the cell of the first relay that holds them. -/
abbrev DrawnStreams := List (Sigma Cell.Ans)
/-- The private oracles: the tables of the hash functions, and the streams at points under hidden secrets. -/
inductive UniformCell | pub (f : Fun) | own (x : Place)
/-- An answer of a public function, or a stream. -/
abbrev UniformCell.Ans : UniformCell → Type | pub f => f.Ans | own _ => Stream
/-- Each private oracle is uniform. -/
def UniformCell.law : (c : UniformCell) → PMF c.Ans | pub f => f.law | own _ => unif _
/-- Code on these oracles. -/
abbrev OnCells := Prog UniformCell UniformCell.Ans
/-- The streams that give stated values: those drawn before, or a new draw. -/
def streams (c : Cell) (H : DrawnStreams) : OnCells (c.Ans × DrawnStreams) :=
  (H.dlookup c).elim ((fun v => (v, ⟨c, v⟩ :: H)) <$> sample c.law) fun v => pure (v, H)
/-- A call of the first relay's private oracles, within an honest step. -/
def cell : (c : Cell) → DrawnStreams → OnCells (c.Ans × DrawnStreams)
  | .pub f, H => (·, H) <$> call (UniformCell.pub f) | .own x, H => (·, H) <$> call (UniformCell.own x) | c, H => streams c H
/-- The same within a call of an oracle, with no draw. -/
def read (H : DrawnStreams) : (c : Cell) → OnCells c.Ans
  | .pub f => call (UniformCell.pub f) | .own x => call (UniformCell.own x)
  | .dither y r d => pure ((H.dlookup (.dither y r d)).getD 0) | .wide c v => pure ((H.dlookup (.wide c v)).getD 0)
/-- The cells of the stated dithers and wide masks. -/
def due (s : HiddenStore G) : List Cell := s.fixed.filterMap fun
  | (_, .dither y r d, _) => some (.dither y r d) | (_, .wide c v, _) => some (.wide c v) | _ => none
/-- Draws the streams that are due. -/
def fill : List Cell → DrawnStreams → OnCells DrawnStreams | [], H => pure H | x :: l, H => do fill l (← streams x H).2
variable (k : Kit G)
/-- A call of an oracle reads the state. Any other call is the first relay's step, followed by the draws that are due. -/
def answer : (x : SecretCall G) → HiddenStore G × DrawnStreams → OnCells (x.Reply × HiddenStore G × DrawnStreams)
  | .ask f, s => (·, s) <$> (s.1.ask f).via (read s.2)
  | x, s => do let (y, H) ← (s.1.answer k x).serve cell s.2; pure (y.1, y.2, ← fill (due y.2) H)
/-- The relay with uniform private oracles. -/
def evenRelay (α : Type) : Layer (Party G → Bytes) (Beneath G) α Unit (Act.Reply (G := G)) α where
  σ := (HiddenStore G × DrawnStreams) × Owners G
  Z := UniformCell
  V := UniformCell.Ans
  ν := UniformCell.law
  first _ := (fun y => (y.1, (y.2, []), [], [])) <$> HiddenStore.first k
  host
    | .inl x, s => (fun r => (r.1, s.1, r.2)) <$> (x.pass s.2).via fun y => .ask (.inl y) .ret
    | .inr x, s => (fun r => (r.1, r.2, s.2)) <$> (answer k x s.1).via fun y => .ask (.inr y) .ret
  last a _ := pure a
/-- The layers between the adversary on bytes and the game over ideal channels. -/
abbrev reducer (α : Type) := (wire k α).comp ((vault true (Party G → Bytes) α).comp (evenRelay k α))
/-- What a call of an oracle reads of the relay's safe: the disclosed names, the stated values, the opened calls of the source, the encapsulations with
their secrets and the numbers of those that are shown, and the pair keys that are shown. -/
def storeData (s : HiddenStore G) := (s.disclosed, s.fixed, s.opened, s.cts, s.caps, s.shownKems, s.shownPairs)

/-- Under each caller and each host the two relays have one distribution. -/
def SameLaw : Prop := ∀ (G : Setup) (k : Kit G) (α : Type) B, Quantum.Same ((relay k α).run B ()) ((evenRelay k α).run B ())
/-- The solver F has the distribution of the run of L under each host. That run answers a call of an oracle with at most two calls, and makes at most
w (M + 2) calls of its own for M moves, counted over all moves together, since a fall makes the calls of the rounds of four that close at it. -/
def IsAlgorithm {I' Q' β T : Type} {R' : Q' → Type} (L : Layer (Party G → Bytes) (ByteMove.Reply (G := G)) α I' R' β) (o' : Q' → Bool)
    (F : ByteAdversary G α → I' → Prog Q' R' β) (data : L.σ → T) (fits : T → Prop) (w : ℕ) : Prop :=
  (∀ A i, Quantum.Same (F A i) (L.run A i)) ∧ ∃ ans, Hop.Reduction L ByteMove.isOra o' L.run data fits ans kinds 2 w 4
/-- The forger and the finder of keys. Their data are those of the safe, the drawn streams, the matrix, the coins of the seed and the written points. -/
def Solvers : Prop := ∀ (G : Setup) (k : Kit G) κ, k.Ok → let w := 2 ^ 22 + (2 ^ 17 + (Finset.univ.sup fun h => (k.places h).card) + 1) * 4522
  (∀ all, IsAlgorithm ((reducer k Win).comp (forgingFalls G all κ)) (fun _ => true) (fun A => forgerFalls G all κ (reduced (k := k) A))
    (fun s => ((storeData s.1.2.2.1.1, s.1.2.2.1.2), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set)) (Written G.caps ·.2.2.2.2) w) ∧
  IsAlgorithm ((reducer k Win).comp (findingFalls G κ)) (fun _ => true) (fun A => KeyOnly.finder G.caps (seenFrom G true κ (reduced (k := k) A)))
    (fun s => ((storeData s.1.2.2.1.1, s.1.2.2.1.2), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set)) (Written G.caps ·.2.2.2.2) w
/-- The second solver for secrecy: the finder, with a last step that signs (`MoulinMajority/Adaptive/Signer`). The count allows 2^18 + 2 further calls for each move,
where the code makes them once. -/
def Signer : Prop := ∀ (G : Setup) (k : Kit G) κ pre, k.Ok → let w := 2 ^ 22 + (2 ^ 17 + (Finset.univ.sup fun h => (k.places h).card) + 1) * 4522
  IsAlgorithm (MoulinMajority.Adaptive.thenSigning ((reducer k Win).comp (findingFalls G κ)) pre) (fun _ => true) (fun A => signerFalls G κ (reduced (k := k) A) pre)
    (fun s => ((storeData s.1.1.2.2.1.1, s.1.1.2.2.1.2), (), (), (s.1.2.2.2.1.1, s.1.2.2.2.1.2.1), s.1.2.2.2.2.set)) (Written G.caps ·.2.2.2.2) (w + (2 ^ 18 + 2))
end MoulinHelped.Adaptive.OnBytes.Circuits
