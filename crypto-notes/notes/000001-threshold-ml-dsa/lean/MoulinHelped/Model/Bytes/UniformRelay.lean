import MoulinHelped.Model.Bytes.Further
import MoulinHelped.Model.Bytes.ManyKeys
import MoulinHelped.Model.Solvers
/-! # The solvers on bytes, with uniform private oracles

The relay of the reduction on bytes has private oracles for streams that give a stated dither. They are not uniform,
so that relay is no reduction in the sense of Common.Hop. The relay below keeps these streams in its state. It draws
them in a classical step, once their seed is disclosed or at a first read by an honest step, and a call of an oracle
reads them as data. It has the distribution of the first relay. The draw is uniform among the streams that give the
stated values, and among all streams if none does. Its work is not counted here: rejection is not feasible, and Counted has an exact sampler. Lists stand
for indexed tables, and as written each step reads them whole. -/
open MoulinMajority.Reduction MoulinHelped.Clean MoulinHelped.ManyKeys
noncomputable section
namespace MoulinHelped.UniformRelay
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common (Layer)
open Common.Hop (Flat)
open Moulin.Proof.Box (X)
open Moulin.Proof.Chain (Written)
variable {G : Setup} {α : Type}

/-- The number of a seed with the parts after it, the parameter row and the stated dither. -/
abbrev DitherKey := (ℕ × Bytes) × Row × Pair
/-- The streams that have been drawn. -/
abbrev DrawnStreams := List (DitherKey × (Fin 8 → Stream))
/-- The private oracles: the tables of the hash functions, and the streams at points under hidden secrets. -/
inductive UniformCell | pub (f : Fun) | own (x : Place)
abbrev UniformCell.Ans : UniformCell → Type | pub f => f.Ans | own _ => Stream
/-- Each private oracle is uniform. -/
def UniformCell.law : (c : UniformCell) → PMF c.Ans | pub f => f.law | own _ => unif _
abbrev OnCells := Prog UniformCell UniformCell.Ans
/-- The streams that give stated values: those drawn before, or a new draw. -/
def streams (x : DitherKey) (H : DrawnStreams) : OnCells ((Fin 8 → Stream) × DrawnStreams) := (H.lookup x).elim
  ((fun v => (v, H ++ [(x, v)])) <$> sample (Cell.law (.dither x.1 x.2.1 x.2.2))) fun v => pure (v, H)
/-- A call of the first relay's private oracles, within an honest step. -/
def cell : (c : Cell) → DrawnStreams → OnCells (c.Ans × DrawnStreams)
  | .pub f, H => (·, H) <$> call (UniformCell.pub f) | .own x, H => (·, H) <$> call (UniformCell.own x) | .dither y r d, H => streams (y, r, d) H
/-- The same within a call of an oracle, with no draw. -/
def read (H : DrawnStreams) : (c : Cell) → OnCells c.Ans
  | .pub f => call (UniformCell.pub f) | .own x => call (UniformCell.own x) | .dither y r d => pure ((H.lookup (y, r, d)).getD 0)
/-- The stated values under seeds that are disclosed. -/
def due (s : HiddenStore G) : List DitherKey := s.fixed.filterMap fun
  | (x, .dither y r d, _) => if x.2.1 ∈ s.disclosed.map (·.1) then some (y, r, d) else none | _ => none
/-- Draws the streams that are due. -/
def fill : List DitherKey → DrawnStreams → OnCells DrawnStreams | [], H => pure H | x :: l, H => do fill l (← streams x H).2
variable (k : Kit G)
/-- A call of an oracle reads the state. Any other call is the first relay's step, followed by the draws that are due. -/
def answer : (x : SecretCall G) → HiddenStore G × DrawnStreams → OnCells (x.Reply × HiddenStore G × DrawnStreams)
  | .ask f, s => (·, s) <$> (s.1.ask f).via (read s.2)
  | x, s => do let (y, H) ← (s.1.answer k x).serve cell s.2; pure (y.1, y.2, ← fill (due y.2) H)
/-- The relay with uniform private oracles. -/
def relay (α : Type) : Layer (Party G → Bytes) (Beneath G) α Unit (Move.Reply (G := G)) α where
  σ := HiddenStore G × DrawnStreams
  Z := UniformCell
  V := UniformCell.Ans
  ν := UniformCell.law
  first _ := (fun y => (y.1, y.2, [])) <$> HiddenStore.first k
  host
    | .inl (.move x), s => .ask (.inl x) fun y => .ret (y, s)
    | .inl (.reply c r p ..), s => .ask (.inl (.reply c r p)) fun y => .ret (y, s)
    | .inl (.next c r p), s => .ask (.inl (.online (.next c r p))) fun y => .ret (y, s)
    | .inl (.fastSign c ts msg x), s => .ask (.inl (.online (.fastSign c ts msg x))) fun y => .ret (y, s)
    | .inl (.fastNext c r x), s => .ask (.inl (.online (.fastNext c r x))) fun y => .ret (y, s)
    | .inr x, s => (answer k x s).via fun y => .ask (.inr y) .ret
  last a _ := pure a
/-- The layers between the adversary on bytes and the game over ideal channels. -/
abbrev reducer (α : Type) := (wire k α).comp ((vault true (Party G → Bytes) α).comp (relay k α))
/-- Under each caller and each host the two relays have one distribution. -/
def SameLaw : Prop := ∀ (G : Setup) (k : Kit G) (α : Type) B, Quantum.Same ((MoulinHelped.relay k α).run B ()) ((relay k α).run B ())

variable {I' Q' β T : Type} {R' : Q' → Type}
/-- The types of the answers of all oracles. -/
def kinds : List Type := [Out, Mat, Weights, Dig, Stream]
/-- The solver F has the distribution of the run of L. The routine of L reads data alone and makes at most two calls, a
message costs at most w calls, and the private oracles are uniform. -/
def Shape (L : Layer (Party G → Bytes) (ByteMove.Reply (G := G)) α I' R' β) (o' : Q' → Bool) (F : ByteAdversary G α → I' → Prog Q' R' β)
    (data : L.σ → T) (fits : T → Prop) (w : ℕ) : Prop :=
  (∀ A i, Quantum.Same (F A i) (L.run A i)) ∧ (∃ c, c 1 = 2 ∧ Hop.Shaped L ByteMove.isOra o' data fits c w 1 False) ∧
  Flat L.ν ∧ ∀ z, L.V z ∈ kinds
/-- The answers of the oracles have finite types. -/
def Small (G : Setup) : Prop := (∀ β ∈ kinds, Finite β) ∧ ∀ x : ByteMove G, x.isOra → x.Reply ∈ kinds
/-- The forger, the finder of keys, the solvers of MLWE and SelfTargetMSIS and the solver against ML-KEM with many keys
have this shape, the last for each last step with at most 1,024 calls, which leaves out the test of key consistency.
Their data are the disclosed secrets, the stated values, the drawn streams, the matrix, the coins of the seed and the
written points. -/
def Shapes : Prop := ∀ (G : Setup) (k : Kit G), k.Ok → let C := G.caps; let w := 2 ^ 40 + (2 ^ 30 + 1) * 4522; Small G ∧
  (∀ κ all, Shape ((reducer k Win).comp (KeyOnly.forging G all κ)) (fun _ => true)
      (fun A => KeyOnly.forger C (KeyOnly.inner G all κ (reduced (k := k) A)))
      (fun s => ((ByteMove.storeData s.1.2.2.1, s.1.2.2.2), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set)) (Written C ·.2.2.2.2) w ∧
    Shape ((reducer k Win).comp (KeyOnly.finding G all κ)) (fun _ => true)
      (fun A => KeyOnly.finder C (KeyOnly.inner G all κ (reduced (k := k) A)))
      (fun s => ((ByteMove.storeData s.1.2.2.1, s.1.2.2.2), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set)) (Written C ·.2.2.2.2) w) ∧
  (∀ κ, Shape ((reducer k Win).comp ((simulator G).comp ((oneKey C κ).comp ((keyFree C).comp (toMLWE C))))) (fun _ => false)
      (fun A => (toMLWE C).run (Clean.inner G κ (reduced (k := k) A)))
      (fun s => ((ByteMove.storeData s.1.2.2.1, s.1.2.2.2), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set)) (Written C ·.2.2.2.2) w ∧
    Shape ((reducer k Win).comp ((simulator G).comp ((oneKey C κ).comp ((keyFree C).comp (toSelfTarget C))))) (fun _ => true)
      (fun A => (toSelfTarget C).run (Clean.inner G κ (reduced (k := k) A)))
      (fun s => ((ByteMove.storeData s.1.2.2.1, s.1.2.2.2), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set)) (Written C ·.2.2.2.2) w) ∧
  ∀ (α : Type) (last : α → State G → X Bool), (∀ a s, Law.Calls (fun _ => true) (last a s) 1024) →
    Shape ((above k last).comp ((safe k false).comp (toMany k))) (fun _ => false)
      (fun A => (toMany k).run ((safe k false).run ((above k last).run A))) (fun _ => ()) (fun _ => True) (2 ^ 40)
/-- The last steps of the claims on forgery and secrecy make at most 1,024 calls. That of key consistency has no fixed count, and
Algorithms has a form for it. -/
def LastSteps : Prop := ∀ (G : Setup) onMu o (s : State G), Law.Calls (fun _ => true) (adversaryWins onMu o s) 1024 ∧
  ∀ all, Law.Calls (fun _ => true) (KeyOnly.stock all onMu o s) 1024
def Claims : Prop := SameLaw ∧ Shapes ∧ LastSteps
end MoulinHelped.UniformRelay
