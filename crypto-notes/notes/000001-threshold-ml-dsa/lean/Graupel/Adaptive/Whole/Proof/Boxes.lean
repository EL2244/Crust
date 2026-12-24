import Common.Hops.Statement.Boxes
import Graupel.Adaptive.Whole.Statement.Masks
/-! # Graupel under adaptive corruption: three pairs of small games, on pads, on the gate and on coins -/
noncomputable section
namespace Graupel.Falls
open Classical Finset Function Common Graupel.Proof
open Common (Game)
variable {Z : Type} {V : Z → Type}

/-! ## Pads -/
namespace Pad
/-- The inputs with their names and signers, and the group of pads. -/
structure Setup where
  (X M G : Type) [group : AddCommGroup G] [finite : Fintype G] (name : X → M) (set : X → Finset Party)
attribute [instance] Setup.group Setup.finite
variable (S : Setup)
/-- The pad of one signer, the pads of all honest signers, the pad of one pair, a corruption, and a signer that goes out. -/
inductive Call | pad (x : S.X) (j : Party) | all (x : S.X) | edge (n : S.M) (i k : Party) | mark (i : Party) | drop (x : S.X) (i : Party)
abbrev Call.Reply : Call S → Type | pad .. | edge .. => S.G | all _ => Party → S.G | mark _ | drop .. => Unit
/-- The record after a call. -/
def Call.step : Call S → Book S.X → Book S.X
  | pad x j, b => b.send S.name S.set x j | all x, b => b.all S.name S.set x | edge n i k, b => b.edge S.name S.set n i k
  | mark i, b => b.mark i | drop x i, b => b.drop S.set x i
abbrev Cell := S.M × Party × Party
variable (cell : Cell S → Prog Z V S.G)
/-- Pads are read from a table. -/
def realHost : (x : Call S) → Book S.X → Prog Z V (x.Reply × Book S.X)
  | .pad x j, b => (·, (Call.pad x j).step S b) <$> Up.among cell (S.name x) (S.set x) j
  | .all x, b => (·, (Call.all x).step S b) <$> each 128 fun j =>
      if j ∈ (b.touch S.name S.set x).honest S.set x then Up.among cell (S.name x) (S.set x) j else pure 0
  | .edge n i k, b => (·, (Call.edge n i k).step S b) <$> cell (n, i, k)
  | .mark i, b => pure ((), b.mark i)
  | .drop x i, b => pure ((), b.drop S.set x i)
/-- The record, the pads of pairs that were solved, and each sender's pads with the signers that are not out. -/
structure State where (book : Book S.X) (edge : Cell S → Option S.G) (inner : S.X → Party → S.G)
/-- The pad of a pair. -/
def State.read {S : Setup} (s : State S) (cell : Cell S → Prog Z V S.G) (z : Cell S) : Prog Z V S.G := (s.edge z).elim (cell z) pure
/-- A pad among honest signers is uniform, but for the last one, which makes them add up to 0. When a signer goes out,
its pads with the honest signers are uniform but for one, which is solved. -/
def idealHost : (x : Call S) → State S → Prog Z V (x.Reply × State S)
  | .pad x j, s => let b := s.book.touch S.name S.set x; let H := b.honest S.set x; do
      let y ← if b.Last S.set x j then pure (-∑ k ∈ H.erase j, s.inner x k) else sample (unif S.G)
      (fun t => (y + t, { s with book := (Call.pad x j).step S s.book, inner := update s.inner x (update (s.inner x) j y) })) <$>
        Up.among (s.read cell) (S.name x) (insert j (b.out x)) j
  | .all x, s => let b := s.book.touch S.name S.set x; let H := b.honest S.set x; let j := H.min.getD 0; do
      let u ← sample (unif (Party → S.G))
      let t ← each 128 fun k => if k ∈ H then Up.among (s.read cell) (S.name x) (insert k (b.out x)) k else pure 0
      let y := update u j (-∑ k ∈ H.erase j, u k)
      pure (fun k => if k ∈ H then y k + t k else 0, { s with book := (Call.all x).step S s.book, inner := update s.inner x y })
  | .edge n i k, s => (·, { s with book := (Call.edge n i k).step S s.book }) <$> s.read cell (n, i, k)
  | .mark i, s => pure ((), { s with book := s.book.mark i })
  | .drop x i, s => let H := (s.book.honest S.set x).erase i; let j := H.min.getD 0; do
      let u ← if i ∈ s.book.sent x then pure (s.inner x i)
        else if s.book.Last S.set x i then pure (-∑ k ∈ H, s.inner x k) else sample (unif S.G)
      (fun e => let e := update e j (Up.signed i j (u - ∑ k ∈ H.erase j, Up.signed i k (e k)))
        ((), { book := s.book.drop S.set x i
               edge := fun z => if z.1 = S.name x ∧ z.2.1 = i ∧ z.2.2 ∈ H ∧ i < z.2.2 then some (e z.2.2)
                 else if z.1 = S.name x ∧ z.2.2 = i ∧ z.2.1 ∈ H ∧ z.2.1 < i then some (e z.2.1) else s.edge z
               inner := update s.inner x fun k => s.inner x k + Up.signed i k (e k) })) <$> sample (unif (Party → S.G))
def real : Game Unit (Call.Reply S) Bool :=
  Hop.box (V := fun _ : Cell S => S.G) (fun _ => unif S.G) .start (realHost S call) (¬ ·.bad)
def ideal : Game Unit (Call.Reply S) Bool :=
  Hop.box (V := fun _ : Cell S => S.G) (fun _ => unif S.G) ⟨.start, fun _ => none, 0⟩ (idealHost S call) (¬ ·.book.bad)
/-- Pairwise pads show nothing but a sum of 0, under corruptions in any order. -/
def Uniform : Prop := ∀ S B, (real S).chance B ≤ (ideal S).chance B
end Pad

/-! ## The gate -/
namespace Gate
/-- A call of the gate's oracle, a read of a gate value, a message with its openers r, and an opener that is freed. -/
inductive Call
  | ask (d : Digest) (i : Party) (κ : Key) (a : Attempt) | edge (e : Edge)
  | send (d : Digest) (i : Party) (P : Finset Party) (I : Finset Attempt) (r : Attempt → Opener)
  | free (d : Digest) (i : Party) (a : Attempt) (o : Opener)
abbrev Call.Reply : Call → Type | ask .. => Opener | edge _ => Key | send .. => ByAttempt Opener × ByParty Key | free .. => Unit
def Call.isAsk : Call → Bool | ask .. => true | _ => false
def Call.isSend : Call → Bool | send .. => true | _ => false
/-- The record of the real game: the values that were shown, the signer set and the true openers of each message that
waits, the freed openers, the messages sent, and a flag for a call out of order. -/
structure Record where
  (read : Edge → Bool) (star : Digest → Party → Option (Finset Party × ByAttempt Opener)) (freed : Digest → Party → ByAttempt Opener)
  (sent : List (Digest × Party)) (bad : Bool)
def Record.start : Record := ⟨fun _ => false, fun _ _ => none, fun _ _ _ => none, [], false⟩
/-- The value at e is shown. If it is the last one for the key of a message that waits, the true openers must have been
freed. -/
def Record.show (s : Record) (e : Edge) : Record := if s.read e then s else
  { s with read := update s.read e true
           bad := s.bad || decide (∃ y ∈ s.star e.2.1 e.2.2, (∃ j ∈ y.1.erase e.2.2, e = edgeOf e.2.1 e.2.2 j ∧
             ∀ k ∈ (y.1.erase e.2.2).erase j, s.read (edgeOf e.2.1 e.2.2 k)) ∧ ∃ a, (y.2 a).isSome ∧ s.freed e.2.1 e.2.2 a ≠ y.2 a) }
variable (value : Edge → Prog Z V Key) (mask : Digest × Party × Key × Attempt → Prog Z V Opener)
/-- The gate of Protocol on tables, with the record. -/
def realHost : (x : Call) → Record → Prog Z V (x.Reply × Record)
  | .ask d i κ a, s => (·, s) <$> mask (d, i, κ, a)
  | .edge e, s => (·, s.show e) <$> value e
  | .send d i P I r, s => do
      let own ← each 128 fun j => if j ∈ P.erase i then some <$> value (edgeOf d i j) else pure none
      let others ← each 128 fun j => if j ∈ P.erase i then some <$> value (edgeOf d j i) else pure none
      let κ := ((List.finRange 128).filterMap own).foldl xor 0
      let m ← each 56 fun a => if a ∈ I then (fun u => some (xor (r a) u)) <$> mask (d, i, κ, a) else pure none
      let s := { s with sent := (d, i) :: s.sent, bad := s.bad || decide ((d, i) ∈ s.sent) }
      let s := if ∃ j ∈ P.erase i, ¬ s.read (edgeOf d i j) then
          { s with star := update s.star d (update (s.star d) i (some (P, fun a => if a ∈ I then some (r a) else none))) }
        else { s with bad := s.bad || decide (∃ a ∈ I, s.freed d i a ≠ some (r a)) }
      pure ((m, others), (P.erase i).sort.foldl (fun s j => s.show (edgeOf d j i)) s)
  | .free d i a o, s => pure ((), { s with
      freed := update s.freed d (update (s.freed d) i (update (s.freed d i) a (some o))), bad := s.bad || (s.freed d i a).isSome })
/-- The gate with late keys, which does not read r. -/
def lateHost (cell : Cell → Prog Z V Opener) : (x : Call) → State → Prog Z V (x.Reply × State)
  | .ask d i κ a, s => (·, s) <$> s.ask cell d i κ a
  | .edge e, s => sample (s.edge e)
  | .send d i P I _, s => s.send cell d i P I
  | .free d i a o, s => pure ((), s.free d i a o)
def real : Game Unit Call.Reply Bool :=
  Hop.box (V := Two (fun _ : Edge => Key) fun _ : Digest × Party × Key × Attempt => Opener) (laws (fun _ => unif Key) fun _ => unif Opener)
    .start (realHost (fun e => call (Sum.inl e)) fun z => call (Sum.inr z)) (¬ ·.bad)
def late : Game Unit Call.Reply Bool :=
  Hop.box (V := fun _ : Cell => Opener) (fun _ => unif Opener) .start (lateHost call) fun _ => True
/-- A key is hidden until its last value is shown. The caller makes n calls of the oracle and sends m messages, each of
which reads the oracle at most 56 times. -/
def Bound : Prop := ∀ B (n m : ℕ), Law.Calls Call.isAsk (B ()) n → Law.Calls Call.isSend (B ()) m →
  real.chance B ≤ late.chance B + (n + 56 * m) / 2 ^ 256
end Gate

/-! ## Coins -/
namespace Toss
/-- The points of the coin's oracle with their keys and their at most 128 pieces, and a cap on drawn pieces. -/
structure Setup where (X K : Type) (key : X → K) (pieces : X → List Digest) (cap : ℕ)
variable (S : Setup)
/-- A call of the oracle, which says if a new coin is due, or the draw of a piece. -/
inductive Call | ask (p : S.X) (due : Bool) | draw
def Call.isAsk {S : Setup} : Call S → Bool | ask .. => true | draw => false
/-- The points of plain calls and of calls that were due, the number of draws, whether a piece was among the first 128
pieces of an earlier plain call, and a flag for a point with both kinds of calls or a key that was due twice. -/
structure Record where (plain due : List S.X) (draws : ℕ) (hit bad : Bool)
def Record.start : Record S := ⟨[], [], 0, false, false⟩
variable {S}
def Record.ask (s : Record S) (p : S.X) : Bool → Record S
  | false => { s with plain := p :: s.plain, bad := s.bad || decide (p ∈ s.due) }
  | true => { s with due := p :: s.due, bad := s.bad || decide (p ∈ s.plain ∨ ∃ p' ∈ s.due, S.key p' = S.key p) }
def Record.draw (s : Record S) (u : Digest) : Record S :=
  { s with draws := s.draws + 1, hit := s.hit || decide (s.draws < S.cap ∧ ∃ p ∈ s.plain, u ∈ (S.pieces p).take 128) }
variable (S) (base : S.X → Prog Z V Digest)
/-- A coin that is due comes from fresh, if it is given. -/
def host (fresh : Option (S.K → Digest → Prog Z V Digest)) : (x : Call S) → Record S → Prog Z V (Digest × Record S)
  | .ask p due, s => (·, s.ask p due) <$> match fresh, due with
    | some f, true => sample (unif Digest) >>= f (S.key p)
    | _, _ => base p
  | .draw, s => (fun u => (u, s.draw u)) <$> sample (unif Digest)
def real : Game Unit (fun _ : Call S => Digest) Bool :=
  Hop.box (V := fun _ : S.X => Digest) (fun _ => unif Digest) (.start S) (host S call none) fun s => s.bad → s.hit
def ideal : Game Unit (fun _ : Call S => Digest) Bool :=
  Hop.box (V := fun _ : S.X ⊕ S.K × Digest => Digest) (fun _ => unif Digest) (.start S)
    (host S (fun p => call (Sum.inl p)) (some fun k u => call (Sum.inr (k, u)))) (¬ ·.bad)
/-- A coin that is due is fresh, unless a piece was guessed. -/
def Bound : Prop := ∀ S B (n : ℕ), Law.Calls Call.isAsk (B ()) n → (real S).chance B ≤ (ideal S).chance B + S.cap * (128 * n) / 2 ^ 512
end Toss
end Graupel.Falls
