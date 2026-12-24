import MoulinMajority.Adaptive.Counted.Proof.Stored
import MoulinMajority.Adaptive.OnBytes.Counted.Statement
import MoulinMajority.Adaptive.OnBytes.Quantum.Circuits.Statement
/-! # The stored forms of the relay and of the steps below it

The relay keeps the streams that it has drawn for stated dithers and wide masks, and the raw stream at each point whose draws are stated. It
draws them in the step that states them. The steps are those of the stored simulator, with no front. -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Stored
open Classical Shared.Games Moulin.Proof Common
open Common (Layer Nothing)
open Circuits (DrawnStreams UniformCell OnCells streams)
variable {G : Setup} {α : Type}

structure Memo where (drawn : DrawnStreams := []) (raw : Place → Option Stream := fun _ => none)
/-- A call of the first relay's private oracles, within an honest step. -/
def cell : (c : Cell) → Memo → OnCells (c.Ans × Memo)
  | .pub f, m => (·, m) <$> call (UniformCell.pub f)
  | .own x, m => (·, m) <$> (m.raw x).elim (call (UniformCell.own x)) pure
  | c, m => (fun y => (y.1, { m with drawn := y.2 })) <$> streams c m.drawn
/-- What is known at a private point: its whole stream, or its first bytes. -/
def known (s : HiddenStore G) (m : Memo) (x : Place) : Option (Stream ⊕ Bytes) := match s.fixed.lookup x, m.raw x with
  | some (.draws n v, _), u => u.map fun u => .inl (u.fill n v)
  | some (.dither y r d, j), _ => some (.inl (Moulin.Engine.nth ((m.drawn.dlookup (.dither y r d)).getD 0) j))
  | some (.wide c v, j), _ => some (.inl (Moulin.Engine.nth ((m.drawn.dlookup (.wide c v)).getD 0) j))
  | some (.head b, _), u => some (u.elim (.inr b) fun u => .inl (headed u b))
  | none, u => u.map .inl
/-- Each stated draw has its raw stream, and each stated dither and wide mask has its streams. -/
def Filled (s : HiddenStore G) (m : Memo) : Prop := ∀ e ∈ s.fixed, match e.2.1 with
  | .draws .. => m.raw e.1 ≠ none | .dither y r d => m.drawn.dlookup (.dither y r d) ≠ none | .wide c v => m.drawn.dlookup (.wide c v) ≠ none
  | .head _ => True

/-- The private oracle that a query reads. -/
def target (s : HiddenStore G) : Fun → UniformCell
  | .g w y => match s.opened.find? fun x => w = label "source" ∧ encode [x.1] <+: y with
    | some x => .own (3, x.2, w, y.drop (encode [x.1]).length)
    | none => match s.disclosed.find? fun p => w ≠ label "audit" ∧ encode [p.2] <+: y with
      | some x => .own (2, x.1, w, y.drop (encode [x.2]).length) | none => .pub (.g w y)
  | .prf key w y => match (if w = label "pair" then (s.kemOf key y).map (0, ·) else (s.shownPairs.find? (·.2 = key)).map (1, ·.1)) with
    | some x => .own (x.1, x.2, w, y) | none => .pub (.prf key w y)
  | f => .pub f
def own (s : HiddenStore G) (m : Memo) (x : Place) : OnCells Stream :=
  (known s m x).elim (call (UniformCell.own x)) (Sum.elim pure fun b => (headed · b) <$> call (UniformCell.own x))
/-- A query draws nothing and leaves the state as it is. -/
def ask (s : HiddenStore G) (m : Memo) : (f : Fun) → OnCells f.Ans
  | .hash y => call (UniformCell.pub (.hash y))
  | .g w y => match target s (.g w y) with | .own x => own s m x | .pub _ => call (UniformCell.pub (.g w y))
  | .prf key w y => match target s (.prf key w y) with | .own x => own s m x | .pub _ => call (UniformCell.pub (.prf key w y))
/-- The statements less the draws that have no raw stream. No state that is reached has such draws. -/
def trimmed (s : HiddenStore G) (m : Memo) : HiddenStore G :=
  { s with fixed := s.fixed.filter fun e => e.2.1 matches .draws .. → m.raw e.1 ≠ none }
/-- Draws what a new statement needs. -/
def keep (m : Memo) : Place × Stated × ℕ → OnCells Memo
  | (x, .draws .., _) => (fun y => { m with raw := Function.update m.raw x (some y.1) }) <$> cell (.own x) m
  | (_, .dither y r d, _) => (·.2) <$> cell (.dither y r d) m
  | (_, .wide c v, _) => (·.2) <$> cell (.wide c v) m
  | (_, .head _, _) => pure m
variable (k : Kit G)
def answer : (x : SecretCall G) → HiddenStore G × Memo → OnCells (x.Reply × HiddenStore G × Memo)
  | .ask f, s => (·, s) <$> ask s.1 s.2 f
  | x, (s, m) => let s := trimmed s m
    do let (y, m) ← (s.answer k x).serve cell m; pure (y.1, y.2, ← (y.2.fixed.drop s.fixed.length).foldlM keep m)
@[reducible] def relay (α : Type) : Layer (Party G → Bytes) (Beneath G) α Unit (Act.Reply (G := G)) α where
  σ := (HiddenStore G × Memo) × Owners G
  Z := UniformCell
  V := UniformCell.Ans
  ν := UniformCell.law
  first _ := (fun y => (y.1, (y.2, {}), [], [])) <$> HiddenStore.first k
  host
    | .inl x, s => (fun r => (r.1, s.1, r.2)) <$> (x.pass s.2).via fun y => .ask (.inl y) .ret
    | .inr x, s => (fun r => (r.1, r.2, s.2)) <$> (answer k x s.1).via fun y => .ask (.inr y) .ret
  last a _ := pure a
/-- The two relays have one distribution. -/
def RelayLaw : Prop := ∀ (α : Type) B, Quantum.Same ((OnBytes.relay k α).run B ()) ((relay k α).run B ())
/-- A second fall of a host shows nothing. The wire makes no such call. -/
def once : (x : SecretCall G) → HiddenStore G × Memo → OnCells (x.Reply × HiddenStore G × Memo)
  | .fall h set pads, s => if h ∈ s.1.down then pure (⟨0, [], [], []⟩, s) else answer k (.fall h set pads) s
  | x, s => answer k x s
@[reducible] def guarded (α : Type) : Layer (Party G → Bytes) (Beneath G) α Unit (Act.Reply (G := G)) α :=
  { relay k α with host := fun
    | .inl x, s => (fun r => (r.1, s.1, r.2)) <$> (x.pass s.2).via fun y => .ask (.inl y) .ret
    | .inr x, s => (fun r => (r.1, r.2, s.2)) <$> (once k x s.1).via fun y => .ask (.inr y) .ret }
/-- Under the wire and the vault the guard changes nothing. -/
def OnceLaw : Prop := ∀ (α : Type) (A : ByteAdversary G α), let B := (vault true (Party G → Bytes) α).run ((wire k α).run A)
  Quantum.Same ((relay k α).run B ()) ((guarded k α).run B ())
/-- The wire behind the calls of Counted/Statement. -/
@[reducible] def wired (α : Type) : Layer (Party G → Bytes) (Counted.Call.Reply (G := G)) α (Party G → Bytes) (Vault.Reply (G := G)) α :=
  { wire k α with host := fun z s => (z.read.serve (Wires.answer k) s).via fun y => .ask (.inl y) .ret }
/-- A disclosure less the streams with parties outside the session. -/
def masked : (x : Act G) → Stand G → x.Reply → x.Reply
  | .move (.abort c), z, .disclosed keys d =>
    .disclosed (fun j => if ∃ a ∈ z.w.runs[c]?, j ∈ a.transcript.task.partyList ++ a.transcript.task.receiverList then keys j else 0) d
  | _, _, y => y
/-- The steps of the stored simulator. -/
@[reducible] def acts (G : Setup) (all : Bool) : Layer Unit (Act.Reply (G := G)) Win Unit (Adaptive.Stored.Note.Reply (G := G)) Box.Output :=
  { Adaptive.Stored.steps G all with
    host := fun x z => Adaptive.Stored.low ((fun r => (masked x z r.1, r.2)) <$> Adaptive.Stored.answer x z) }
/-- Around the wire, the vault and the relay, the stored steps over the book have the distribution of the simulator. -/
def ActsLaw : Prop := ∀ all (B : ByteAdversary G Win), G.Fit → Quantum.Same ((trimmedFalls G all).run (reduced (k := k) B) ())
  (((acts G all).comp (Adaptive.Stored.book G)).run (reduced (k := k) B) ())

/-! ## Streams by chunks -/
inductive Part | short | chunk (i : Fin (2 ^ 14))
abbrev Part.Ans : Part → Type | short => Dig | chunk _ => Counted.Chunk
def Part.law : (p : Part) → PMF p.Ans | short => unif _ | chunk _ => unif _
abbrev Parts (Z : Type) : Z × Part → Type := fun z => z.2.Ans
variable {Z : Type}
/-- The whole stream at z, and its first chunk followed by zeros. -/
def whole (z : Z) : Prog (Z × Part) (Parts Z) Stream :=
  (fun v i => v ⟨i / 2048, by omega⟩ (.ofNat 2048 i)) <$> each (2 ^ 14) fun i => call (R := Parts Z) (z, .chunk i)
def head (z : Z) : Prog (Z × Part) (Parts Z) Stream :=
  (fun (v : Counted.Chunk) i => if i.val < 2048 then v (.ofNat 2048 i) else 0) <$> call (R := Parts Z) (z, .chunk 0)
def way : (z : Bool × UniformCell) → Prog (UniformCell × Part) (Parts UniformCell) z.2.Ans
  | (_, .pub (.hash y)) => call (R := Parts UniformCell) (.pub (.hash y), .short)
  | (true, .pub (.g w y)) => whole (UniformCell.pub (.g w y)) | (true, .pub (.prf key w y)) => whole (UniformCell.pub (.prf key w y))
  | (true, .own x) => whole (UniformCell.own x)
  | (false, .pub (.g w y)) => head (UniformCell.pub (.g w y)) | (false, .pub (.prf key w y)) => head (UniformCell.pub (.prf key w y))
  | (false, .own x) => head (UniformCell.own x)
end MoulinMajority.Adaptive.OnBytes.Stored
