import MoulinMajority.Adaptive.Counted.Calls
/-! # What the front keeps, shows and cuts

The adversary of Adaptive/Counted/Statement reads each reply of the game with falls through a code of finite size. These claims say what it
gets. The list of runs that the front keeps is that of the game. A fall shows each stored share and each output. In each state that
tidy calls reach, the values of honest parties end before the places at which the codes end, and only the answer to abort is a
disclosure. So what the adversary reads fixes the reply but for the parts that the function cut removes.

No claim turns an adversary whose moves are not tidy into one whose moves are. Transcripts compare whole values, so a longer
vector makes a transcript that no tidy move makes. -/
noncomputable section
namespace MoulinMajority.Adaptive.Counted.Front
open Classical Finset Shared.Games Moulin.Proof Common Cost Cost.Val
open Cost.Data (code)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {β : Type}

/-- The runs of the game, each with its party and task. -/
def begun (z : Stand G) : List (Party G × Task G) := z.w.runs.map fun a => (a.party, a.transcript.task)
/-- The list that the front keeps is that of the game's runs, at the start and after each answer. -/
def Begun : Prop := ∀ G : Setup, begun (.init : Stand G) = [] ∧
  ∀ (x : Call G) (z : Stand G), Leaves (fun r => x.begun (begun z) r.1 = begun r.2) (z.answer x.act)

/-- Item i of a coded list. -/
def item (v : Val) (i : ℕ) : Val := (Val.snd^[i] v).fst
/-- The table v holds the first 2^22 values of x. -/
def Lays (v : Val) (x : Vals) : Prop := ∀ n < 2 ^ 22, v.get (num n).path = code (x n)
/-- A fall that passes shows each share that the party stored, beside its key, and each output of each of its runs after a commit
point. The list of outputs holds each name whose attempt lies below 32. -/
def ShowsShares : Prop := (∀ o : Output, (∀ τ, o ∈ [.nonce τ, .cross τ, .noise τ] → τ < 32) → o ∈ outputs) ∧
  ∀ (G : Setup) (z : Stand G) j b, z.May j → ∃ y, z.answer (Call.fall j).act = pure (y, z.without j) ∧
    let v := ((Call.fall j).shown b y).snd.snd.snd
    (∀ key x, (j, key, x) ∈ z.s.stored → ∃ i, (item v.snd i).fst = code key ∧ Lays (item v.snd i).snd x) ∧
    ∀ a ∈ z.s.runs, a.party = j → ∃ i, (item v.fst i).fst = num a.own.1 ∧
      ∀ k : Fin outputs.length, Lays (item (item v.fst i).snd k) (a.own.2 outputs[k])

/-! ## The values of honest parties are short -/
/-- The values from place n on equal x. -/
def Past (n : ℕ) (x : β) (f : ℕ → β) : Prop := ∀ i, n ≤ i → f i = x
/-- The vector is 0 from place 2^22 on. -/
abbrev Short : Vals → Prop := Past (2 ^ 22) 0
/-- The entry for a party outside the session is 0, or all entries are equal. -/
def Spare (t : Task G) (e : Party G → Vals) : Prop := ∀ j ∉ participants t, e j = 0 ∨ ∀ i, e i = e j
/-- A response in a run of the task t to a move other than abort. It is no disclosure. If it is a message, its vectors are short, the
session has at most 256 parties, and no deal goes to another party. -/
def Said (t : Task G) : Response G → Prop
  | .sent b => (participants t).length ≤ 256 ∧ (Short b.sum ∧ Short b.toCoordinator ∧ Short b.covered ∧ Past 64 none b.seeds) ∧
      (∀ j, Short (b.entry j) ∧ ∀ k, Short (b.deal k j)) ∧ Spare t b.entry ∧ ∀ j ∉ participants t, ∀ k, b.deal k j = 0
  | .disclosed .. => False | _ => True
/-- The answer to abort is nothing, or a disclosure whose dithers end at place 64. -/
def Aborted : Response G → Prop | .quiet => True | .disclosed _ d => Past 64 0 d | _ => False
/-- The broadcast part is the reading of a tidy one. -/
def Written (r : Broadcast G) : Prop := ∃ (B : ℕ) (c : Cast G), c.Tidy B ∧ c.read = r
def Tagged (τ : Tag G) : Prop := (∀ r ∈ τ.2.1.past, Written r) ∧ (∀ j, Short (τ.2.2 j)) ∧ Spare τ.2.1.task τ.2.2
def Stepped : Step → Prop | .w _ v => Past 32 0 v | .testValue c => Past 32 none c | .accept v => Past 32 none v | _ => True
def Fallen (y : Shown G) : Prop := (∀ x ∈ y.rows, ∀ j ∉ participants x.1.1, x.1.2.1 j = none) ∧
  (∀ x ∈ y.prep, (∀ b j, Short (x.1.received b j)) ∧ x.1.spoiled = ∅ ∧ Past 64 0 x.2) ∧
  (∀ x ∈ y.online, ∀ o, Short (x.2 o) ∧ (o ∉ outputs → x.2 o = 0)) ∧ ∀ x ∈ y.stored, Short x.2
/-- The bounds on the reply to a call in the state z. A move on a run that does not exist gets no answer. -/
def Fits (z : Stand G) : (x : Call G) → x.act.Reply → Prop
  | .start _ t _, y => Said t y
  | .reply c .., y => z.w.runs[c]?.elim (y = .quiet) fun a => Said a.transcript.task y
  | .abort c, y => z.w.runs[c]?.elim (y = .quiet) fun _ => Aborted y
  | .next c .., y | .sign c .., y => z.s.runs[c]?.elim (y = .quiet) fun a => Said a.transcript.task y
  | .look, y => ∀ τ ∈ y.1, Tagged τ | .watch _, y => (∀ τ ∈ y.1, Tagged τ) ∧ ∀ s ∈ y.2.1, Stepped s
  | .fall _, y => ∀ u, y = some u → Fallen u | _, _ => True
/-- r is a possible answer to the call x in the state z, at some table of the oracles. -/
def Possible (z : Stand G) (x : Call G) (r : x.act.Reply × Stand G) : Prop := ∃ g : (o : Ora) → o.Ans, r ∈ (fixed g (z.answer x.act)).support
/-- The states that tidy calls reach, with the number of moves among these calls. -/
inductive Reached (B : ℕ) : ℕ → Stand G → Prop
  | init : Reached B 0 .init
  | step {n z} (x : Call G) (r) : Reached B n z → x.Tidy B → Possible z x r → Reached B (n + (!x.isOra).toNat) r.2
/-- In each such state each reply to a tidy call fits. -/
def Whole : Prop := ∀ (G : Setup) B n (z : Stand G) (x : Call G) r, G.Fit → Reached B n z → x.Tidy B → Possible z x r → Fits z x r.1
/-- After n moves there are at most n runs before and after the commit point. Up to 2^256 moves the numbers of each stored key lie
under 2^256, so a tidy move can name each run and each stored key. -/
def Named : Prop := ∀ (G : Setup) B n (z : Stand G), G.Fit → Reached B n z → z.w.runs.length ≤ n ∧ z.s.runs.length ≤ n ∧
  (n ≤ 2 ^ 256 → ∀ y ∈ z.s.stored, y.2.1.runNo < 2 ^ 256 ∧ y.2.1.keyNo < 2 ^ 256)

/-! ## What is cut -/
/-- The values of f at the parties of l, and x at the others. -/
def only (l : List (Party G)) (x : β) (f : Party G → β) (j : Party G) : β := if j ∈ l then f j else x
def cutSaid (l s : List (Party G)) : Response G → Response G
  | .sent b => .sent { b with entry := only l 0 b.entry, deal := fun k => only l 0 (b.deal k) }
  | .disclosed keys d => .disclosed (only s 0 keys) d | y => y
def cutTag (τ : Tag G) : Tag G := (τ.1, τ.2.1, only (participants τ.2.1.task) 0 τ.2.2)
def cutShown (l : List (Task G)) (y : Shown G) : Shown G := { y with
  rows := y.rows.map fun x => (x.1, only (participants x.1.1) 0 x.2)
  prep := (l.zip y.prep).map fun x =>
    (⟨only (participants x.1) none x.2.1.named, fun b => only (participants x.1) 0 (x.2.1.received b), x.2.1.spoiled⟩, x.2.2) }
/-- The reply less the rows of tie, the entries and deals of parties and the last steps of runs that the call does not name, and less the
streams, private parts and tag entries of parties outside the session. -/
def cut (b : List (Party G × Task G)) : (x : Call G) → x.act.Reply → x.act.Reply
  | .h _, y | .a _, y => y | .tie _ _ i, y => Pi.single i (y i)
  | .start _ _ l, y | .reply _ _ _ l, y | .next _ _ _ l, y | .sign _ _ _ l, y => cutSaid l [] y
  | .abort c, y => cutSaid [] (b[c]?.elim [] fun x => participants x.2) y | .look, y => (y.1.map cutTag, y.2)
  | .watch c, y => (y.1.map cutTag, y.2.1.mapIdx fun i s => if i = c then s else .other, y.2.2)
  | .fall j, y => y.map (cutShown ((b.filter (·.1 = j)).map (·.2)))
/-- What the adversary reads fixes a reply that fits, but for what is cut. -/
def Reads : Prop := ∀ (G : Setup) b (z z' : Stand G) (x : Call G) y y', Fits z x y → Fits z' x y' →
  x.shown b y = x.shown b y' → cut b x y = cut b x y'
/-- Broadcast parts that tidy moves write have different codes. -/
def WrittenApart : Prop := ∀ (G : Setup) (r r' : Broadcast G), Written r → Written r' → written r = written r' → r = r'
/-- A control: past the bounds, two broadcast parts have one code. -/
def TailLost : Prop := ∀ G : Setup, ∃ r r' : Broadcast G, r ≠ r' ∧ written r = written r'
end MoulinMajority.Adaptive.Counted.Front
