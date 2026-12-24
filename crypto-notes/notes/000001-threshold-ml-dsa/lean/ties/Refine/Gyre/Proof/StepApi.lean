import Refine.Gyre.Proof.Inv
import Refine.Gyre.Statement.Member
/-! # The lemmas on single messages that the proof of a whole delivery takes

Each is a proposition here, proved in a file of its own, so that `Step` can be proved first. A member at an early stage is one
that has passed its test, has not voted and is not locked. -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Common gyre Rust
open _root_.Gyre
variable [gyre.Ext] (O : Party.Oracles)

def Early (y : Party.Member) (r : Party.Run) : Prop := y.phase = .running r ∧ r.vote = .none ∧ r.locked = false
def Multiplying (s : member.Stage) : Prop := s = .Products ∨ s = .Folding ∨ s = .Last
def Undecided (s : member.Stage) : Prop := Multiplying s ∨ s = .EchoedView ∨ s = .ShownEnds
def Locked (s : member.Stage) : Prop :=
  s = .Locked ∨ s = .EchoedUse ∨ s = .ShownFirst ∨ s = .ShownSecond ∨ s = .ShownThird ∨ s = .Finished

/-! ## Joining and the early stages -/
def JoinSpec : Prop := Words64 → Answers O → ∀ me task m i link share held fresh, TaskIs task m → Option.Rel ShareIs share held →
  member.Member.join me task i link (heldAs share) fresh ⦃ r => Option.Rel (fun a b => Inv O true a.1 b.1 ∧ bytes a.2.val = b.2) r
    (Party.joinOwn O (identity me []) m i.val (bytes link.val) held (bytes fresh.val)) ⦄
def ReplaySpec : Prop := Words64 → Answers O → ∀ task m (i : U32) shape B seed (d : deal.Dealing) (D : Party.Dealing) received,
  TaskIs task m → m.Valid O → BatchIs shape B → (∃ b, Party.batchOf O m b = some B) → i.val ∈ B.listed → bytes d.header.val = D.header →
  Holds d.own.val D.own → D.own.length = B.len → received.val.length ≤ 128 →
  d.links.val.map (bytes ·.val) = B.listed.map (O.dealtKey (bytes seed.val) B.sid i.val) →
  member.Member.replay task i shape seed d received ⦃ x =>
    Inv O false x (Party.replayed m i.val B (bytes seed.val) D (received.val.map (bytes ·.val))) ⦄
def StartSpec : Prop := Words64 → Answers O → ∀ keyed x y (me : Option task.Identity) (b : Slice U8) seed,
  Inv O keyed x y → y.phase = .hello seed → b.val.length < 2 ^ 32 →
  member.Member.start x me b ⦃ r x' => Gives O keyed x y (y.start O (me.map (caller x)) seed (bytes b.val)) r x' ⦄
def TestSpec : Prop := Words64 → Answers O → ∀ keyed x y (me : Option task.Identity) (b : Slice U8) header own got,
  Inv O keyed x y → y.phase = .dealt header own got → (keyed = false → me = none) → b.val.length < 2 ^ 32 →
  member.Member.test x me b ⦃ r x' => Gives O keyed x y (y.test O H E Ends (me.map (caller x)) header own got (bytes b.val)) r x' ⦄
def AnswerSpec : Prop := Words64 → Answers O → ∀ keyed x y (b : Slice U8), Inv O keyed x y →
  ((∃ own got missing failed test, y.phase = .objected own got missing failed test) ∨ ∃ r, Early y r) → b.val.length < 2 ^ 32 →
  member.Member.answer x b ⦃ r => Gives O keyed x y (y.answer O (bytes b.val)) r x ⦄
def AnsweredSpec : Prop := Words64 → Answers O → ∀ keyed x y (me : Option Party.Identity) (b : Slice U8), Inv O keyed x y →
  b.val.length < 2 ^ 32 → (keyed = false → me = none) →
  (∀ own got missing failed test, y.phase = .objected own got missing failed test →
    member.Member.answered x b ⦃ r x' => Gives O keyed x y (y.answered O H E Ends me own got missing failed test (bytes b.val)) r x' ⦄) ∧
  ∀ r, Early y r → member.Member.answered x b ⦃ r' x' => Gives O keyed x y (y.run O E Ends me r 12 (bytes b.val)) r' x' ⦄

/-! ## The rounds -/
def CountSpec : Prop := ∀ (x : member.Member) k, member.Member.count x k ⦃ v => bytes v.val = byte k :: Party.word x.seen.val ⦄
def AttestSpec : Prop := Words64 → Answers O → ∀ keyed x y (me : Option task.Identity) (b : Slice U8), Inv O keyed x y →
  b.val.length < 2 ^ 32 → member.Member.attest x me b ⦃ r => outcome (bytes ·.val) r = y.attest O (me.map (caller x)) (bytes b.val) ⦄
/-- Sums (3), another request (4), echoes (5), the opened ends (6) and the call for votes (8), at the stages that take them. -/
def RoundsSpec : Prop := Words64 → Answers O → ∀ keyed x y r (me : Option Party.Identity) (b : Slice U8), Inv O keyed x y → Early y r →
  b.val.length < 2 ^ 32 →
  (Multiplying x.stage → member.Member.sums x b ⦃ r' x' => Gives O keyed x y (y.run O E Ends me r 3 (bytes b.val)) r' x' ⦄) ∧
  (∀ me', Multiplying x.stage → member.Member.handle_early x me' 4#u8 b ⦃ r' x' =>
    Gives O keyed x y (y.run O E Ends me r 4 (bytes b.val)) r' x' ⦄) ∧
  (x.stage = .EchoedView → member.Member.echoed_view x b ⦃ r' x' => Gives O keyed x y (y.run O E Ends me r 5 (bytes b.val)) r' x' ⦄) ∧
  (x.stage = .ShownEnds → member.Member.opened_ends x b ⦃ r' x' => Gives O keyed x y (y.run O E Ends me r 6 (bytes b.val)) r' x' ⦄) ∧
  ∀ me', (Undecided x.stage ∨ x.stage = .Complained) → member.Member.handle_early x me' 8#u8 b ⦃ r' x' =>
    Gives O keyed x y (y.run O E Ends me r 8 (bytes b.val)) r' x' ⦄
def VotedSpec : Prop := Words64 → Answers O → ∀ keyed x y r (me : Option Party.Identity) (b : Slice U8), Inv O keyed x y →
  y.phase = .running r → r.vote = .cast → b.val.length < 2 ^ 32 →
  member.Member.voted x b ⦃ r' x' => Gives O keyed x y (y.handle O H E Ends me 9 (bytes b.val)) r' x' ⦄

/-! ## The use of a batch -/
def UsedStage : Prop := ∀ keyed (x : member.Member) y r, Used keyed x y r → Locked x.stage
def UseSpec : Prop := Words64 → Answers O → ∀ keyed x y r (me : Option task.Identity) kind (b : Slice U8), Inv O keyed x y →
  y.phase = .running r → r.vote = .none → r.locked = true → (keyed = false → me = none) → b.val.length < 2 ^ 32 →
  online.Member.handle_use x me kind b ⦃ r' x' => Gives O keyed x y (y.run O E Ends (me.map (caller x)) r kind.val (bytes b.val)) r' x' ⦄
/-- All of the above. -/
structure Singles : Prop where
  (join : JoinSpec O) (replay : ReplaySpec O) (start : StartSpec O) (test : TestSpec O) (answer : AnswerSpec O) (answered : AnsweredSpec O)
  (count : CountSpec) (attest : AttestSpec O) (rounds : RoundsSpec O) (voted : VotedSpec O) (usedStage : UsedStage) (use : UseSpec O)
end Refine.Gyre
