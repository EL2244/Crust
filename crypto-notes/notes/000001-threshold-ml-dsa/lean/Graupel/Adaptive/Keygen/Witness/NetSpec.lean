import Graupel.Adaptive.Keygen.Statement.Cell
import Graupel.Witness.RunSpec
import MoulinUnaided.Witness.EngineRun
/-! # The game on the lattice engine: a fall shows coins, tosses wait for tags, and a store is reached

The coordinator below relays true sums, and no test on loading is run. It corrupts a set of parties after a round of the engine
that it picks, reads their coins, finds the point at which each one's code stands, and plays them on by this code. After the
engine it plays them with their own rows and with no masks, as the coordinator of Keygen.Whole.Witness.Spec does. A win needs a
store. Its chance is shown to be positive and no more, along one path, on which the oracles give simple values and a guess would
win as well. So the claim shows a store, and not that the stored key is true or signs. No control shows in this game that an echo or
the test of the nonce stops a reply, that a T-th fall is refused or that T falls win, and no witness meets the premise of Reads. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Net.Control
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Setup Crs Echo Got Sent Steps PartyProg Coins Body scene)
open Graupel.Keygen.Whole (Held View Reply Message Point Padded)
open Graupel.Keygen.Program (layout rules)
open MoulinUnaided.Engine.Witness (common held)

/-! ## Reading coins again -/
/-- Follows a sampler along listed coins, oldest first. -/
def reread {α : Type} : Coin.P α → List ℕ → Option (α × List ℕ)
  | .ret a, c => some (a, c)
  | .coin n k, c => c.head?.bind fun i => if h : i < n + 1 then reread (k ⟨i, h⟩) c.tail else none
  | .ask _ k, c => reread (k 0) c
/-- Where a party's code stands: at its end, or at a message with the steps that wait for the reply. -/
abbrev Stop (G : Setup) (α : Type) := α ⊕ Sent G × (Got G → PartyProg G α)
/-- Follows a party along listed coins up to its next message. -/
def resume {G : Setup} {α : Type} : PartyProg G α → List ℕ → Option (Stop G α × List ℕ)
  | .ret a, c => some (.inl a, c)
  | .coin n k, c => c.head?.bind fun i => if h : i < n + 1 then resume (k ⟨i, h⟩) c.tail else none
  | .ask (.draw l) k, c => (reread l.built c).bind fun z => resume (k z.1) z.2
  | .ask (.send m) k, c => some (.inr (m, k), c)
/-- The same through the replies that the party got. -/
def replay {G : Setup} {α : Type} (p : PartyProg G α) (c : List ℕ) : List (Got G) → Option (Stop G α)
  | [] => (resume p c).map (·.1)
  | x :: l => (resume p c).bind fun y => y.1.getRight?.bind fun z => replay (z.2 x) y.2 l

/-! ## The coordinator in rounds 0 to 22 -/
variable (T N : ℕ) (D : Tape) {E : Evaluator} (F : Primitives E)
abbrev Player := Prog (Move T N F) (Move.Ans T N D F)
def move (x : Move T N F) : Player T N D F (x.Ans T N D F) := call x
/-- The code of a run of party j on the string s. -/
def code (s : Crs (Base N)) (j : Seat N) : PartyProg (Base N) (Option (Ends N)) :=
  (do (scene (rules N N ∅ 0 0) s (task _)).party j (← OptionT.lift (Moulin.Engine.drawn (G := Base N) j)) : Steps _ _).run
/-- What the network shows of a step. -/
def said : Stop (Base N) (Option (Ends N)) → Option (Body (Base N)) | .inl a => a.map fun _ => {} | .inr x => some x.1.body
/-- The common replies so far, the last messages, the code of the parties that the coordinator plays, and all replies. -/
structure Board where
  (d : Digest N) (m : Seat N → Body (Base N)) (own : Seat N → Stop (Base N) (Option (Ends N))) (past : List (Seat N → Got (Base N)))
/-- The toss that the reply to message i brings. -/
def opens (i : ℕ) : Option Echo := if i = 1 then some .one else if i = 17 then some .two else if i = 19 then some .three else none
/-- The sums of the messages m, with the first nonce of each party. -/
def summed (m : Seat N → Body (Base N)) : Heard N := ⟨common (task (Base N)) (layout (task _)) m, fun _ => .inl 0, fun _ => [], 0⟩
/-- All parties start. -/
def starts : Player T N D F (Board N) :=
  (fun m => ⟨[], fun j => (m j).getD {}, fun _ => .inl none, []⟩) <$> each N fun j => move T N D F (.start j)
/-- The replies to message i. They go to the parties of L, and the coordinator plays those of S. -/
def round (L S : Finset (Seat N)) (z : Board N) (i : ℕ) : Player T N D F (Board N) := do
  let x ← (opens i).elim (pure none) fun e => move T N D F (.coin e z.d)
  let got (j : Seat N) : Got (Base N) :=
    ⟨(summed N z.m).body, held (task (Base N)) (layout (task _)) z.m j, 0, x.getD (0, 0, 1, 0), 0, none⟩
  let y ← each N fun j =>
    if j ∈ S then (fun y => (said N y.1, y.1)) <$> sample (advance ((z.own j).elim pure (·.2 (got j))) [])
    else if j ∈ L then (·, z.own j) <$> move T N D F (.reply j 0 (summed N z.m) (got j).held) else pure (none, z.own j)
  pure ⟨summed N z.m :: z.d, fun j => (y j).1.getD {}, fun j => (y j).2, z.past ++ [got]⟩
/-- The parties of S fall. The result has the points that each one would deal, and the point at which its code stands. -/
def falls (s : Crs (Base N)) (S : Finset (Seat N)) (z : Board N) : Player T N D F ((Seat N → Party → Point) × Board N) :=
  (fun y => (fun j => (y j).1, { z with own := fun j => (y j).2 })) <$> each N fun j => if j ∉ S then pure (0, .inl none) else do
    let x ← move T N D F (.base (.fall (Seat.party j))); let c ← move T N D F (.tape j)
    pure (x.elim 0 (·.1.deals), (replay (code N s j) c.reverse (z.past.map (· j))).getD (.inl none))
/-- The rows that a party keeps at its end. -/
def rows (s : Crs (Base N)) (j : Seat N) (y : Stop (Base N) (Option (Ends N))) : Held :=
  y.getLeft?.join.elim 0 fun k => k.out.elim 0 fun out =>
    Keygen.Program.held (Keygen.Program.unlisted (out.held.map ((scene (rules N N ∅ 0 0) s (task _)).share j k.σ)))

/-! ## The coordinator in rounds 23 to 32 -/
def asks {α : Type} (p : Keygen.Whole.Code α) : Player T N D F α := p.via fun
  | .inl z => move T N D F (.base (.move (.oracle (.inl z)))) | .inr z => move T N D F (.base (.stream z))
/-- Gives each party its reply to round ι, and takes the view that the reply to party 0 gives. -/
def deliver (O : Finset Party) (ι : ℕ) (v : View) (r : Party → Reply) : Player T N D F (View × (Party → Message)) := do
  let m ← each 128 fun i => move T N D F (.base (.reply i (r i) O 0))
  pure (← asks T N D F ((v.take ι (r 0)).getD (pure v)), fun i => (m i).getD ⟨0, 0, 0, 0, 0⟩)
/-- The parties of C have fallen, y j are the rows of party j of C, and x i is the sum of their points for party i, which the
coordinator takes off. The result is the last view. -/
def closing (C : Finset Party) (y : Party → Held) (x : Party → Point) : Player T N D F View := do
  let go (ι : ℕ) (v : View) (r : Reply) := deliver T N D F (Keygen.Whole.honest N C) ι v fun _ => r
  let total (ι : ℕ) (z : View × (Party → Message)) : Padded :=
    ∑ i, (z.2 i).padded + z.1.share (∑ j ∈ C, y j) 0 (if 0 ∈ C then 1 else 0) ι
  let z ← go 22 .start .begin
  let z₄ ← go 23 z.1 (.opened (total 23 z).1 (total 23 z).2.1 0)
  let z ← deliver T N D F ∅ 24 z₄.1 fun i => .sums (∑ i, (z₄.2 i).rows.1) (∑ i, (z₄.2 i).rows.2) (-x i)
  let z ← go 25 z.1 (.coin (total 25 z).2.1)
  let z ← go 26 z.1 (.lengths (∑ i, (z.2 i).shown) (fun r => (total 26 z).2.2.1 (.second r)) fun r => (total 26 z).2.2.1 (.third r))
  let z ← go 27 z.1 (.coin (total 27 z).2.1)
  let z ← go 28 z.1 (.digits fun d => (total 28 z).2.2.1 (.digit d))
  let z ← go 29 z.1 (.lists (total 29 z).2.1 fun j => if j ∈ C then z.1.list (∑ i, (z₄.2 i).points j) else (z.2 j).list)
  let z ← go 30 z.1 (.commits fun j => z.1.check (y j))
  Prod.fst <$> go 31 z.1 (.store 0 0)
/-- All rounds, where S falls after ι replies, and then the forger with unbounded time of Witness.RunSpec. -/
def forging (S : Finset (Seat N)) (ι : ℕ) (msg : Bytes) : Adversary T N D F := fun s => do
  let z ← (List.range ι).foldlM (round T N D F univ ∅) (← starts T N D F)
  let f ← falls T N D F s S z
  let z ← (List.range' ι (21 - ι)).foldlM (round T N D F univ S) f.2
  move T N D F (.pass z.d)
  let v ← closing T N D F (S.image Seat.party) (fun i => Moulin.Engine.nth (fun j => rows N s j (z.own j)) i)
    fun i => ∑ j ∈ S with j.val < T, f.1 j i
  (Graupel.Control.breaker F T N v.table.pk msg).via fun
    | .oracle x => move T N D F (.base (.move (.oracle (.inl x)))) | .step .. | .corrupt _ => pure none | .ideal _ x => x.elim

/-! ## Claims -/
variable (c : Count) (n : ℕ)
/-- The chance that the program p ends with a true statement in the game of Network. -/
def reach (p : Crs (Base N) → Player T N D F Prop) : ℝ :=
  (Env.random (laws (laws Query.law Keygen.Whole.Stream.dist) fun _ => unif _)).Pr do
    let s ← Moulin.Engine.draws Moulin.Engine.crs; let y ← later N (host T N (fun _ => True) D F c).init
    Prod.fst <$> (p s).serve (answer T N (fun _ => True) D F c n s) (⟨fun _ => [], [], fun _ => [], false⟩, y.2)
/-- One statement for each committee, with at least one start for each party. -/
def Each (p : ∀ (_ _ : ℕ) (_ : Tape) (E : Evaluator), Primitives E → Count → ℕ → Prop) : Prop :=
  ∀ T N D E F c n, 2 ≤ T → T ≤ N → N ≤ 128 → 1 ≤ n → p T N D E F c n
/-- **A store is reached and the game is won**, with fewer than T falls after any round of the engine. -/
def Reached : Prop := Each fun T N D _ F c n => ∀ (S : Finset (Seat N)) ι msg, #S < T → ι ≤ 21 →
  0 < forge T N (fun _ => True) D F c n (forging T N D F S ι msg) ∧ Counted T N D F (forging T N D F S ι msg) 10 (1281 + N)
/-- Before its fall a party's coins are not shown. After it they give the party's first message again, and the party takes
neither a reply nor a start. -/
def Shows : Prop := Each fun T N D _ F c n => ∀ j r x, reach T N D F c n (fun s => do
  let m ← move T N D F (.start j); let before ← move T N D F (.tape j)
  let f ← move T N D F (.base (.fall (Seat.party j))); let after ← move T N D F (.tape j)
  let a ← move T N D F (.reply j 0 r x); let b ← move T N D F (.start j)
  pure (m.isSome ∧ before = [] ∧ f.isSome ∧ (replay (code N s j) after.reverse []).bind (said N) = m ∧ a = none ∧ b = none)) = 1
/-- All parties but j get their first reply, and G holds of the first toss before the fall of j and after it. -/
def waiting (j : Seat N) (G : Option (Coins (Base N)) → Option (Coins (Base N)) → Prop) : Player T N D F Prop := do
  let z ← round T N D F (univ.erase j) ∅ (← starts T N D F) 0
  let a ← move T N D F (.coin .one z.d); let _ ← move T N D F (.base (.fall (Seat.party j))); let b ← move T N D F (.coin .one z.d)
  pure (G a b)
/-- The toss is refused while j is honest and has not sent its echo. With positive chance the fall of j opens it. -/
def Waits : Prop := Each fun T N D _ F c n => ∀ j, reach T N D F c n (fun _ => waiting T N D F j fun a _ => a = none) = 1 ∧
  0 < reach T N D F c n fun _ => waiting T N D F j fun _ b => b.isSome
/-- Each party gets a first reply of its own, and then the coordinator looks at the first toss of each one. -/
def apart : Player T N D F Prop := do
  let z ← starts T N D F
  let r (j : Seat N) : Heard N := { summed N z.m with aux := fun _ => [j.val] }
  let _ ← each N fun j => move T N D F (.reply j 0 (r j) (held (task (Base N)) (layout (task _)) z.m j))
  let x ← each N fun j => move T N D F (.coin .one [r j])
  pure (Injective r ∧ ∀ j, (x j).isSome)
/-- With positive chance all N tosses show, with no fall, while no two parties hold one digest. -/
def Apart : Prop := Each fun T N D _ F c n => 0 < reach T N D F c n fun _ => apart T N D F
def Claims : Prop := Reached ∧ Shows ∧ Waits ∧ Apart
end Graupel.Adaptive.Keygen.Net.Control
