import Common.Threshold.Resources
import Common.Threshold.Statement.Moves
/-! # What the adversary gains at each ideal resource: statements

A resource that gives the adversary less than its comment says makes each claim over it easier. Here machines pass on the calls that the network
names, and each claim names the replies to a written play with machine 5 corrupt. -/
noncomputable section
namespace Common.Threshold.Moves
open Classical Finset Function Common

/-- Machines that make the call that they are sent, and show the answer as `v` reads it. -/
abbrev passing (ρ : Resource ℕ Empty fun _ => Unit) (v : (x : ρ.Ask) → ρ.Ans x → List ℕ) : Scheme toy Empty fun _ => Unit where
  In := ρ.Ask
  Out := List ℕ
  State := Unit
  Shared := ρ.Shared
  Ask := ρ.Ask
  Ans := ρ.Ans
  setup := pure ((), fun _ => (), ρ.init)
  card _ i := i
  coins := .pure ()
  step _ _ x _ _ := match x with
    | .inl _ => .ret (([], []), ())
    | .inr y => .ask (.inr y) fun a => .ret ((v y a, []), ())
  ideal := ρ.serve
  verify _ _ _ _ := pure True
/-- The calls, each by an honest machine's step, by the adversary in its own name or as machine 5, get these answers. -/
def Answers (ρ : Resource ℕ Empty fun _ => Unit) (v : (x : ρ.Ask) → ρ.Ans x → List ℕ) (calls : List (Option ℕ × ρ.Ask))
    (answers : List (List ℕ)) : Prop :=
  Reading.chance (S := passing ρ v) ⟨id, fun _ => [], v⟩ static {5}
    (calls.map fun c => if c.1 = none ∨ c.1 = some 5 then .ideal c.1 c.2 else send (c.1.getD 0) 0 c.2) (· = answers.map some) = 1
/-- **Channels.** The adversary sees who writes to whom, and the message if the channel is not private or its receiver is corrupt (0 stands for
a hidden one). A message waits until the adversary delivers it, in any order, and is read once, with its true sender. -/
def Channels : Prop := ∀ hide, Answers (.channels (M := ℕ) hide)
  (fun | .recv => fun l => l.flatMap fun e => [e.1, e.2] | .traffic => fun l => l.flatMap fun e => [e.1, e.2.1, e.2.2.getD 0]
       | .send .. | .deliver _ | .flush => fun _ => [])
  [(some 1, .send 2 7), (some 5, .send 2 8), (some 1, .send 5 9), (none, .traffic), (some 2, .recv), (none, .deliver 1), (some 2, .recv),
    (some 2, .recv), (none, .flush), (some 2, .recv), (some 5, .recv)]
  [[], [], [], if hide then [1, 2, 0, 5, 2, 0, 1, 5, 9] else [1, 2, 7, 5, 2, 8, 1, 5, 9], [], [], [5, 8], [], [], [1, 7], [1, 9]]
/-- **The log.** Entries carry their true writers, and the adversary reads what honest machines read. -/
def Ledger : Prop := Answers (.log (M := ℕ)) (fun | .read => fun l => l.flatMap fun e => [e.1, e.2] | .append _ => fun _ => [])
  [(some 1, .append 7), (some 5, .append 8), (none, .append 9), (none, .read), (some 2, .read)] [[], [], [], [1, 7, 5, 8], [1, 7, 5, 8]]
/-- **The computation**, here of the sum of the inputs of machines 1 and 5. The adversary reads the corrupt machine's output before it chooses, and not
the honest one's. The honest machine waits until it releases, or aborts in a corrupt name, and the choice is final. An abort reads as 0, with the name if it is told. -/
def Computation : Prop := ∀ named,
  let plays := Answers (.compute (X := ℕ) (fun _ => {1, 5}) (fun _ x _ => x 1 + x 5) named)
    fun | .output _ | .peek .. => fun o => o.elim [] (Sum.elim (0 :: ·.toList) ([·])) | .input .. | .release _ | .abort .. => fun _ => []
  let first : List (Option ℕ × Compute ℕ ℕ) := [(some 1, .input 0 3), (none, .peek 0 5), (some 5, .input 0 4), (some 5, .input 0 6),
    (none, .peek 0 5), (none, .peek 0 1), (none, .abort 0 1), (some 1, .output 0)]
  plays (first ++ [(none, .release 0), (none, .abort 0 5), (some 1, .output 0)]) [[], [], [], [], [7], [], [], [], [], [], [7]] ∧
  plays (first ++ [(none, .abort 0 5), (none, .release 0), (some 1, .output 0)])
    [[], [], [], [], [7], [], [], [], [], [], if named then [0, 5] else [0]]
end Common.Threshold.Moves
