import Common.Threshold
/-! # What the game does with each move: statements

A bound holds the more easily, the less the game lets an adversary do or see. These claims fix what it does: an adversary
makes a written list of moves against a toy whose machines show what they get, and the claim names each reply. So a game
that bars a move, hides a reply, forgets a state or bears fewer corrupt parties than it says makes a claim false, and so
does a game that drops one of its rules. -/
noncomputable section
namespace Common.Threshold.Moves
open Classical Finset Function Common

abbrev toy : Types := { Id := ℕ, Card := ℕ, Pub := Unit, Key := Unit, Msg := Unit, Sig := Unit, Token := ℕ }
/-- Machine `i` begins with the record `[i]`. A step reads a board and signs it, shows its run and its coin, notes the length of its record
and adds the coin to it. An entry on the board is 0 for the adversary in its own name and `i + 1` for machine `i`, with 100 more
once machine 5 is corrupt. Each key is dealt. -/
abbrev tally (κ : PMF ℕ) : Scheme toy Empty fun _ => Unit where
  In := Unit
  Out := List ℕ
  State := List ℕ
  Coins := ℕ
  Shared := List ℕ
  Ask := Unit
  Ans _ := List ℕ
  setup := pure ((), fun i => [i], [])
  card _ i := i
  given _ _ := True
  coins := κ
  step _ run _ c s := .ask (.inr ()) fun _ => .ret (([run, c], [.token s.length]), c :: s)
  ideal bad caller _ z := .ret (z, (caller.elim 0 (· + 1) + if bad 5 then 100 else 0) :: z)
  verify _ _ _ _ := pure True
/-- How the replies of a scheme over this vocabulary are read as lists of numbers. -/
structure Reading (S : Scheme toy Empty fun _ => Unit) where
  (out : S.Out → List ℕ) (state : S.State → List ℕ) (ans : (x : S.Ask) → S.Ans x → List ℕ)
variable {S : Scheme toy Empty fun _ => Unit}
/-- A step's message with its tokens, a state, or an answer of a resource; `none` for a refused move. -/
def Reading.reply (ρ : Reading S) : (x : Move S) → x.Reply → Option (List ℕ)
  | .oracle x, _ => x.elim
  | .step .., y => y.map fun y => ρ.out y.1 ++ y.2.map fun | .token n => n | _ => 999
  | .corrupt _, y => y.map ρ.state
  | .ideal _ x, y => y.map (ρ.ans x)
/-- Makes the moves in order and lists the replies. -/
def Reading.watch (ρ : Reading S) : List (Move S) → Prog (Move S) Move.Reply (List (Option (List ℕ)))
  | [] => .ret []
  | x :: l => .ask x fun y => (ρ.watch l).bind fun a => .ret (ρ.reply x y :: a)
/-- The chance that the replies meet `P`, with the machines of `C` corrupt from the start. -/
def Reading.chance (ρ : Reading S) (M : Model S) (C : Finset ℕ) (moves : List (Move S)) (P : List (Option (List ℕ)) → Prop) : ℝ :=
  M.adv .closed C (fun a _ => pure (P a)) fun _ => ρ.watch moves
def plain (κ : PMF ℕ) : Reading (tally κ) := ⟨id, id, fun _ => id⟩
/-- A command, and a protocol message. -/
def start (i run : ℕ) (t : Command toy := .other ()) : Move S := .step i run (.inl t)
def send (i run : ℕ) (y : S.In) : Move S := .step i run (.inr y)
/-- With the coin 7 at each step, the moves get these replies. -/
def Gets (M : Model (tally (.pure 7))) (C : Finset ℕ) (moves : List (Move (tally (.pure 7)))) (replies : List (Option (List ℕ))) : Prop :=
  (plain _).chance M C moves (· = replies) = 1
abbrev static : Model S := .static fun c => c.T - 1
abbrev adaptive : Model S := .adaptive fun c => c.T - 1
abbrev roaming : Model S := .roaming fun c => c.T - 1

/-- **Runs interleave, and each starts once.** A machine opens two runs, goes back to the first, takes a message in a run that it
never started, and keeps one state through them. Another machine starts the same run number. A second start is refused, also
on another command, and changes nothing. The adversary sees each message and note. -/
def Runs : Prop := ∀ M ∈ [static, adaptive, roaming], Gets M ∅
  [start 1 0, start 1 1, send 1 0 (), send 1 9 (), start 2 0, start 1 0, start 1 1 (.keygen ⟨1, {1}, 0⟩ ()), send 1 0 (), .ideal none ()]
  [some [0, 7, 1], some [1, 7, 2], some [0, 7, 3], some [9, 7, 4], some [0, 7, 1], none, none, some [0, 7, 5], some [2, 3, 2, 2, 2, 2]]
/-- **The three models cap no work.** After any honest steps a further message is taken. -/
def NoCap : Prop := ∀ (κ : PMF ℕ) (w : Log (tally κ)) i run x, ∀ M ∈ [static, adaptive, roaming], M.allows w i run x
/-- **In each scheme and model the game refuses a move for these reasons alone**, however long the log is. -/
def NoOtherRefusal : Prop := ∀ {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} (M : Model S) (g : Config S),
  (∀ i run x, ¬ g.log.Corrupt i → M.allows g.log i run x → (∀ t, ¬ g.log.Started i run t) ∨ x.isRight →
    Leaves (·.1.isSome) (M.answer (.step i run x) g)) ∧
  (∀ i, ¬ g.log.Corrupt i → M.corruptible g.log i → Leaves (·.1 = some (g.state i)) (M.answer (.corrupt i) g)) ∧
  ∀ c x, (∀ i ∈ c, g.log.Corrupt i) → Leaves (·.1.isSome) (M.answer (.ideal c x) g)
/-- **A corruption shows the present state, once, and ends the machine's steps.** It may come at any time and more than once in a game.
Under static corruption it is refused, and the machine goes on. A machine that is corrupt from the start takes no step. -/
def Corruptions : Prop :=
  (∀ M ∈ [adaptive, roaming], Gets M {5}
    [start 1 0, start 1 1, .corrupt 1, .corrupt 1, send 1 0 (), start 1 2, .corrupt 2, .corrupt 5, start 5 0, start 3 0]
    [some [0, 7, 1], some [1, 7, 2], some [7, 7, 1], none, none, none, some [2], none, none, some [0, 7, 1]]) ∧
  Gets static {5} [start 1 0, .corrupt 1, send 1 0 (), start 5 0, send 5 0 ()] [some [0, 7, 1], none, some [0, 7, 2], none, none]
/-- **The model's rules are read at each move**, on the log as it stands: here a cap of two events with commands to machine 1
alone, and a corruption of machine 2 alone once something has happened. -/
def Rules : Prop :=
  Gets { static with allows w i _ x := w.events.length < 2 ∧ (x.isLeft → i = 1) } ∅
    [start 2 0, start 1 0, send 2 0 (), send 2 0 ()] [none, some [0, 7, 1], some [0, 7, 1], none] ∧
  Gets { static with corruptible w i := i = 2 ∧ w.events ≠ [] } ∅
    [.corrupt 2, start 1 0, .corrupt 1, .corrupt 2] [none, some [0, 7, 1], none, some [2]]
/-- **The adversary calls a resource in its own name and as a corrupt machine, and not as an honest one.** Its calls and those of
steps change the resource, which is told the true caller and who is corrupt at that moment. -/
def Resources : Prop := Gets adaptive {4}
  [.ideal none (), .ideal (some 4) (), .ideal (some 1) (), start 1 0, .corrupt 5, start 2 0, .ideal (some 5) (), .ideal none (), .ideal none ()]
  [some [], some [0], none, some [0, 7, 1], some [5], some [0, 7, 1], some [103, 2, 5, 0], some [106, 103, 2, 5, 0],
    some [100, 106, 103, 2, 5, 0]]
/-- **The adversary begins with the states of the corrupt machines alone**, and the log holds each of them as corrupt. -/
def FirstStates : Prop := ∀ (κ : PMF ℕ) (M : Model (tally κ)) (C : Finset ℕ), M.adv .closed C
  (fun a g => pure (∀ i, (i ∈ C → a i = some [i] ∧ g.log.Corrupt i) ∧ (i ∉ C → a i = none ∧ ¬ g.log.Corrupt i))) (fun x => pure x.2) = 1
/-- **Each step gets fresh coins.** With a fair coin, two steps of one machine, or of two, show one coin half of the time. -/
def FreshCoins : Prop := let κ : PMF ℕ := Bool.toNat <$> unif Bool
  ∀ j ∈ [1, 2], (plain κ).chance static ∅ [start 1 0, start j 1] (fun a => ∃ c n, a = [some [0, c, 1], some [1, c, n]]) = 1 / 2
/-- **The bound on corrupt parties is exact.** With no move, a dealt key of `T` among `N` parties is protected if and only if its corrupt
parties are fewer than `T` and at most `f`, in each of the three models. -/
def Bound : Prop := ∀ (κ : PMF ℕ) (T N f : ℕ) (C : Finset ℕ), C ⊆ range N →
  ∀ M : Model (tally κ), M ∈ [.static fun _ => f, .adaptive fun _ => f, .roaming fun _ => f] →
  M.adv .closed C (M.recovered fun _ _ (_ : Unit) => True) (fun _ => pure (⟨(), T, range N, 0⟩, ())) = if #C < T ∧ #C ≤ f then 1 else 0
end Common.Threshold.Moves
