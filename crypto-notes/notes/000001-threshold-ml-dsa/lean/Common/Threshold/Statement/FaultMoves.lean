import Common.Threshold.Faults
import Common.Threshold.Statement.Moves
/-! # What each fault lets the network do: statements

A claim under a fault holds the more easily, the less the fault reaches. These claims play written moves against the toy of
`Statement/Moves` under each fault and name each reply. A move that the game takes and the machine ignores gets `some []`. -/
noncomputable section
namespace Common.Threshold.Moves
open Classical Finset Function Common
variable (κ : PMF ℕ)

theorem tally_tossed : (tally κ).Tossed := ⟨fun _ _ _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩
/-- **A draw in a step or in a resource is seen.** -/
def Draws : Prop := ∀ κ : PMF ℕ, (tally κ).Tossed ∧
  ¬ Scheme.Tossed { tally κ with step := fun _ _ _ _ s => .draw κ fun c => .ret (([c], []), s) } ∧
  ¬ Scheme.Tossed { tally κ with ideal := fun _ _ _ z => .draw κ fun c => .ret ([c], z) }

/-- The present record, then each earlier one after a 50, with its coin and the resource's answers after a 60. -/
def kept : Reading ((tally κ).keeping (tally_tossed κ)) :=
  ⟨id, fun s => s.1 ++ s.2.flatMap fun e => 50 :: e.1 ++ 60 :: e.2.1 :: e.2.2.flatMap (·.2), fun _ => id⟩
/-- **With no erasure a corruption shows each earlier state, coin and answer**, and not the last ones alone. -/
def History : Prop := ∀ κ, (kept κ).chance adaptive ∅ [start 1 0, send 1 0 (), start 1 1, .corrupt 1]
  (fun y => ∃ a b c, y = [some [0, a, 1], some [0, b, 2], some [1, c, 3],
    some [c, b, a, 1, 50, b, a, 1, 60, c, 2, 2, 50, a, 1, 60, b, 2, 50, 1, 60, a]]) = 1

/-- A restore puts an 8 on the record, and keeps all runs or none. An answer of the store reads as the record that it holds. -/
def restored (keep : Bool) : Reading ((tally κ).restoring (8 :: ·) fun _ _ => keep) :=
  ⟨(·.getD []), (·.1), fun | .inl _ => id | .inr (.put _) => fun _ => [] | .inr (.get ..) => fun o => o.elim [] (·.1)⟩
/-- **A restore reaches each earlier state, and a restart the present one.** The inner run 0 takes three steps, and the state of three steps ago
comes back. The run is closed, starts again under a new number, and then takes messages under this number alone and no third start.
A state that does not exist is not put back. The scheme's resource is not put back, and the store shows the adversary nothing. A
restart closes the open run if the record is not kept, and otherwise the run goes on and does not start again. -/
def Restores : Prop :=
  let go (n : ℕ) {keep} : Move ((tally (.pure 7)).restoring (8 :: ·) fun _ _ => keep) := send 1 (Nat.pair 0 n) (.inl ())
  let back (n : ℕ) {keep} : Move ((tally (.pure 7)).restoring (8 :: ·) fun _ _ => keep) := send 1 0 (.inr n)
  (restored _ false).chance adaptive ∅ [start 1 (Nat.pair 0 0), go 0, go 0, back 3, go 0, start 1 (Nat.pair 0 1), start 1 (Nat.pair 0 2), go 0,
    go 1, back 9, go 1, .ideal none (.inl ()), .ideal none (.inr (.get 1 0)), back 5, .corrupt 1]
    (· = [some [0, 7, 1], some [0, 7, 2], some [0, 7, 3], some [], some [], some [0, 7, 2], some [], some [], some [0, 7, 3], some [],
      some [0, 7, 4], some [2, 2, 2, 2, 2, 2], some [], some [], some [8, 7, 1]]) = 1 ∧
  ∀ keep, (restored _ keep).chance static ∅ [start 1 (Nat.pair 0 0), back 0, go 0, start 1 (Nat.pair 0 1)]
    (· = [some [0, 7, 1], some [], some (if keep then [0, 7, 3] else []), some (if keep then [] else [0, 7, 3])]) = 1

/-- A state reads as the record and the pointer. -/
def repeated : Reading ((tally κ).repeating (tally_tossed κ)) :=
  ⟨(·.getD []), fun s => s.1 ++ s.2.elim [] fun p => [50, p.1, p.2],
    fun | .inl _ => id | .inr (.put _) => fun _ => [] | .inr (.get ..) => fun o => o.toList⟩
/-- **Each earlier coin can come again, at a message or a command, on the machine itself or another.** The pointer serves one step. A
corrupt machine cannot plant a coin. -/
def Repeats : Prop :=
  (∀ κ, (repeated κ).chance adaptive ∅ [start 1 0, send 1 0 (.inl ()), send 1 0 (.inl ()), send 1 0 (.inr (1, 2)), send 1 0 (.inl ()),
      send 2 0 (.inr (1, 2)), start 2 0, send 3 0 (.inr (1, 0)), start 3 0, .corrupt 1]
    (fun y => ∃ a b c, y = [some [0, a, 1], some [0, b, 2], some [0, c, 3], some [], some [0, a, 4], some [], some [0, b, 1], some [],
      some [0, a, 1], some [a, c, b, a, 1]]) = 1) ∧
  (repeated (.pure 7)).chance static {4} [.ideal (some 4) (.inr (.put 3)), send 1 0 (.inr (4, 0)), start 1 0, .ideal (some 4) (.inr (.get 1 0))]
    (· = [some [], some [], some [0, 7, 1], some []]) = 1

def supplied : Reading ((tally κ).supplied (tally_tossed κ)) := ⟨(·.getD []), (·.1), fun _ => id⟩
/-- **The network sets the coin of the next step**, be it a command or a message, and of this step alone. -/
def Supplies : Prop := (supplied (.pure 7)).chance static ∅
  [send 1 0 (.inr 3), start 2 0, start 1 0, send 1 0 (.inl ()), send 1 0 (.inr 4), send 1 0 (.inl ())]
  (· = [some [], some [0, 7, 1], some [0, 3, 1], some [0, 7, 2], some [], some [0, 4, 3]]) = 1

def leaked : Reading ((tally κ).leaking List.reverse) := ⟨Sum.elim id id, id, fun _ => id⟩
/-- **A leak shows the view of the present state, each time, with no note, and the machine goes on.** -/
def Leaks : Prop := (leaked (.pure 7)).chance static ∅
  [send 1 0 (.inr ()), start 1 0, send 1 0 (.inr ()), send 1 0 (.inl ()), send 1 0 (.inr ())]
  (· = [some [1], some [0, 7, 1], some [1, 7], some [0, 7, 2], some [1, 7, 7]]) = 1
end Common.Threshold.Moves
