import Mathlib
/-! # What faulty parties burn

An engine makes stock in *blocks*. A block runs product rounds in turn. A round needs an answer from each party of its
named list, a false answer shows only after the round has ended, and a block with a false answer is lost. This file counts
the blocks that cheaters and the network can spoil among `N` parties.

Time runs in steps. In each step the scheduler holds back the messages of some parties, and all others answer at once. A
*schedule* lists the held sets, newest first. While no round has ended no lie has shown, so the engine sees only who has
answered, and it is a function of the schedule. -/
noncomputable section
namespace LowerBounds.Copies.Burned
open Classical Finset
variable {N : ℕ}

/-! ## One stage -/

/-- An engine reads the schedule so far and gives out new rounds, none or several. It names the list of each. -/
abbrev Engine (N : ℕ) := List (Finset (Fin N)) → List (Finset (Fin N))

/-- The rounds given out so far, each with its list and the parties that still owe an answer. A round has ended once nobody
owes one. -/
def rounds (E : Engine N) : List (Finset (Fin N)) → List (Finset (Fin N) × Finset (Fin N))
  | [] => (E []).map fun L => (L, L)
  | H :: s => ((E (H :: s)).map fun L => (L, L)) ++ (rounds E s).map fun r => (r.1, r.2 ∩ H)

/-- Progress with no clock, beside the known cheaters `Y` and `h` more silent parties. Let at most `h` parties outside `Y` be
held in each step so far, any of them. If any part of `Y` and at most `h` others now fall silent for good, some round ends.
At `h = 0` this is progress on timely links. -/
def Progress (E : Engine N) (Y : Finset (Fin N)) (h : ℕ) : Prop :=
  ∀ s H, (∀ G ∈ H :: s, #(G \ Y) ≤ h) → ∃ n, ∃ r ∈ rounds E (List.replicate n H ++ s), r.2 = ∅

/-- A strategy of the scheduler reads the rounds, which show the lists and who owes an answer. It names the parties to hold in
the next step, or it stops. It reads nothing else of the engine. -/
abbrev Strategy (N : ℕ) := List (Finset (Fin N) × Finset (Fin N)) → Option (Finset (Fin N))

/-- The schedule after `n` moves of the strategy. -/
def play (σ : Strategy N) (E : Engine N) : ℕ → List (Finset (Fin N))
  | 0 => []
  | n + 1 => (σ (rounds E (play σ E n))).toList ++ play σ E n

/-- The schedule at which the strategy stops. -/
def schedule (σ : Strategy N) (E : Engine N) : List (Finset (Fin N)) :=
  play σ E (sInf {n | σ (rounds E (play σ E n)) = none})

/-- Hold one party of each round, the least that owes an answer and lies outside `A`. Stop once more than `h` rounds are
out. -/
def holdOne (A : Finset (Fin N)) (h : ℕ) : Strategy N := fun rs =>
  if h < rs.length then none else some (univ.filter fun x => ∃ r ∈ rs, IsLeast (r.2 \ A : Finset (Fin N)) x)

/-- **More than `h` rounds are out before one ends.** The scheduler never holds more than `h` parties, and none of `A`. If no
round is sent twice, each round belongs to a block of its own, so with `j` cheaters known and `h = f - j` the engine keeps
`f + 1 - j` blocks open. If it keeps one block open and sends its round again, then at `h = f` it sends the round `f + 1`
times, with no corrupt party. The engine is arbitrary, so this holds anew for each round. -/
def OpenRounds : Prop :=
  ∀ (N h : ℕ) (E : Engine N) (A : Finset (Fin N)), Progress E ∅ h → (∀ s, ∀ L ∈ E s, #A < #L) →
    let s := schedule (holdOne A h) E
    (∀ H ∈ s, #H ≤ h ∧ Disjoint H A) ∧ (∀ r ∈ rounds E s, r.2 ≠ ∅) ∧ h < (rounds E s).length

/-! ## The whole run

The run has one stage for each cheater. A party follows the protocol until its stage, and from then on it lies in each round
that lists it. A stage begins with rounds that nobody has answered, for blocks that are not yet lost, and plays one
schedule in which no round ends. Then the scheduler holds nobody until the lies have shown. If no round is sent twice, a
round of the stage whose list holds a cheater loses its block: it gets a false answer, or it never ends. Lists of cheaters
are written newest first. -/

/-- A design reads the earlier stages, each with its cheater and its schedule, and gives the engine of the next stage. So it
knows all earlier cheaters, and it may list them again or not. -/
abbrev Design (N : ℕ) := List (Fin N × List (Finset (Fin N))) → Engine N

/-- A scheduler gives the schedule of a stage, from the engine, the new cheater and the earlier ones. -/
abbrev Scheduler (N : ℕ) := Engine N → Fin N → List (Fin N) → List (Finset (Fin N))

/-- The scheduler that picks a strategy from the cheaters and follows it. -/
def online (σ : Fin N → List (Fin N) → Strategy N) : Scheduler N := fun E x xs => schedule (σ x xs) E

/-- Hold one party of each round, blind to the new cheater, with the bound `h j` after `j` cheaters. -/
def blind (h : ℕ → ℕ) : Scheduler N := online fun _ xs => holdOne ∅ (h xs.length)

/-- Hold one party of each round, and never the new cheater. -/
def sparing (h : ℕ → ℕ) : Scheduler N := online fun x xs => holdOne {x} (h xs.length)

/-- Each list has at least `ℓ` parties, and after `j < f` cheaters there is progress beside them and `h j` more silent parties.
With `f` faulty parties borne and no clock, `h j = f - j`: parties that are only late look like parties that have crashed. -/
structure Robust (D : Design N) (ℓ f : ℕ) (h : ℕ → ℕ) : Prop where
  lists : ∀ p s, ∀ L ∈ D p s, ℓ ≤ #L
  progress : ∀ p, p.length < f → Progress (D p) (p.map Prod.fst).toFinset (h p.length)

variable (D : Design N) (S : Scheduler N)

/-- The stages that the cheaters so far have played. -/
def past : List (Fin N) → List (Fin N × List (Finset (Fin N)))
  | [] => []
  | x :: xs => (x, S (D (past xs)) x xs) :: past xs

/-- The rounds of the stage of `x`, after the cheaters `xs`. -/
def stage (x : Fin N) (xs : List (Fin N)) : List (Finset (Fin N) × Finset (Fin N)) :=
  rounds (D (past D S xs)) (S (D (past D S xs)) x xs)

/-- No round ends inside the schedule of a stage. -/
def Quiet : List (Fin N) → Prop
  | [] => True
  | x :: xs => Quiet xs ∧ ∀ r ∈ stage D S x xs, r.2 ≠ ∅

/-- The number of rounds lost: in each stage, those whose list holds a cheater. These are blocks if no round is sent twice. -/
def lost : List (Fin N) → ℕ
  | [] => 0
  | x :: xs => lost xs + (stage D S x xs).countP fun r => ∃ y ∈ x :: xs, y ∈ r.1

/-- The mean over all orders of `f` distinct cheaters. The corrupt set is drawn before the run. -/
def mean (f : ℕ) (g : List (Fin N) → ℕ) : ℝ :=
  (∑ c : Fin f → Fin N with Function.Injective c, (g (List.ofFn c) : ℝ)) / #{c : Fin f → Fin N | Function.Injective c}

/-- **Every design loses blocks on average.** In the stage after `j` cheaters, `h j + 1` rounds are out, and each holds a
cheater with chance at least `ℓ / (N - j)`. -/
def Average : Prop :=
  ∀ (N ℓ f : ℕ) (h : ℕ → ℕ) (D : Design N), 0 < ℓ → ℓ + f ≤ N → Robust D ℓ f h →
    (∀ xs, xs.length ≤ f → Quiet D (blind h) xs) ∧
      ∑ j ∈ range f, (h j + 1) * ℓ / (N - j : ℝ) ≤ mean f (lost D (blind h))

/-- **With no clock**, at `N = 3 f + 1` with lists of `2 f + 1` or more, the blind scheduler makes a design lose a share
`(2 f + 1)/(3 f + 1)` of `f (f + 3)/2` blocks on average. The design may use coins `ω` of any weights `w`. -/
def NoClock : Prop :=
  ∀ (f : ℕ) (Ω : Type) [Fintype Ω] (w : Ω → ℝ) (D : Ω → Design (3 * f + 1)), (∀ ω, 0 ≤ w ω) → ∑ ω, w ω = 1 →
    (∀ ω, Robust (D ω) (2 * f + 1) f (f - ·)) →
    (2 * f + 1) / (3 * f + 1) * (f * (f + 3) / 2) ≤ ∑ ω, w ω * mean f (lost (D ω) (blind (f - ·)))

/-- **Nearly all of these blocks are lost.** Let lists have `N - f` parties or more. A scheduler that knows the cheater has one
strategy against all designs, with any coins. It spoils at least the sum over `j < f` of `f + 1 - j - 2 (f - j)/(N - j)` blocks on
average. At `N = 3 f + 1` a design loses all but `2 f / 3` of `f (f + 3)/2` blocks or more: at least 40.7 of 44 at 25 parties,
and 581 of 594 at 100. -/
def Sharp : Prop :=
  ∀ N ℓ f : ℕ, N ≤ ℓ + f → 2 * f + 2 ≤ N → ∃ σ : Fin N → List (Fin N) → Strategy N,
    ∀ (Ω : Type) [Fintype Ω] (w : Ω → ℝ) (D : Ω → Design N), (∀ ω, 0 ≤ w ω) → ∑ ω, w ω = 1 →
      (∀ ω, Robust (D ω) ℓ f (f - ·)) →
      let loss := ∑ ω, w ω * mean f (lost (D ω) (online σ))
      (∀ ω xs, xs.Nodup → xs.length ≤ f → Quiet (D ω) (online σ) xs) ∧
      ∑ j ∈ range f, (f + 1 - j - 2 * (f - j) / (N - j) : ℝ) ≤ loss ∧
      (N = 3 * f + 1 → f * (f + 3) / 2 - 2 * f / 3 ≤ loss ∧ (f = 8 → 40.7 ≤ loss) ∧ (f = 33 → 581 ≤ loss))

/-- **The bound is close.** At `N = 3 f + 1` some design loses at most the sum over `j < f` of `f + 1 - j - (f - j)/(N - j)` blocks on average, under any
scheduler in this game, where the order of the cheaters is uniform and not the scheduler's choice. In the proof its first list in each stage has `2 f + 1`
parties only. At 25 parties it loses at most 42.4 blocks. -/
def Close : Prop :=
  ∀ f : ℕ, ∃ D : Design (3 * f + 1), Robust D (2 * f + 1) f (f - ·) ∧
    ∀ S, (∀ xs, xs.Nodup → xs.length ≤ f → Quiet D S xs) →
      mean f (lost D S) ≤ ∑ j ∈ range f, (f + 1 - j - (f - j) / (3 * f + 1 - j) : ℝ) ∧ (f = 8 → mean f (lost D S) ≤ 42.4)

/-- Each list holds all free parties: those that are no earlier cheater and were not held in the last step. -/
def ListsAllFree : Prop := ∀ p s, ∀ L ∈ D p s, ∀ x, x ∉ p.map Prod.fst → x ∉ s.headD ∅ → x ∈ L

/-- **A design that lists all free parties loses `f (f + 3)/2` blocks**, whoever the cheaters are. At `N = 3 f + 1` one such
design, which leaves out the earlier cheaters, loses no more in this game under any scheduler. -/
def AllFree : Prop :=
  (∀ (N ℓ f : ℕ) (D : Design N) (xs : List (Fin N)), 1 < ℓ → Robust D ℓ f (f - ·) → ListsAllFree D → xs.Nodup →
    xs.length = f → Quiet D (sparing (f - ·)) xs ∧ f * (f + 3) / 2 ≤ lost D (sparing (f - ·)) xs) ∧
  ∀ f : ℕ, ∃ D : Design (3 * f + 1), Robust D (2 * f + 1) f (f - ·) ∧ ListsAllFree D ∧
    ∀ S xs, xs.Nodup → xs.length = f → Quiet D S xs → lost D S xs ≤ f * (f + 3) / 2

/-- **On timely links the count is `f`.** With nobody held, some `f` cheaters spoil `f` blocks of any design. In the other
direction let blocks `t = 0, 1, …` run in turn, block `t` on the parties `listed t`. If each lost block names a faulty party
that it listed, and later blocks leave that party out, then no more blocks are lost than there are faulty parties. This
also covers one open block whose rounds are sent again. -/
def Timely : Prop :=
  (∀ (N ℓ f : ℕ) (D : Design N), 0 < ℓ → f ≤ N → Robust D ℓ f (fun _ => 0) →
    ∃ xs : List (Fin N), xs.Nodup ∧ xs.length = f ∧ Quiet D (blind fun _ => 0) xs ∧ f ≤ lost D (blind fun _ => 0) xs) ∧
  ∀ (N : ℕ) (faulty : Finset (Fin N)) (listed : ℕ → Finset (Fin N)) (lostBlocks : Finset ℕ) (named : ℕ → Fin N),
    (∀ t ∈ lostBlocks, named t ∈ faulty ∩ listed t ∧ ∀ u > t, named t ∉ listed u) → #lostBlocks ≤ #faulty

/-! ## Restarts

A step now holds some parties back and starts a new life of others. A new life cannot serve in a block that was dealt before
it. A block is named by the time of its deal, the number of steps before it, and its round may be sent again. -/

/-- An engine gives out rounds, each with the time at which its block was dealt, and its list. -/
abbrev Dealer (N : ℕ) := List (Finset (Fin N) × Finset (Fin N)) → List (ℕ × Finset (Fin N))

/-- The parties that began a new life after time `t`. -/
def gone (t : ℕ) : List (Finset (Fin N) × Finset (Fin N)) → Finset (Fin N)
  | [] => ∅
  | m :: s => if t ≤ s.length then m.2 ∪ gone t s else ∅

/-- The rounds given out so far, each with the time of its deal and the parties that still owe an answer. -/
def owed (E : Dealer N) : List (Finset (Fin N) × Finset (Fin N)) → List (ℕ × Finset (Fin N))
  | [] => E []
  | m :: s => E (m :: s) ++ (owed E s).map fun r => (r.1, r.2 ∩ (m.1 ∪ gone r.1 (m :: s)))

/-- **Faked restarts strand any number of blocks.** Let lists have `N - f` parties or more, and let some round end beside the
`f` silent parties `H` after any finite number of restarts of `x`. If `H` is delayed and `x` announces new lives, then for
each `k` a time comes at which rounds of `k` blocks are out and none has ended. -/
def Stranded : Prop :=
  ∀ (N ℓ f : ℕ) (E : Dealer N) (H : Finset (Fin N)) (x : Fin N), N ≤ ℓ + f → #H = f → x ∉ H →
    (∀ s, ∀ r ∈ E s, r.1 ≤ s.length ∧ ℓ ≤ #r.2) →
    (∀ s : List (Finset (Fin N) × Finset (Fin N)), (∀ m ∈ s, m.1 = H ∧ m.2 ⊆ {x}) →
      ∃ n, ∃ r ∈ owed E (List.replicate n (H, ∅) ++ s), r.2 = ∅) →
    ∀ k, ∃ s, (∀ r ∈ owed E s, r.2 ≠ ∅) ∧ (∀ m ∈ s, m.1 = H ∧ m.2 ⊆ {x}) ∧ k ≤ #((owed E s).map Prod.fst).toFinset
end LowerBounds.Copies.Burned
