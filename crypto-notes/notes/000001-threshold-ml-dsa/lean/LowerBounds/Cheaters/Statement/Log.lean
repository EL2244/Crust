import Common.Tools.Mean
/-! # On a log with no bound on delay, a slow party looks silent

Requests and answers appear on a log. Each party reads the blocks so far and may post one entry. The scheduler gives
each post a delay, which has no bound, and the next block holds every post that is due at its height. A judge reads the
log up to some height `H`.

* `SlowLooksSilent`: let a corrupt `i` stop posting from any moment that it chooses by reading the log (say, once it
  has read its request). The scheduler `slow`, which delays each post of `i` past `H` from that moment on and reads
  nothing but the log, makes the log up to `H` the same when `i` is honest and its answers are merely slow. So a judge
  that names `i` at height `H` names it there also when `i` is honest. Parties have no private links, and hand in
  nothing but their posts.
* `PostsEnter`: the slow run is a fair one: every post enters the log, at the height its delay gives.

**Way out.** A bound on delay: then an answer that is missing by the bound shows silence. -/
noncomputable section
namespace LowerBounds.Cheaters
open Classical Common
open scoped ENNReal

/-- A block: the entries it holds, each with its author. -/
abbrev Block (ι E : Type) := Set (ι × E)

/-- A log: its blocks so far, oldest first, and the posts that wait, by the height at which they enter. -/
structure Ledger (ι E : Type) where
  blocks : List (Block ι E)
  due : ℕ → Block ι E

variable {ι E : Type}

/-- One step. Each party reads the blocks and may post one entry (`post`), the scheduler gives each post a delay
(`delay`, any function of the blocks), and a new block holds all posts due at its height. A delay of 0 puts a post in
the next block. -/
def Ledger.step (post : ι → List (Block ι E) → Option E) (delay : ι → List (Block ι E) → ℕ) (L : Ledger ι E) :
    Ledger ι E :=
  let due := fun k => L.due k ∪ {x | post x.1 L.blocks = some x.2 ∧ L.blocks.length + delay x.1 L.blocks = k}
  ⟨L.blocks ++ [due L.blocks.length], due⟩

/-- The log after `h` steps. -/
def ledger (post : ι → List (Block ι E) → Option E) (delay : ι → List (Block ι E) → ℕ) : ℕ → Ledger ι E
  | 0 => ⟨[], fun _ => ∅⟩
  | h + 1 => (ledger post delay h).step post delay

/-- The code of the parties when `i` is corrupt and stops posting whenever `stop` holds of the blocks it reads. -/
def stopping (post : ι → List (Block ι E) → Option E) (i : ι) (stop : List (Block ι E) → Prop) :
    ι → List (Block ι E) → Option E :=
  fun j b => if j = i ∧ stop b then none else post j b

/-- The scheduler that delays each post of `i` by `H` whenever `stop` holds of the blocks, and follows `delay` otherwise. -/
def slow (delay : ι → List (Block ι E) → ℕ) (i : ι) (stop : List (Block ι E) → Prop) (H : ℕ) :
    ι → List (Block ι E) → ℕ := fun j b => if j = i ∧ stop b then H else delay j b

/-- **A slow party looks silent.** For every code, scheduler, party `i`, rule for stopping and height `H`, the scheduler
`slow` makes the first `H` blocks of the run with honest `i` equal to those of the run where `i` stops. -/
def SlowLooksSilent : Prop :=
  ∀ (ι E : Type) (post : ι → List (Block ι E) → Option E) (delay : ι → List (Block ι E) → ℕ) (i : ι)
    (stop : List (Block ι E) → Prop) (H : ℕ),
      (ledger post (slow delay i stop H) H).blocks = (ledger (stopping post i stop) delay H).blocks

/-- **Every post enters.** A post made at height `h` lies in the block at height `h` plus its delay. -/
def PostsEnter : Prop :=
  ∀ (ι E : Type) (post : ι → List (Block ι E) → Option E) (delay : ι → List (Block ι E) → ℕ) (h : ℕ) (j : ι) (e : E),
    post j (ledger post delay h).blocks = some e →
      (j, e) ∈ (ledger post delay (h + delay j (ledger post delay h).blocks + 1)).blocks.getD
        (h + delay j (ledger post delay h).blocks) ∅

end LowerBounds.Cheaters
