import Common.Oracle
import Common.Dist

/-! # Robust signers: three counts that read no protocol

The queue of late parties bounds the number of events (part (d) of the theorems on progress). A uniform audited set finds false attempts often enough. A
process with these two facts and a chance of success for each tested attempt gives the count of part (e) of Theorem 4 in
proofs/frazil-robust.md. -/
noncomputable section
namespace RobustTables
open Common Finset Function Classical
open scoped ENNReal

/-! ## The queue of late parties -/
section Queue
variable {H : Type}
/-- The named parties, the late ones with the oldest first, and how often each party has joined the queue. -/
structure Line (H : Type) where (named : Finset H) (queue : List H) (stays : H → ℕ)
/-- A party is named, or misses a deadline. -/
inductive Fault (H : Type) | named (i : H) | late (i : H)
def Fault.party : Fault H → H | named i | late i => i
namespace Line
variable (f : ℕ) (L : Line H)
/-- If the queue holds more than `f` less the number of named parties, the entry with the fewest stays leaves, the oldest first. -/
def trim : Line H := if f < #L.named + L.queue.length then
  { L with queue := L.queue.eraseP fun i => decide (∀ l ∈ L.queue, L.stays i ≤ L.stays l) } else L
/-- A party that is named leaves the queue, and a late party that misses a further deadline keeps its one place. -/
def step : Fault H → Line H
  | .named i => trim f { L with named := insert i L.named, queue := L.queue.erase i }
  | .late i => if i ∈ L.named ∨ i ∈ L.queue then L else trim f { L with queue := L.queue ++ [i], stays := update L.stays i (L.stays i + 1) }
end Line
/-- The number of events: faults of a party that is neither named nor late. -/
def Line.events (f : ℕ) : Line H → List (Fault H) → ℕ
  | _, [] => 0
  | L, x :: l => (if x.party ∈ L.named ∨ x.party ∈ L.queue then 0 else 1) + Line.events f (L.step f x) l
end Queue
/-- **At most `f` events, or `s f`.** Let at most `f` parties be faulty, let only these be named or miss a deadline from now on, and let the queue be within its bound.
With no honest party in the queue there are at most `f` events. If no honest party has more than `s ≥ 1` stays, there are at most `s f`. -/
def Events : Prop := ∀ (H : Type) (f : ℕ) (C : Finset H) (L : Line H) (l : List (Fault H)), #C ≤ f → L.named ⊆ C → L.queue.Nodup →
  (∀ i ∈ L.queue, i ∉ L.named) → #L.named + L.queue.length ≤ f → (∀ x ∈ l, x.party ∈ C) →
  ((∀ i ∈ L.queue, i ∈ C) → L.events f l ≤ f) ∧ ∀ s, 1 ≤ s → (∀ i ∉ C, L.stays i ≤ s) → L.events f l ≤ s * f

/-! ## The audited set -/
/-- A uniform set of `n` members of `A`. -/
def subsets (A : Finset ℕ) (n : ℕ) : PMF (Finset ℕ) := if h : (A.powersetCard n).Nonempty then PMF.uniformOfFinset _ h else pure ∅
/-- **A uniform set of `a` among `b` misses `m` given ones with chance at most `x^m`,** for `x = 1 - a/b`. So `m` times this chance is at most `(b - a)/a` times the chance
that it meets them. -/
def Misses : Prop := ∀ (A U : Finset ℕ) (a : ℕ), U ⊆ A → 1 ≤ a → a ≤ #A →
  let miss := ((subsets A a).toOuterMeasure {K | Disjoint K U}).toReal
  miss ≤ (1 - a / #A : ℝ) ^ #U ∧ #U * miss ≤ (#A - a : ℝ) / a * (1 - miss)

/-! ## The count of attempts -/
/-- The numbers of the process: messages, the bound on events, the longest list, a bound on `(b - a)/a`, an upper bound on the chance that a live position passes, and a factor such that
`pass * accept` is a lower bound on the chance that a clean one signs. -/
structure Rates where (n f longest : ℕ) (ρ pass accept : ℝ)
/-- The moves of the cheaters and of chance. `batch` audits `a` of the attempts `A`, of which `U` are not clean. `test` tests a live position, with the law `o` of the verdict and
of the answer of Verify. `strike` is an event that spends `lost` listed attempts, and may take back the last signature. -/
inductive Stroke | batch (A U : Finset ℕ) (a : ℕ) | test (clean : Bool) (o : PMF (Bool × Bool)) | strike (lost : ℕ) (undo : Bool)
abbrev Stroke.Reply : Stroke → Type | batch .. => Finset ℕ | test .. => Bool × Bool | strike .. => Unit
/-- Signatures, events, attempts in stock that are not clean, spent attempts and spoiled releases. -/
structure Score where (signed events foul spent spoiled : ℕ := 0)
/-- One move. Cheaters act only while events are left, and positions are tested only while a message waits. A move outside the rules changes nothing. -/
def Rates.stroke (r : Rates) : (x : Stroke) → Score → PMF (x.Reply × Score)
  | .batch A U a, s => if U ⊆ A ∧ 1 ≤ a ∧ a ≤ #A ∧ (#A - a : ℝ) ≤ r.ρ * a ∧ s.events < r.f then
      (fun K => (K, if Disjoint K U then { s with foul := s.foul + #U } else { s with events := s.events + 1 })) <$> subsets A a
    else pure (∅, s)
  | .test clean o, s => if s.signed < r.n ∧ (o.toOuterMeasure {y | y.1}).toReal ≤ r.pass ∧
        if clean then r.pass * r.accept ≤ (o (true, true)).toReal else 0 < s.foul then
      (fun y => (y, { s with
        signed := s.signed + if y.1 ∧ y.2 then 1 else 0, foul := s.foul - if clean then 0 else 1, spent := s.spent + 1
        spoiled := s.spoiled + if ¬ clean ∧ y.1 ∧ ¬ y.2 then 1 else 0 })) <$> o
    else pure ((false, false), s)
  | .strike lost undo, s => pure ((), if lost ≤ r.longest ∧ s.events < r.f then
      { s with signed := s.signed - if undo then 1 else 0, events := s.events + 1, spent := s.spent + lost } else s)
/-- **The count** (Theorem 4 (e), for this process). Attempts that are not clean spoil at most `f p_t ρ` releases in the mean, and `n` messages spend at most
`(n + f + f p_t ρ)/(p_t p_f) + f n₁` listed attempts. No claim shows that the protocol is such a process. `Progress` bounds the events and `FewFoul` the attempts that are not clean, with the
further term `luck`. The chances here hold given all that the cheaters know, and are not the means of an honest run. So the term `n_u p_t (1 - p_f)/(p_t p_f)`
of Theorem 4 (e) in proofs/frazil-robust.md, which pays for
the cheaters' choice of the attempts that no live position tests, is absent here and stands in `Chosen`. Lists with no pick and the count of batches are left out. -/
def Spends : Prop := ∀ (r : Rates) (A : Prog Stroke Stroke.Reply Unit), 0 ≤ r.ρ → 0 < r.pass → 0 < r.accept → r.accept ≤ 1 →
  let law := lawWith r.stroke A {}
  mean law (·.2.spoiled) ≤ .ofReal (r.f * r.pass * r.ρ) ∧
  mean law (·.2.spent) ≤ .ofReal ((r.n + r.f + r.f * r.pass * r.ρ) / (r.pass * r.accept) + r.f * r.longest)

end RobustTables
