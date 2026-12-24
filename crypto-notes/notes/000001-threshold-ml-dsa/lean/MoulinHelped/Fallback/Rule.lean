import Common.MLDSA
/-! # The rule for the kind of the next online phase

The coordinator keeps a log of its online phases, newest first. It fixes a limit and counts four-round attempts since the last
signature, in all and for each message. The rule gives the number of attempts that the next phase takes in four rounds, where 0
means six rounds. -/
namespace MoulinHelped.Fallback
open Common

/-- An online phase: the message, the kind, whether all helpers were reachable at its start, whether it ended with a finding, the
number of helpers, its attempts, and the valid signatures that it gave. -/
structure Spent where (msg : Bytes) (four linked finding : Bool) (helpers attempts signatures : ℕ)
abbrev Log := List Spent

/-- The attempts of the phases that meet P, since the last signature. -/
def since (P : Spent → Bool) : Log → ℕ | [] => 0 | x :: l => if 0 < x.signatures then 0 else (if P x then x.attempts else 0) + since P l
/-- The larger of the two counts: in all, and on message m since its own last signature. -/
def count (P : Spent → Bool) (l : Log) (m : Bytes) : ℕ := max (since P l) (since P (l.filter (·.msg = m)))
/-- The rule of section 5 of specs/moulin-helped.md, for a request that offers this many attempts. -/
def allows (limit : ℕ) (l : Log) (m : Bytes) (offered : ℕ) (linked : Bool) : ℕ := let n := count (·.four) l m
  if n < limit then min offered (limit - n) else if linked then 0 else offered

/-- What the rule bounds, for each phase of the log. Below the limit a phase takes four rounds, and both counts stay within the
limit. From the limit on it takes six rounds exactly if all helpers are reachable, which holds if the batch has none. An attempt
counts at most one signature. -/
def Bounded (limit : ℕ) (log : Log) : Prop := ∀ x l, x :: l <:+ log → let n := count (·.four) l x.msg
  x.signatures ≤ x.attempts ∧ (x.helpers = 0 → x.linked) ∧ (n < limit → x.four ∧ n + x.attempts ≤ limit) ∧ (limit ≤ n → (x.four ↔ ¬ x.linked))
/-- At each earlier state of the log, both counts of the four-round phases that started with all helpers reachable are within the
limit. -/
def LinkedBounded (limit : ℕ) (log : Log) : Prop := ∀ l, l <:+ log → ∀ m, count (fun x => x.four ∧ x.linked) l m ≤ limit
/-- The six-round phases that ended with no finding. -/
def sixEnded (l : Log) : List Spent := l.filter fun x => ¬ x.four ∧ ¬ x.finding
end MoulinHelped.Fallback
