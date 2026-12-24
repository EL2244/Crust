import Gyre.Party.Proof.NamingDefs
/-! # Naming: the invariant -/
noncomputable section
namespace Gyre.Party.Naming
open Common Classical Polynomial
open Gyre.Engine (Plan)
variable {w : World} {c d : Lead} {M : Plan Two} {a : Answers}

namespace World
variable (w)
/-- The sets through which the member passes as it takes the messages. -/
def Trail (c : Lead) (M : Plan Two) (A : ℕ → Member → Prop) (i : ℕ) (y : Member) : Prop := ∃ S : ℕ → Member → Prop,
  S y.seen (bare y) ∧ y.seen ≤ c.log.length ∧
  (∀ k, k + 1 < c.log.length → w.Step i (S k) (msg c k i) (S (k + 1)) (fun _ => True) fun _ => False) ∧
  w.Step i (S (c.log.length - 1)) (msg c (c.log.length - 1) i) (S c.log.length) (fun b => ¬ Waits c → w.Good c M i b) (w.Certifies c M i) ∧
  (∀ z, S c.log.length z → w.At c M i z) ∧ ∀ z, S (c.log.length - 1) z → A i z
/-- The coordinator's counts enclose the member's count. -/
structure Counts (c : Lead) (A : ℕ → Member → Prop) (i : ℕ) (y : Member) : Prop where
  (low : c.seen.getD (c.place i) 0 ≤ y.seen) (high : c.away.getD (c.place i) false = true → y.seen ≤ c.sent.getD (c.place i) 0)
  (sent : c.sent.getD (c.place i) 0 ≤ c.log.length)
  (news : ¬ Waits c → c.side = .none → c.away.getD (c.place i) false = false → c.seen.getD (c.place i) 0 < c.log.length)
  (lacks : c.side ≠ .none → i ∈ c.lacking → c.away.getD (c.place i) false = false ∧ c.seen.getD (c.place i) 0 + 1 = c.log.length ∧
    (c.side = .attest → y.seen + 1 = c.log.length) ∧ (c.side = .again → ∀ y coins err, A i (bare y) →
      w.take i coins y (msg c (c.log.length - 1) i) = .error err → err ≠ .tooFew ∧ err ≠ .notApproved))
structure Inv (c : Lead) (xs : ℕ → Member) (M : Plan Two) (A : ℕ → Member → Prop) : Prop where
  (fair : c.book.Fair w.C w.x) (shape : w.Shape c M A) (held : c.side ≠ .none → ∀ y ∈ c.held, y.1 ∉ w.C → w.Good c M y.1 y.2)
  (member : ∀ i ∈ c.members, i ∉ w.C → c.behind.getD (c.place i) false = false → w.Trail c M A i (xs i) ∧ w.Counts c A i (xs i))
/-- The member takes the next message. -/
def Hop (c : Lead) (i : ℕ) (y : Member) (rep : Bytes) (last : Bool) (z : Member) : Prop := y.seen < c.log.length ∧ z.seen = y.seen + 1 ∧
  ∃ u coins v, bare u = bare y ∧ u.last = last ∧ w.take i coins u (msg c y.seen i) = .ok (rep, v) ∧ bare z = bare v
/-- It takes some messages in a row. -/
inductive Walk (c : Lead) (i : ℕ) : Member → Member → Prop
  | stay {y z} : bare z = bare y → z.seen = y.seen → Walk c i y z
  | hop {y z u rep last} : Walk c i y z → w.Hop c i z rep last u → Walk c i y u
abbrev Meets := Party.Meets w.O w.H w.E w.Ends w.dec w.assemble w.C w.x w.me w.link w.fresh
abbrev respond (i : ℕ) := Party.respond w.O w.H w.E w.Ends (w.me i)
/-- The premises of a round. -/
structure Round (c : Lead) (xs : ℕ → Member) (r : List (ℕ × Option Bytes)) (xs' : ℕ → Member) : Prop where
  (framed : c.Framed)
  (honest : ∀ i ∉ w.C, (xs' i = xs i ∧ ∀ b, (i, some b) ∈ r → c.Ended b) ∨ ∃ d, (i, d) ∈ c.outgoing ∧ xs' i = (w.respond i (xs i) d).2 ∧
    ∀ b, (i, some b) ∈ r → b ∈ (w.respond i (xs i) d).1 ∧ Verified w.O w.x w.me i b)
end World
end Gyre.Party.Naming
