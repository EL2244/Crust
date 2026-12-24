import Gyre.Party.Statement.Coordinator
import Refine.Gyre.Proof.Defs
/-! # What holds of the specification's coordinator between its steps -/
noncomputable section
namespace Refine.Gyre
open Common
open _root_.Gyre _root_.Gyre.Party
variable (O : Oracles)

/-- The two parties that an objection names. -/
def pairOf (r : Bytes) : ℕ × ℕ := ((r.getD 0 0).val, (r.getD 1 0).val)
def codeOf (y : ℕ × ℕ) : ℕ := 256 * y.1 + y.2
/-- A rising list of parties from the list `within`. -/
def Among (l within : List ℕ) : Prop := l.Pairwise (· < ·) ∧ ∀ i ∈ l, i ∈ within
/-- Answers of members, in rising order, none empty and none long. -/
def Ans (d : Lead) (a : Party.Answers) : Prop := Among (a.map (·.1)) d.members ∧ ∀ x ∈ a, x.2 ≠ [] ∧ x.2.length < 2 ^ 40
/-- What holds at every point. -/
structure Firm (d : Lead) : Prop where
  (valid : d.task.Valid O) (made : ∃ b, batchOf O d.task b = some d.batch) (sane : Sane d.batch) (f : d.batch.f = d.task.who.f)
  (within : ∀ i ∈ d.batch.listed, i ∈ d.task.who.all)
  (count : d.task.who.T ≤ d.batch.listed.length ∧ d.batch.listed.length ≤ d.task.who.T + d.task.who.f)
  (len : d.batch.len = d.task.rows d.batch.listed.length + 16)
  (fits : d.book.Fits d.task.who.keys.length) (members : Among d.members d.batch.listed) (many : d.task.who.T ≤ d.members.length)
  (seen : d.seen.length = d.batch.listed.length) (sent : d.sent.length = d.batch.listed.length)
  (away : d.away.length = d.batch.listed.length) (behind : d.behind.length = d.batch.listed.length)
  (log : ∀ e ∈ d.log, e.common ≠ [] ∧ (e.own = [] ∨ e.own.length = d.members.length) ∧ e.replies.length = d.batch.listed.length)
  (start : ∃ e ∈ d.log[0]?, e.common.head? = some 1 ∧ e.own = [])
  (objections : (d.objections.map codeOf).Pairwise (· < ·) ∧ ∀ y ∈ d.objections, y.1 ∈ d.members ∧ y.2 ∈ d.members)
  (active : Among d.request.active d.members) (blocks : Among d.request.blocks (upTo d.members.length))
  (senders : Among (d.vouched.2.1.map (·.1)) d.batch.listed) (lacking : Among d.lacking d.members)
  (sums : d.sums.length ≤ 2 ^ 23)
  (gifts : Among (d.gifts.map (·.1)) d.members ∧
    ∀ x ∈ d.gifts, x.2.length = 1 + 64 * d.newcomers + sigBytes + d.newcomers * (kemBytes + packedLen 1280))
/-- The message that passed on tags last has room before them. -/
def Tagged (d : Lead) : Prop := d.vouched.1 = 0 ∨
  ∃ e ∈ d.log[d.vouched.1]?, e.own.length = d.members.length ∧ ∀ b ∈ e.own, d.vouched.2.2 ≤ b.length
/-- The test has gone out. -/
def Tested' (d : Lead) : Prop := 2 ≤ d.log.length ∧ d.headers.length = d.members.length ∧ d.seals.length = d.members.length ∧
  ∀ s ∈ d.seals, s.length = d.batch.listed.length * sealBytes
/-- The dealings are awaited. -/
def Undealt (d : Lead) : Prop := d.log.length = 1 ∧ d.members = d.batch.listed ∧ d.headers = [] ∧ d.seals = [] ∧ d.vouched.1 = 0 ∧
  d.request.active = [] ∧ d.request.blocks = []
/-- A batch that runs, with no round aside. -/
structure Open (d : Lead) : Prop extends Firm O d where
  (side : d.side = .none) (noGifts : d.gifts = []) (tagged : Tagged d)
  (stage : (d.mode = .dealing → Undealt d) ∧ (d.mode ≠ .dealing → Tested' d))
/-- What holds between calls. The flags say that parts are awaited, that a request to sign awaits its echo, and that the
first round after the test is past. -/
structure Tidy (d : Lead) (summing asked late : Prop) : Prop extends Firm O d where
  live : d.mode ≠ .over → d.gifts = [] ∧ Tagged d ∧ (d.log.length ≤ 2 → d.objections = []) ∧
    ((d.mode = .dealing → Undealt d ∧ d.side = .none) ∧ (d.mode ≠ .dealing → Tested' d)) ∧
    (summing → d.mode ≠ .dealing) ∧ (asked → 3 < d.log.length ∧ d.vouched.1 + 1 < d.log.length) ∧
    (late → 3 ≤ d.log.length) ∧
    (d.side ≠ .none → Ans d d.held ∧ (∀ x ∈ d.held, x.1 ∉ d.lacking) ∧ d.vouched.1 + 1 = d.log.length ∧ d.vouched.1 ≠ 0 ∧
      (d.mode = .running → d.locked = true → ∀ k, d.plan ≠ .ask k))
end Refine.Gyre
