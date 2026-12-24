import Refine.SeedEngineFirm.Statement.HonestAccount
import Refine.SeedEngineFirm.Statement.Safe
/-! # The rows of an honest prover are zero

These claims read no code. A party of a run keeps one set of keys, takes any replies, and its caller gives each vector once. -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest
open Aeneas Aeneas.Std Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Prove (Book)

/-- All points and public vectors that a holds stand in b. -/
def Within (a b : Mem) : Prop := (∀ w, (a.points w).There → b.points w = a.points w) ∧ ∀ u, (a.publics u).There → b.publics u = a.publics u
/-- The states of a party of a run or an audit on the keys k, up to its close. -/
inductive Ran (aes : Cipher) (k : keys.Keys) : Member → Prop
  | «open» (id coins : Array U8 64#usize) (names : Slice (Array U8 64#usize)) P x : FirmOk P →
      Member.open aes k (bytes id.val) (names.val.map (bytes ·.val)) P (bytes coins.val) = .ok x → Ran aes k x
  | grow x P y : Ran aes k x → FirmOk P → x.grow aes k P = (.ok (), y) → Ran aes k y
  | send x out y : Ran aes k x → x.send aes k = .ok (.ok out, y) → Ran aes k y
  | take x reply a : Ran aes k x → x.take aes k reply = .ok a → a.2.now ≠ .Stopped → Ran aes k a.2
  | settle x y : Ran aes k x → x.settle = (.ok (), y) → Ran aes k y
  | close x : Ran aes k x → Ran aes k x.close
  | gift x y : Ran aes k x → Gift x.toParty y → Within x.mem y.mem → Ran aes k (x.on y)
  | pour x t Q s u y : Ran aes k x → Stands Q s u → Alike Q x.plan t → x.pour t x.me u = (.ok (), y) → Within x.mem y.mem →
      (∀ a ∈ t.wires.val, (node x.plan a.2.val).op = .Given) → (∀ a ∈ t.publics.val, (shown x.plan a.2.val).given) → Ran aes k y

/-- g is a mirror of the holder and h a shadow on the plan of x. Each point is the sum of both parts. The shadow holds the public vectors,
and the holder reads them as zero, but for lists of picks and its copies of factors. -/
structure Split (x : Member) (g h : Glass) : Prop where
  plans : g.plan = x.plan ∧ h.plan = x.plan ∧ g.shadow = false ∧ h.shadow = true
  typed : (∃ M, IsMirror M g) ∧ ∃ M, IsMirror M h
  points : ∀ w, ((g.mem.points w).There ↔ (h.mem.points w).There) ∧
    ((g.mem.points w).There → (x.mem.points w).There → (g.mem.points w).add (h.mem.points w) = x.mem.points w)
  given : ∀ w < x.plan.nodes.val.length, (node x.plan w).op = .Given → (g.mem.points w).There → (x.mem.points w).There
  publics : ∀ u < x.plan.publics.val.length, let v := x.mem.publics u; let n := x.plan.publics.val.length
    h.mem.publics u = v ∧ ((g.mem.publics (u + n)).There → g.mem.publics (u + n) = v) ∧ ((g.mem.publics u).There →
      g.mem.publics u = if ∃ l, v = .lanes l then v else .zero (shown x.plan u).ring (shown x.plan u).count.val)
/-- Each kept wire and each place of a check serves once. Lines modulo 2^n have 17 bits, and lists of picks are lanes. -/
structure Once (x : Member) : Prop where
  kept : (x.plan.steps.val.filterMap (·.out)).Nodup
  checks : ((tallies x.plan).flatMap fun c => c.tests.val.flatMap fun t => nats t.levels.val ++ t.lasts.val.map (·.place.val)).Nodup
  wide : ∀ L ∈ x.plan.lines.val, ∀ n, L.ring = .Z n → n.val = 17
  picks : ∀ n ∈ x.plan.nodes.val, ∀ l p, n.op = .Pick l p → ∀ v, x.mem.publics p.val ≠ .q v
/-- **The two parts of a point add up.** If both mirrors form the wanted wires, they stay split. -/
def PartsAdd : Prop := Words64 → ∀ aes k x g h wanted, Either k → Ran aes k x → Once x → Split x g h → (∀ w ∈ wanted, w < x.plan.nodes.val.length) →
  let a := g.form aes (some k) x.names wanted; let b := h.form aes none x.names wanted
  a.1 = true → b.1 = true → Split x a.2 b.2

/-- The rows of both books have one shape, and their sum is zero once the inner values are entered. -/
def Clear (a b : Book) : Prop := a.Ok ∧ a.Closed ∧ b.Ok ∧ b.Closed ∧ SameShape a b ∧ let y := a.add b; (y.enter y.shortInner y.inner).Zero
/-- u and s read the closed run x up to round d, as its holder and as a shadow on its messages. -/
def ReadsRun (k : keys.Keys) (x : Member) (d : ℕ) (u s : Reading) : Prop := x.now = .Closed ∧ u.keys = some k ∧ s.keys = none ∧ Split x u.g s.g ∧
  u.names = x.names ∧ s.names = x.names ∧ s.record = u.record ∧ logAt x.plan x.views x.mem.publics d = some (logIn u.record) ∧
  ∀ r, s.msg r x.me = x.sent.getD r []
/-- **The rows on a check and on a closed attempt are zero** at a party that has followed its machine. -/
def RowsZero : Prop := Words64 → ∀ aes k x d u s (p o p' o' : Page) lines check g h, Either k → Ran aes k x → Once x → Rowed x.plan → ReadsRun k x d u s →
  p.j = x.me → o.j = x.me → (∃ c < (tallies x.plan).length, lines = under x.plan c ∧ check = some c) ∨
    (∃ e ≤ d, ∃ a, lines = audited x.plan e a ∧ check = none) →
  u.rows aes p lines check = some (.ok (), p', g) → s.rows aes o lines check = some (.ok (), o', h) → p'.Room 0 → o'.Room 0 →
  Clear p.book o.book → Clear p'.book o'.book ∧ Split x g h

end Refine.SeedEngineFirm.Honest
