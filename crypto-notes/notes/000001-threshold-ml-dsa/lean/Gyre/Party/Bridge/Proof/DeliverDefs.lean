import Gyre.Party.Bridge.Proof.DeliverValues
import Gyre.Party.Proof.AlgebraEnter
import Gyre.Party.Proof.AlgebraBlocks
import Gyre.Party.Proof.AlgebraSeeded
/-! # A member on bytes and its typed process -/
noncomputable section
namespace Gyre.Party.Bridge
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest Primitives Seeds Service Book)
open Gyre.Keyed.Typed (In Node Code Record)
variable {p : Setup} {κ : Fixed} (gt : (x : In p (prims κ)) → x.Out) (gp : Table) (z : Seeds p.N (prims κ))
abbrev TProc (p : Setup) (κ : Fixed) := Gyre.Keyed.Typed.Proc p (prims κ)
abbrev TBatch (p : Setup) (κ : Fixed) := Gyre.Keyed.Typed.Batch p (prims κ)

/-- The record is valid, and the service holds its keys and links. -/
structure Ground (v : Drawn.Vault p) (c : Committee) (c₀ : Record p (prims κ)) (b : Book p.N (prims κ)) : Prop where
  sizes : c.keys.length = p.N ∧ c.T = p.T ∧ c.f = p.f ∧ 1 ≤ p.f
  keys : ∀ j, (c₀.keys j).1 = c.keys.getD j.val [] ∧ (c₀.keys j).2 = c.linkKey (num j) ∧ (c.keys.getD j.val []).length = 2592 ∧
    (c.linkKey (num j)).length = kemBytes ∧ κ.validKey (c.linkKey (num j))
  verify : ∀ j m σ, look z b (.verify j m σ) ↔ κ.verify (c.keys.getD j.val []) m σ
  link : ∀ i ∉ p.C, ∀ l, look z b (.link i l) = some ((prims κ).wrap (c.linkKey (num l)) (bitsOf (v.coins i l)))
  apart : ∀ l l' : Party p, (seen κ gt gp).digest 9 (c.linkKey (num l)) = (seen κ gt gp).digest 9 (c.linkKey (num l')) → l = l'
  kem : ∀ i ∉ p.C, (z.kem i).2 = List.ofFn (v.kem i)
  distinct : c.keys.Nodup
  name : c.name (seen κ gt gp) = digestBytes c₀.name
/-- What holds of a member in each phase. -/
structure Base (c : Committee) (x : Member) (t : TProc p κ) : Prop where
  me : x.me = num t.party ∧ t.party ∉ p.C
  task : x.task.who = c ∧ x.task.kind ≠ .reshare ∧ x.task.target = none ∧ x.task.wide = wd ∧ t.job = typedJob x.task ∧
    x.task.Means (t.job.task (p := p) t.key.1 t.key.2.1)
  sign : x.task.kind = .sign → 1 ≤ x.task.attempts ∧ x.task.attempts ≤ 64 ∧ 1 ≤ x.task.atOnce ∧ x.task.atOnce ≤ 8
  name : x.task.name (seen κ gt gp) = digestBytes t.task
  key : (x.task.sharing.isSome ↔ x.task.kind = .sign) ∧ ∀ s ∈ x.task.sharing, s.rho = t.key.1 ∧ s.t = t.key.2.1 ∧
    keyName (seen κ gt gp) s.rho s.t = digestBytes t.key.2.2 ∧ s.name.length = 64
  share : x.s1 = t.s1
  hello : x.hello.take helloHead = digestBytes t.nonce ++ (show Bytes from t.spare.1) ∧ x.spareSeed = t.spare.2 ∧
    (show Bytes from t.spare.1).length = kemBytes ∧ x.spareSeed.length = 64
  approved : ∀ d ∈ x.approved, ∃ e ∈ t.approved, d = digestBytes e
def members (B : TBatch p κ) : Finset (Party p) := {i | (B.M i).isSome}
/-- A member that has dealt in the batch `B`. -/
structure Dealt (x : Member) (w : Drawn.Wallet p) (t : TProc p κ) (B : TBatch p κ) : Prop where
  batch : t.batch = some B
  sid : x.batch.sid = digestBytes B.sid
  listed : x.batch.listed = Party.rising (members B) ∧ t.party ∈ members B ∧ p.T ≤ #(members B) ∧ #(members B) ≤ p.T + p.f
  spare : ∀ l, ∀ m ∈ B.M l, x.batch.spare.getD (x.batch.listed.idxOf (num l)) [] = m.2 ∧ κ.validKey m.2 ∧ (show Bytes from m.2).length = kemBytes
  objections : ∀ l i, (num l, num i) ∈ x.batch.objections ↔ (l, i) ∈ B.objections
  size : x.batch.f = p.f ∧ x.batch.len = Gyre.Keyed.Typed.rows t.job B.M + 16 ∧ x.task.rows #(members B) = Gyre.Keyed.Typed.rows t.job B.M ∧
    Gyre.Keyed.Typed.rows t.job B.M ≤ p.rows
  keys : x.seed = zeros 32 ∧ (t.out = fun l => bitsOf (w.keys l)) ∧ t.coins = fun l => bitsOf (w.coins l)
  own : ∃ h u, t.own = some (h, u) ∧ ∀ l, ((u l).isSome ↔ l ∈ members B ∧ l ≠ t.party) ∧
    ∀ a ∈ u l, a.kappa = gt (.kappa (t.out l) B.sid t.party l)
variable (H : Bytes → Out) (E : Rho → Mat)
/-- The node of a plan as the code keeps it: it has left the program once it has stored. -/
def kept (c : Plan Fq) : Plan Fq := if c.front.1 = 7 then .stop else c
/-- The typed process stands at the view of the member, after the events `rest`, at the node `c` before the lock is read. -/
structure At (r : Run) (t : TProc p κ) (B : TBatch p κ) (D : Finset (Party p)) (rest : View p) (V : Digest) : Prop where
  live : t.halted = false
  seen : t.seen = some ⟨D, rest, V⟩
  view : r.view = digestBytes V
  tame : Tame (t.plan su H E B ⟨D, rest, V⟩)
/-- The dealers and the keys that the member holds from them. -/
structure Holds (r : Run) (t : TProc p κ) (B : TBatch p κ) (D : Finset (Party p)) : Prop where
  members : r.members = Party.rising D ∧ D ⊆ members B ∧ t.party ∈ D ∧ p.T ≤ #D
  got : r.got.length = #D ∧ (∀ l ∈ D, l ≠ t.party → r.got.getD (r.members.idxOf (num l)) [] = (t.keys l).elim (zeros 32) bytesOf) ∧
    ∀ l, l ∉ D ∨ l = t.party → t.keys l = none
/-- A member that runs. It follows its typed process, or both have left the program. -/
structure Live (x : Member) (r : Run) (t : TProc p κ) (B : TBatch p κ) (D : Finset (Party p)) : Prop extends Holds r t B D where
  said : ∀ y, y ∈ x.stated ∨ y ∈ x.earlier → ∃ e ∈ t.said, y = digestBytes e
  voted : r.vote ≠ .none → r.locked = false ∧ t.halted = true ∧ gt (.hash (.statement 7 B.sid 0 0)) ∈ t.said
  view : r.view.length = 64
  place : (t.halted = true ∧ r.locked = false ∧ (r.plan = .stop ∨ r.vote ≠ .none) ∧ (Gyre.Keyed.Typed.place su H E t).2 = false) ∨
    ∃ rest V, At H E r t B D rest V ∧ r.vote = .none ∧ (∀ l ∈ D, l ≠ t.party → (t.keys l).isSome) ∧
      let y := marks (t.plan su H E B ⟨D, rest, V⟩) rest
      r.plan = kept y.1 ∧ r.locked = y.2.1 ∧ r.shown = y.2.2 ∧
      (r.plan.front.1 = 2 → gt (.hash (.statement (Member.echoKind r) B.sid V 0)) ∈ t.said) ∧
      ∀ v note k, r.plan = .show v note k → gt (.hash (.statement (Member.showKind r) B.sid V (gt (.hash (.body v))))) ∈ t.said
/-- The keys that a test opens. -/
def keysAt (O : Oracles) (x : Member) (D : List ℕ) (b : Bytes) : List (Option Bytes) := D.mapIdx fun k i => if i = x.me then some (zeros 32) else
  x.batch.unseal O ((x.me, i) ∈ x.batch.objections) i x.me (if (x.me, i) ∈ x.batch.objections then x.spareSeed else O.linkKemSeed x.link)
    ((x.parcel D b k).take sealBytes) (cut (x.parcel D b k) sealBytes 64)
/-- The phases before the program. -/
def Waits (x : Member) (t : TProc p κ) (B : TBatch p κ) (header : Bytes) (own : List Fq) : Prop :=
  (∃ h u, t.own = some (h, u) ∧ header = Head.bytes h ∧ h.digests.length = #(members B) ∧
    ∑ e, point t.party ^ e.val • Gyre.Keyed.Typed.coefficients (Gyre.Keyed.Typed.listed B.M) t.party h.sums e =
      Engine.total (gt (.coin (gt (.hash (.gamma B.sid t.party h.digests))))) t.mine) ∧
    own.length = x.batch.len ∧ Gyre.Keyed.Typed.embed (Gyre.Keyed.Typed.rows t.job B.M) own = t.mine ∧
    t.seen = none ∧ t.halted = false ∧ x.stated = none ∧ x.earlier = none ∧ ∀ l, t.keys l = none
def Phased (O : Oracles) (x : Member) (w : Drawn.Wallet p) (t : TProc p κ) : Prop := match x.phase with
  | .hello _ => t.batch = none ∧ t.seen = none ∧ t.halted = false ∧ t.objected = ∅ ∧ x.stated = none ∧ x.earlier = none ∧ ∀ l, t.keys l = none
  | .dealt header own got => ∃ B, Dealt gt x w t B ∧ Waits gt x t B header own ∧ got = [] ∧ t.objected = ∅
  | .objected own got missing failed test => ∃ B header, Dealt gt x w t B ∧ Waits gt x t B header own ∧ t.objected = setOf missing ∧
      test.length < 2 ^ 62 ∧ ∃ D req, x.wellFormed O header test = some (D, req) ∧ got = (keysAt O x D test).map (·.getD (zeros 32)) ∧
        missing = ((D.zip (keysAt O x D test)).filter fun a => a.2 = none ∧ (x.me, a.1) ∉ x.batch.objections).map (·.1) ∧
        (failed ↔ ∃ a ∈ D.zip (keysAt O x D test), a.2 = none ∧ (x.me, a.1) ∈ x.batch.objections)
  | .running r => ∃ B D, Dealt gt x w t B ∧ Live gt H E x r t B D
/-- What plans of the code's tasks meet: vectors are short, few challenges follow one another, and few openings make one use. -/
def Neat (p : Setup) : Prop := ∀ H E n s1 τ (task : Engine.Task p) (V : View p), (∀ a w B, task = .sign a w B → w < 8 ∧ B ≤ 64) →
  let y := marks (program su H E n s1 τ task) V
  y.1.front.2.1.length ≤ 2 ^ 24 ∧ y.2.2 ≤ 3 ∧
    (∀ e : Event p, (advance y e).1.front.1 = 7 → (∃ o, e = .shown o) ∧ (y.1.pre e).front.1 = 7 ∧ y.2.1 = true) ∧ (y.1.front.1 = 4 → y.2.1 = true) ∧
    ∀ W : View p, (∀ e ∈ W, ∃ γ, e = .coin γ) →
    (marks (program su H E n s1 τ task) (V ++ W)).1.front.1 = 1 → W.length < 60
end Gyre.Party.Bridge
