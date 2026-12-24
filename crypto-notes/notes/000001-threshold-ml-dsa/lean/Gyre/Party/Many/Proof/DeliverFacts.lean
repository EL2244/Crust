import Gyre.Party.Many.Proof.DeliverSteps
/-! # What the proof of a running member takes from the equalities between bytes and typed values -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest)
open Gyre.Records.Typed (In tagsOn valid)
open Gyre.Party.Drawn (Wallet)
variable [Width] {p : Setup} {κ : Fixed} {K : ℕ} (gt : (x : In p (primitives p κ K)) → x.Out) (gp : Table) (z : Ring p (primitives p κ K))
/-- A member with its dealers and keys, in a valid record. -/
structure Setting (w : World p κ K) (t : TProc p κ K) (B : TBatch p κ K) (v : Locks p K) (c : Committee) (a : ℕ) (x : Member) (wl : Wallet p) (r : Run)
    (D : Finset (Party p)) : Prop where
  coded : Coded wd p
  sizes : Sizes κ
  ground : Ground gt gp z v w.s.seeds
  slot : Sits z w.s.seeds a t
  base : Base gt gp z.public c a x t
  dealt : Dealt gt x wl t B
  holds : Holds r t B D
/-- The tags on a statement. -/
def TagsEq : Prop := ∀ (p : Setup) κ K (gt : (x : In p (primitives p κ K)) → x.Out) gp z H E sign w t B v c a x wl r D (y : Shade p) (u : Pub p) (e : Digest),
  Setting gt gp z w t B v c a x wl r D → y.batch = x.batch → y.me = x.me → y.com = t.com → u.D = r.members →
  let O := ora κ gt gp v c a wl sign
  Gives gt gp z H E sign (tagsT κ K wd y u (digestBytes e) (evC gt z w.b (tagsOn t B.sid e))) w
    (((r.members.zip r.got).filter (·.1 ≠ x.me)).flatMap fun (l, k) => O.tag (O.tagKey k x.batch.sid l x.me) x.batch.sid x.me l (digestBytes e)) w
/-- The parts of the wanted blocks. -/
def PartsEq : Prop := ∀ (p : Setup) κ K (gt : (x : In p (primitives p κ K)) → x.Out) gp z H E sign w n t B v c a x wl r D rest V u k l req b i (y : Shade p),
  Setting gt gp z w t B v c a x wl r D → Going w n t B ⟨D, rest, V⟩ → r.view = digestBytes V → y.batch = x.batch → y.com = t.com →
  Records.Typed.place su H E t = (.sum u k, l) → u.length ≤ 2 ^ 24 → (req = ⟨[], []⟩ ∨ request b i r.members t.com.f = some req) →
  ∃ o, Gives gt gp z H E sign (moveT κ K (.parts n (groupsOf y req))) w o w ∧
    2 :: pack (req.blocks.flatMap fun b => if x.me ∈ req.group t.com.f b then
      (o.values.take (b * u.length / r.members.length)).drop ((b - 1) * u.length / r.members.length) else []) =
    x.parts (ora κ gt gp v c a wl sign) r u req
/-- Answers to objections, in each phase after the deal. -/
def AnswerEq : Prop := ∀ (p : Setup) κ K (gt : (x : In p (primitives p κ K)) → x.Out) gp z H E sign (w : World p κ K) t B v c a x wl (y : Shade p) b,
  Sizes κ → Rooted gt gp v z → Base gt gp z.public c a x t → Dealt gt x wl t B →
  w.s.procs[y.n]? = some t → y.batch = x.batch → y.me = x.me → y.task = x.task → y.com = t.com →
  let left := x.answer (ora κ gt gp v c a wl sign) b
  Gives gt gp z H E sign (answerT κ K wd y b) w (left.map (·.1)) w ∧ ∀ o ∈ left.toOption, o.2 = x ∧ o.1.head? = some 12
structure Facts : Prop where (tags : TagsEq) (parts : PartsEq) (answer : AnswerEq) (neat : ∀ p, Neat p)
end Gyre.Party.Many
