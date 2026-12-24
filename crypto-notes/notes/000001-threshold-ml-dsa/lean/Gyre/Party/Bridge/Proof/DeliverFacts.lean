import Gyre.Party.Bridge.Proof.DeliverSteps
/-! # What the proof of a running member takes from the equalities between bytes and typed values -/
noncomputable section
namespace Gyre.Party.Bridge
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest Primitives Seeds Service Book Proofs)
open Gyre.Keyed.Typed (In Node Code Record Sent drive Calm place opens tagsOn valid)
set_option linter.unusedSectionVars false
variable {p : Setup} {κ : Fixed} {α β : Type} {gt : (x : In p (prims κ)) → x.Out} {gp : Table} {z : Seeds p.N (prims κ)}
  {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {sign : Seed → Seed32} {w : World p κ} {n : ℕ} {t : TProc p κ} {B : TBatch p κ}
variable (gt gp z H E sign w t B) in
/-- A member with its dealers and keys, in a valid record. -/
structure Setting (v : Drawn.Vault p) (c : Committee) (c₀ : Record p (prims κ)) (x : Member) (wl : Drawn.Wallet p) (r : Run)
    (D : Finset (Party p)) : Prop where
  ok : p.Ok
  sizes : Sizes κ
  ground : Ground gt gp z v c c₀ w.b
  record : w.d.record = some c ∧ w.s.record = some c₀
  base : Base gt gp c x t
  dealt : Dealt gt x wl t B
  holds : Holds r t B D
/-- The tags on a statement. -/
def TagsEq : Prop := ∀ (p : Setup) κ (gt : (x : In p (prims κ)) → x.Out) gp z H E sign w t B v c c₀ x wl r D (y : Shade p) (u : Pub p) (e : Digest),
  Setting gt gp z w t B v c c₀ x wl r D → y.batch = x.batch → y.me = x.me → u.D = r.members →
  let O := Drawn.oracles κ (glued κ wd gt gp) c v x.me wl sign
  Gives gt gp z H E sign (tagsT κ wd y u (digestBytes e) (evC gt z w.b (tagsOn t B.sid e))) w
    (((r.members.zip r.got).filter (·.1 ≠ x.me)).flatMap fun (l, k) => O.tag (O.tagKey k x.batch.sid l x.me) x.batch.sid x.me l (digestBytes e)) w
/-- The count of members that vouch. -/
def ProofsEq : Prop := ∀ (p : Setup) κ (gt : (x : In p (prims κ)) → x.Out) gp z sign w t B v c c₀ x wl r D b i l (e : Party p → Digest) (Y : ℕ → Bytes),
  Setting gt gp z w t B v c c₀ x wl r D → proofsOf r.members b i = some l → (∀ j ∈ D, Y (num j) = digestBytes (e j)) →
  1 + l.countP (fun a => decide (x.Vouched (Drawn.oracles κ (glued κ wd gt gp) c v x.me wl sign) a.1 a.2 (Y a.1))) =
    #(insert t.party (evC gt z w.b (valid enc t B e (proofsIn κ l))))
/-- The parts of the wanted blocks. -/
def PartsEq : Prop := ∀ (p : Setup) κ (gt : (x : In p (prims κ)) → x.Out) gp z H E sign w n t B v c c₀ x wl r D rest V a k l req b i,
  Setting gt gp z w t B v c c₀ x wl r D → Going w n t B ⟨D, rest, V⟩ → r.view = digestBytes V → (∀ l ∈ D, l ≠ t.party → (t.keys l).isSome) →
  place su H E t = (.sum a k, l) → a.length ≤ 2 ^ 24 → (req = ⟨[], []⟩ ∨ request b i r.members p.f = some req) →
  ∃ o, Gives gt gp z H E sign (moveT κ (.parts n (groupsOf req))) w o w ∧
    2 :: pack (req.blocks.flatMap fun b => if x.me ∈ req.group p.f b then
      (o.values.take (b * a.length / r.members.length)).drop ((b - 1) * a.length / r.members.length) else []) =
    x.parts (Drawn.oracles κ (glued κ wd gt gp) c v x.me wl sign) r a req
/-- The polynomials of an opening. -/
def PolysEq : Prop := ∀ (p : Setup) (D : Finset (Party p)) (j : Party p) b base (u : List (List Fq)) (own : List Fq), p.Ok → j ∈ D →
  parties b 0 (Party.rising D) = some base → base.length = p.f → num j ∉ base → u.length = p.f →
  let P := (List.range own.length).map fun c => interp (p := p) (base ++ [num j]) (u ++ [own]) c
  (∀ i : Party p, P.map (·.at i) = Party.through (base ++ [num j]) (u ++ [own]) (num i) own.length) ∧
    P.map (· 0) = Party.through (base ++ [num j]) (u ++ [own]) 0 own.length ∧ P.map (·.at j) = own
/-- Signed approvals. -/
def ApprovalsEq : Prop := ∀ (p : Setup) κ (gt : (x : In p (prims κ)) → x.Out) gp z sign w t B v c c₀ x wl r D b l s,
  Setting gt gp z w t B v c c₀ x wl r D → x.task.sharing = some s → parties b 0 x.task.who.all = some l → l.length = x.task.who.T →
  1 + l.length * (1 + sigBytes) < b.length → b.length < 2 ^ 62 →
  let O := Drawn.oracles κ (glued κ wd gt gp) c v x.me wl sign; let m := b.drop (1 + l.length * (1 + sigBytes))
  (x.task.who.allSigned O l "gyre/approval" (O.digest 21 (x.task.who.name O ++ keyName O s.rho s.t ++ m)) b (1 + l.length) ↔
    evC gt z w.b (Gyre.Keyed.Typed.allowed enc t.approved (c₀.name, t.key.2.2) m (some fun i => if num i ∈ l then
      some (show (prims κ).sig.Sig from cut b (1 + l.length + l.idxOf (num i) * sigBytes) sigBytes) else none)))
/-- Answers to objections, in each phase after the deal. -/
def AnswerEq : Prop := ∀ (p : Setup) κ (gt : (x : In p (prims κ)) → x.Out) gp z H E sign (w : World p κ) t B v c c₀ x wl (y : Shade p) b,
  p.Ok → Sizes κ → Ground gt gp z v c c₀ w.b → w.d.record = some c → w.s.record = some c₀ → Base gt gp c x t → Dealt gt x wl t B →
  w.s.procs[y.n]? = some t → y.batch = x.batch → y.me = x.me → b.length < 2 ^ 62 →
  let left := x.answer (Drawn.oracles κ (glued κ wd gt gp) c v x.me wl sign) b
  Gives gt gp z H E sign (answerT κ wd y b) w (left.map (·.1)) w ∧ ∀ a ∈ left.toOption, a.2 = x ∧ a.1.head? = some 12
structure Facts : Prop where
  (tags : TagsEq) (proofs : ProofsEq) (parts : PartsEq) (polys : PolysEq) (approvals : ApprovalsEq) (answer : AnswerEq) (neat : ∀ p, Neat p)
end Gyre.Party.Bridge
