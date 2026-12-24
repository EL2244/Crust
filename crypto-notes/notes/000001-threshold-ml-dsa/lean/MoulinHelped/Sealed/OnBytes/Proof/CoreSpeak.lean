import MoulinHelped.Sealed.OnBytes.Proof.CoreRel
import MoulinHelped.Sealed.OnBytes.Proof.CoreQuick
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
namespace Both
variable (w : Both D)
/-- Party i speaks on the context v for the first time, at the age n. -/
def spoken (i : Party G) (v : Dig) (f : Proc G × ℕ × Dig × Vals) (μ ω : Vals) (use : Finset (Party G) × (ℕ × ℕ) × Bool) (n : ℕ) : Both D := { w with
  s := { w.s with uses := (v, .inr use) :: w.s.uses, spoke := ((v, i), μ, ω) :: w.s.spoke }
  B := { w.B with spoke := ((v, i), f) :: w.B.spoke }
  opened := if (f.1.phase f.2.1).1 = v then update w.opened (v, i) n else w.opened
  told := update w.told (v, i) n }
/-- Quick, where the context v may be closed and not yet fed. -/
def Quick' (v v₀ : Dig) (j : Party G) (t : Task G) (x : Sown G) (a : Phase G) (ts : List ℕ) (m : Bytes) (root : Root G) (n : ℕ) : Prop :=
  (∃ u b, u ≠ v ∧ Summed w.s.seen v₀ u (w.fedY v₀) ∧ w.Q a ts m (w.fedY v₀) = some b ∧ w.s.Closed u t.signers ∧ w.B.passed.lookup (u, j) = none ∧
    w.B.waiting.lookup (u, j) = some n ∧ ((w.fedY v₀).length ≤ 2 → ∃ π : Party G → Vals, ∑ k ∈ t.signers \ G.corrupt, π k = 0 ∧
      Waits w.z (firstReply root x.rid) b n (owedAt w.g w.K t j x.rid a) ((w.first u j).1 + π j) ∧
      let size := sizeOf t ts (stepOf b); let own : Bool := stepOf b matches .accept _
      w.B.gap.lookup u = some (∑ k ∈ t.signers \ G.corrupt, (leaves t.signers size own k ((w.first u k).1 + π k) - leaves t.signers size own k (w.first u k).2)) ∧
      ∀ d ∈ w.B.gap.lookup u, (∀ c, (d c).1 = 0) ∧ (¬ own → d = 0))) ∧
  (∀ y Y, y :: Y <:+ w.fedY v₀ → ∃ u, u ≠ v ∧ Summed w.s.seen v₀ u Y ∧ w.s.Closed u t.signers ∧ w.B.passed.lookup (u, j) = some y) ∧
  ∀ u Y, u ≠ v → Summed w.s.seen v₀ u Y → w.s.Closed u t.signers → Y <:+ w.fedY v₀
/-- What Phases.begun says of a six-round phase. -/
def Slow (v₀ : Dig) (j : Party G) (t : Task G) (x : Sown G) (a : Phase G) (ts : List ℕ) (m : Bytes) (root : Root G) (n : ℕ) : Prop :=
  (∃ a' ∈ w.z.2.runs[n]?, Late (firstReply root x.rid) (w.P t a ts m (w.fedX (v₀, j))).2 a') ∧
    ∀ X, X <:+ w.fedX (v₀, j) → ∃ v y, Led w.s.seen v₀ v (w.C t a ts m X) ∧ w.Spoke v j y ∧ (w.P t a ts m X).1.1 = .sent y ∧
      (∀ s ∈ (w.P t a ts m X).2.log.head?, j ∈ s.1.echo → (j, rooted (firstReply root x.rid) (w.P t a ts m X).2.transcript, y.entry) ∈ w.z.2.tags) ∧
      ∀ e, e :: X <:+ w.fedX (v₀, j) → e = only t.holders e ∧ (X = [] → e = 0) ∧
        (X ≠ [] → ∀ k ∈ t.holders \ G.corrupt, ∃ y', w.Spoke v k y' ∧ e k = y'.entry j)
/-- The relation, where the game has not yet moved to the context v. -/
structure Pre (v : Dig) (m : ℕ) : Prop where
  (static : w.Static m) (seals : w.Seals) (records : w.Records) (tags : w.Tags) (runs : w.Runs)
  procs : ∀ i ∉ G.corrupt, ∀ p, (w.S.desk i).procs p = none ∧ (w.B.desk i).procs p = none ∨
    ∃ a a', (w.S.desk i).procs p = some a ∧ (w.B.desk i).procs p = some a' ∧ w.ProcOk i a a'
  opened : ∀ j f v₀ t x th H a ts m, w.Began j f v₀ t x th H a ts m → w.Opened f v₀ j →
    (j ∈ t.signers → ∀ S key k, t.afterCommit = .batch S key k → w.Did j ⟨holding G V D.level (w.B.kept.map (·.2)) key, t.signers, m, .attempts ts⟩) ∧
    ts ≠ [] ∧ ts.length ≤ 32 ∧ ts.Pairwise (· < ·) ∧ (∀ pool ∈ a.result.join, ∀ τ ∈ ts, pool.image τ ≠ none) ∧
    (¬ f → ∀ k, (j, k, v₀, D.wire.said (faceAt (w.P t a ts m []).2) j 0) ∈ w.B.made) ∧ w.Aged j x.rid (w.opened (v₀, j) + 1) ∧
    (w.Line j x.rid → (∀ p c, (w.S.desk j).procs p = some c → c.live → c.depth ≠ 0 → c.rid = x.rid → w.opened (v₀, j) < c.age →
        c.th = th ∧ ready c.memory ∧ ∀ τ ∈ ts, Spent c τ) ∧
      ∀ f' v₀' t' x' th' H' a' ts' m', w.Began j f' v₀' t' x' th' H' a' ts' m' → w.Opened f' v₀' j → x'.rid = x.rid →
        th' = th ∧ (v₀' = v₀ ∨ ts.Disjoint ts'))
  begun : ∀ v₀ j n, w.B.phases.lookup (v₀, j) = some n → n < w.z.2.runs.length ∧ ∃ f t x th H a ts m root, w.Began j f v₀ t x th H a ts m ∧
    w.B.roots.lookup x.rid = some (t, root) ∧ (∀ k ∈ (if f then t.signers else t.holders) \ G.corrupt, w.Begun v₀ k ∧ w.Opened f v₀ k) ∧
    if f then w.Quick' v v₀ j t x a ts m root n else w.Slow v₀ j t x a ts m root n
  apart : ∀ c c' n, w.B.phases.lookup c = some n → w.B.phases.lookup c' = some n → c = c'
  loads : ∀ c p n, w.B.base.lookup c = some p → p.load = some n → n < w.z.2.runs.length ∧ (∀ c', w.B.phases.lookup c' ≠ some n) ∧
    ∀ c' p', w.B.base.lookup c' = some p' → p'.load = some n → c' = c
  spoke : ∀ c, (w.s.spoke.lookup c).isSome ↔ (w.B.spoke.lookup c).isSome
  record : ∀ u j f, w.B.spoke.lookup (u, j) = some f → w.QuickRec u j f
  gap : ∀ u ≠ v, (w.B.gap.lookup u).isSome ↔ ∃ j f, w.B.spoke.lookup (u, j) = some f ∧ w.s.Closed u f.1.t.signers
  fresh : w.B.gap.lookup v = none
  closed : ∀ u ≠ v, ∀ j f, w.B.spoke.lookup (u, j) = some f → w.s.Closed u f.1.t.signers → w.Begun (f.1.phase f.2.1).1 j
  passed : ∀ u j, (w.B.passed.lookup (u, j)).isSome → (w.B.gap.lookup u).isSome
  uses : ∀ y ∈ w.s.uses, (∃ rid masked, y.2 = .inl rid ∧ (.inl (.deposit rid masked), y.1) ∈ w.s.seen) ∨
    ∃ j f S n own, y.2 = .inr (S, n, own) ∧ w.B.spoke.lookup (y.1, j) = some f ∧ S = f.1.t.signers ∧ ∃ b ∈ f.1.memory.phases (f.2.1 + 1),
      n = sizeOf f.1.t (attemptsOf b) (stepOf b) ∧ own = (stepOf b matches .accept _)
  named : ∀ rid v, w.s.named.lookup rid = some v → ∃ j t x th H a, w.At j t x th H ∧ w.Passed j t x th H ∧ x.rid = rid ∧
    (w.A t x H).2.phases 0 = some a ∧ ready (w.A t x H).2 ∧ v = base w.g (.hash (.deposit rid (slotted (maskedOf a))))
/-- The state after the game has moved to the context v. -/
def moved (v : Dig) (d : Vals) (bs : List ((Dig × Party G) × Base G)) (ps wt : List ((Dig × Party G) × ℕ)) (pd : List ((Dig × Party G) × Vals))
    (z : GameState G) (fedY : Dig → List Vals) : Both D :=
  { w with B := { w.B with base := bs, phases := ps, waiting := wt, passed := pd, gap := (v, d) :: w.B.gap }, z := z, fedY := fedY }
/-- The last honest signer of t has spoken on v, after the sums Y. The loop feeds the game. -/
def Feeds (v : Dig) (t : Task G) (size : ℕ × ℕ) (own : Bool) (m : ℕ) : Prop := let S := t.signers; let H := S \ G.corrupt
  ∀ (B : Books D) (look : Party G → Proc G × ℕ × Dig × Vals), B.base = w.B.base → B.phases = w.B.phases → B.waiting = w.B.waiting → B.passed = w.B.passed →
    B.gap = w.B.gap → B.shown = w.B.shown → (∀ j ∈ H, ∃ f ∈ w.B.spoke.lookup (v, j), (look j).1 = f.1 ∧ (look j).2.1 = f.2.1 ∧ (look j).2.2.1 = f.2.2.1) →
    ∀ r ∈ (acts w.g ((honest S).mapM fun j => feeding j (look j).1 (look j).2.1 (look j).2.2.1) B (w.z, w.u)).support,
      ∃ (π : Party G → Vals) (bs : _) (ps : _) (wt : _) (pd : _) (fedY : _), ∑ k ∈ H, π k = 0 ∧
        r.1.1.sum = ∑ k ∈ H, leaves S size own k ((w.first v k).1 + π k) ∧
        r.1.2 = { B with base := bs, phases := ps, waiting := wt, passed := pd } ∧ r.2.2 = w.u ∧
        let w' := w.moved v (∑ k ∈ H, (leaves S size own k ((w.first v k).1 + π k) - leaves S size own k (w.first v k).2)) bs ps wt pd r.2.1 fedY
        w'.Inv m ∧ ∀ j a a', w.ProcOk j a a' → w'.ProcOk j a a'
/-- The premises of the two loops: a record of i on v with its data, a good signer, and a gap at places of verdicts alone. -/
structure Closing (i g : Party G) (v v₀ : Dig) (t : Task G) (x : Sown G) (th : Dig) (H : Hist G) (a : Phase G) (ts : List ℕ) (msg : Bytes) (Y : List Vals)
    (b : Phase G) : Prop where
  (began : w.Began i true v₀ t x th H a ts msg) (summed : Summed w.s.seen v₀ v Y) (quick : w.Q a ts msg Y = some b) (spoke : (w.B.spoke.lookup (v, i)).isSome)
  (closed : w.s.Closed v t.signers) (good : g ∈ t.signers \ G.corrupt) (line : w.Line g x.rid)
  low : ∀ π : Party G → Vals, ∑ k ∈ t.signers \ G.corrupt, π k = 0 → let size := sizeOf t ts (stepOf b)
    let d := ∑ k ∈ t.signers \ G.corrupt, (leaves t.signers size (ownOf b) k ((w.first v k).1 + π k) - leaves t.signers size (ownOf b) k (w.first v k).2)
    (∀ c, (d c).1 = 0) ∧ (¬ ownOf b → d = 0)
end Both
end MoulinHelped.Sealed.OnBytes.Core
