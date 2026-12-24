import MoulinMajority.Sealed.Identify.Statement
import MoulinMajority.Proof.Blame.Life
/-! # The steps of the proof -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Sessions (types Room Phase)
open Shared.Games Moulin.Proof
variable {G : Setup} {V : Type} {D : Form G V}

abbrev Table (G : Setup) := (z : Oracle G) → Oracle.Ans G z
/-- A false sum opens 48 bytes as the true one does, or a false tag has the hash of the true one. -/
def Read.Clash (o : Table G) (keys : Party G → Party G → Dig) : Read G → Prop
  | .sum l v s i y => let u := total ((others s i).map fun j => o (.inr (.keyed (keys i j) (.mark l j i v))))
    y ≠ u ∧ ∀ k : Fin (2 ^ 25), k.1 < 48 → o (.inr (.cover l y v i)) k = o (.inr (.cover l u v i)) k
  | .tag l v j i y => let u := o (.inr (.keyed (keys i j) (.mark l j i v)))
    y ≠ u ∧ o (.inr (.markHash v j i y)) = o (.inr (.markHash v j i u))
/-- Live processes of all honest signers of a batch under a kept key stand on one hash after the commit point, and their points do not lie on
polynomials of degree f. -/
def Unlined (pub : List KeyInfo) (desk : Party G → Desk G V) : Prop := ∃ (S : _) (key : _) (K : _) (rid th : Dig) (b : Party G → Phase G),
  let t : Task G := .batch S key K; key ∈ pub ∧ t.Ok ∧ (∀ j ∈ t.signers \ G.corrupt, ∃ p a, (desk j).procs p = some a ∧ a.live ∧ a.t = t ∧ a.rid = rid ∧
    a.th = th ∧ a.memory.phases 0 = some (b j)) ∧ ¬ Lined t.afterCommit fun j => (b j).own
/-- The same in the game over ideal channels: runs of all honest parties of a batch on one transcript. -/
def UnlinedAt (key : KeyInfo) (s : State G) : Prop := ∃ (S : _) (K : _) (d : Transcript G) (b : Party G → OnlineRun G), d.task = .batch S key K ∧ d.task.Ok ∧
  (∀ j ∈ S \ G.corrupt, b j ∈ s.runs ∧ (b j).party = j ∧ (b j).transcript = d) ∧ ¬ Lined d.task fun j => (b j).own.2
/-- The findings are sound, and the selector has lived through them. -/
def Fine (y : RunSummary G) : Prop := (G.members y.1.committee).Nonempty ∧ Lived y.1.committee {} y.2.2.1 y.2.1 ∧
  ∀ x ∈ y.2.2.1, (∀ i ∈ x.1, i ∈ G.members y.1.committee) ∧ x.2.Sound y.1.committee G.corrupt (G.corrupt ∪ y.2.2.2) x.1

/-- At each table the findings are sound, unless sums or tags clash or honest points lie off their polynomials. -/
def Sure : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec (B : Cheaters D) n (o : Table G), G.Ok → Reads D dec → Reported D →
  ∀ y ∈ (fixed o ((model D).play G.corrupt (B.joined dec n))).support, y.1.1.1 ∈ y.2.log.pub.1 →
    Fine y.1.1 ∨ (∃ x ∈ y.1.2, x.Clash o fun i => (y.2.state i).1.2.1) ∨ Unlined y.2.log.pub.1 fun i => (y.2.state i).2
/-- The same for all findings but lists that do not fit, for any key. -/
def SureApart : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec (B : Cheaters D) n (o : Table G), G.Ok → Reads D dec →
  ∀ y ∈ (fixed o ((model D).play G.corrupt (B.joined dec n))).support, (∃ x ∈ y.1.2, x.Clash o fun i => (y.2.state i).1.2.1) ∨
    ∀ x ∈ y.1.1.2.2.1, ({ x.2 with misfit := none } : Finding G).Sound y.1.1.1.committee G.corrupt (G.corrupt ∪ y.1.1.2.2.2) x.1
/-- Clashes cost two terms for collisions. -/
def Clashes : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec (B : Cheaters D) n M c (v : Gains) (bad : RunSummary G → Prop), G.Ok → Reads D dec →
  Reported D → Grows v → v.Bounds Threshold.Move.isOracle (B.joined dec n) → Common.Sends Threshold.Move.isOracle (B.joined dec n) M → own G M ≤ c →
  (∀ y, Fine y → ¬ bad y) → odds dec B n bad ≤
    (model D).adv (.random (Oracle.law G)) G.corrupt (fun _ g => pure (Unlined g.log.pub.1 (fun i => (g.state i).2) ∧ Budget g.log)) (B.joined dec n) +
      (v.collide 1 c (1 / 2 ^ 384) + v.collide 1 c (1 / 2 ^ 512))
/-- Over ideal channels honest points lie on polynomials, but for the error of the check and of key consistency. -/
def LinedBelow : Prop := ∀ (G : Setup) (α : Type) (A : Adversary G α) (keys : α → List KeyInfo), G.Ok →
  (game fun y s => pure (decide (∃ key ∈ keys y, UnlinedAt key s ∧ ∃ j, (j, key) ∈ s.reports))).chance A ≤ blameError G
/-- The chain of Sealed/Proof carries the event to the game. -/
def Carries : Prop := LinedBelow → ∀ (G : Setup) (V α : Type) (D : Form G V) (A : Threshold.Adversary (layered D) α) n₀ M₀ S₀ M (v : Gains), G.Ok →
  Room D.driver n₀ M₀ S₀ M → Reported D → Grows v → v.Bounds Threshold.Move.isOracle A → Common.Sends Threshold.Move.isOracle A M → let c := n₀ + own G M
  Near ((model D).adv (.random (Oracle.law G)) G.corrupt (fun _ g => pure (Unlined g.log.pub.1 (fun i => (g.state i).2) ∧ Budget g.log)) A)
    (blameError G) (rootTerm v G c M) (addedTerm v G c M)
end MoulinMajority.Sealed.Identify
