import Gyre.Async.Proof.Keys.MapDef
import Gyre.Async.Proof.Signing.MapTabBase
open Common
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Whole Gyre.Async.Base Gyre.Async.Game Classical
open Gyre.Async.Fallback (dealtOf pubM dealsM)
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {Θ : One L} {E : Env L} {ω : Ω I} {σ : State ℕ (V L)}
variable {ms : List (Sd L × ℕ × ℕ)} {s : Sd L} {D : Stmts ℕ (V L)} {pub : Pub ℕ (V L)} {k j : ℕ}

def OnAttempts (E : Env L) (s : Sd L) (η : Shape) (x y : Wire → V L) : Prop :=
  (∀ u < E.p.counts.own s (E.p.counts.tau s η), x (ownWire η u) = y (ownWire η u)) ∧ ∀ k, x (.key k) = y (.key k)
structure HeldAt (E : Env L) (ω : Ω I) (σ : State ℕ (V L)) (s : Sd L) (D : Stmts ℕ (V L)) : Prop where
  held : heldOf σ s = some D
  joined : σ.Joined s
  committee : (E.c ω).committeeOk s.committee = true
  dim : (E.p.X (degree s.committee)).dim = E.p.counts.e s
  allowed : Plan.Allowed s ((E.c ω).shape .none s 1 D)
  counts : 2 * s.f + 1 ≤ (Ctx.counted .none s 1 D).length
  tau : ∀ η, E.p.counts.tau s η ≤ 64
  named : ∀ k j pf, proofOf σ s k j = some pf → ∀ d ∈ pf.dg, d.sid = s
def Keeps (E : Env L) (ω : Ω I) (Θ : One L) (s : Sd L) (pub : Pub ℕ (V L)) (k : ℕ) : Prop := s.hd.kind ≠ .sign →
  (E.c ω).preVals s ((E.c ω).shapeOn .none s pub) pub.vals k (E.sim ω Θ s pub.deal 0) = E.list ω s pub k 0
def One.Ranged (Θ : One L) : Prop := ∀ s j k, InRange (.share k) (Θ.out s j k).1 ∧ InRange (.opn k) (Θ.out s j k).2
theorem first_own {u : ℕ} (h : 0 < ((E.c ω).shape .none s 1 D).eta)
    (hu : u < E.p.counts.own s (E.p.counts.tau s ((E.c ω).shape .none s 1 D))) :
    E.first ω Θ s D (ownWire ((E.c ω).shape .none s 1 D) u) = algebraMap Fq _ (Θ.own s D u) := by
  simp only [Env.first, ownWire, Plan.wireAt, Plan.placeIn, Nat.div_add_mod', Nat.mod_lt _ h, hu, and_self, if_true]
theorem one_ranged : (E.one ω σ ms).Ranged := fun s j k => by
  have h1 (x : Fq) : InRange (.share k) (x • E.dval ω σ (origin s) k) := by
    refine InRange.smul ?_ x
    unfold Env.dval
    split_ifs
    exacts [⟨_, rfl⟩, InRange.zero _]
  show InRange _ (E.out ω σ ms s j k).1 ∧ InRange _ (E.out ω σ ms s j k).2
  unfold Env.out
  split_ifs
  · refine ⟨h1 _, ?_⟩
    split
    exacts [⟨_, rfl⟩, InRange.zero _]
  · exact ⟨InRange.zero _, InRange.zero _⟩
end Gyre.Async.Coupling
