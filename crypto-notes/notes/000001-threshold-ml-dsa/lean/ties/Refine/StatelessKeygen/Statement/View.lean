import Refine.StatelessKeygen.Statement.Party
/-!
# One view at a time

The claim is on the specification alone, for all outside calls, states and bytes. No state records the check or the MACs that
a step tested. So the rule is on steps: the cubes enter a view only by a reply to Cubes, whose check is in WritesOnce, the share
of t only by a reply to Key, and both are carried only with the list, the bytes and the replies on which they were given.
-/
noncomputable section
namespace Refine.StatelessKeygen
open Common Rust Classical

variable (E : Setting) (j : ℕ) (v : View)
/-- e is party j's vector of ends of the proofs, one for each prover of the windows, under ctx and the shares of the view. A
proof under its own name is its own. -/
def EndsOf (ctx : Bytes) (ws : List Window) (proofs : List Proof) (e : List Fq) : Prop :=
  proofs.length = (provers ws).length ∧
  (∀ x ∈ (provers ws).zip proofs, x.1 = j → x.2 = E.prove (E.seeds v) j (E.rounds j v) ctx ws) ∧
  ∃ l, ((provers ws).zip proofs).mapM (fun x => E.ends (E.seeds v) j (E.rounds j v) ctx ws x.1 x.2) = .ok l ∧ e = l.flatten
/-- All that the view holds rests on its list, its bytes and its present replies o₁ and o₂. -/
structure Coherent : Prop where
  proof : ∀ x ∈ v.proof, v.o₁ ≠ none ∧ Cover v.ws ∧ v.U₂ = E.nextView (E.U₁ v) v.o₂ ∧ v.ctx = E.context v.U₂ v.ws ∧
    x = E.prove (E.seeds v) j (E.rounds j v) v.ctx v.ws
  ends : v.ends ≠ [] → v.proof ≠ none ∧ EndsOf E j v v.ctx v.ws v.proofs v.ends
  cubes : v.cubes ≠ [] → v.o₁ ≠ none ∧ v.U₂ = E.nextView (E.U₁ v) v.o₂ ∧
    v.cubes = first 5635 (fun s => (E.rounds j v 1).m s + v.o₂[s]!) ++
      first 20 (E.rand (E.seeds v) j (Calls.label "rho" (E.U₀ v) 0))
  t : v.t ≠ [] → v.cubes ≠ [] ∧ v.U₃ = E.nextView v.U₂ v.o₃ ∧
    ∃ f, factors (v.o₃.take 5635) = .ok f ∧
      imageOf (rhoOf (v.o₃.drop 5635)) (keyFrom f (E.rounds j v 0).x (E.rounds j v 1).x) = .ok v.t
def OneAt (p : Party) : Prop := ∀ v ∈ p.view, Coherent E p.disk.me v
/-- The views have one list, the same bytes and the same replies o₁ and o₂. -/
def Shares (v w : View) : Prop := w.list = v.list ∧ w.bytes = v.bytes ∧ w.o₁ = v.o₁ ∧ w.o₂ = v.o₂
/-- The MACs of two other parties hold on the line through the party's own vector and the one shown. -/
def Vouched (p : Party) (s : ℕ) (U : Bytes) (own : List Fq) (other : ℕ × List Fq) (tags : List Bytes) : Prop :=
  other.1 ≠ p.disk.me ∧ 2 ≤ (others p.disk.me p.disk.me).countP fun i => ∃ key ∈ E.pair p v i,
    E.openMac key (E.kd0 (E.lambda v.list)) s U i p.disk.me (line p.disk.me own other.1 other.2 (point i)) = tags[i]!

/-- **One view.** -/
structure OneView : Prop where
  /-- A party starts with no view. -/
  starts : ∀ (C : Calls) j u sk d x p, .ok p ∈ [C.drawn j u sk d x, C.redraw j u sk d x, C.afterLoss j u sk x, C.restore j u sk x] →
    p.view = none
  /-- Each step, also inside a request Whole, and each call keep the view coherent. -/
  keeps : ∀ (E : Setting) p x, OneAt E p → (∀ s, OneAt E (E.step p s).2) ∧
    OneAt E (E.answer p x).2 ∧ OneAt E (E.finish p x).2 ∧ OneAt E (E.nameCoordinator p x).2
  /-- An answer changes a state only by first steps of the request that it reads, in their order. finish and name_coordinator
  leave the view. -/
  runs : ∀ (E : Setting) p x, (∃ l, l <+: ((Request.read x).elim [] Request.stepList) ∧
    (E.answer p x).2 = l.foldl (fun q s => (E.step q s).2) p) ∧
    (E.finish p x).2.view = p.view ∧ (E.nameCoordinator p x).2.view = p.view
  /-- Cubes in a view after a step stood in the view before it, or the step is Cubes and replied. Both views share their list,
  bytes and replies. -/
  cubes : ∀ (E : Setting) p s, ∀ w ∈ (E.step p s).2.view, w.cubes ≠ [] → ∃ v ∈ p.view, Shares v w ∧
    (w.cubes = v.cubes ∨ ∃ c e r, s = .cubes c e ∧ (E.step p s).1 = .ok r)
  /-- A share of t after a step stood before it with its opening o₃, or the step is Key and replied. -/
  t : ∀ (E : Setting) p s, ∀ w ∈ (E.step p s).2.view, w.t ≠ [] → ∃ v ∈ p.view, Shares v w ∧
    (w.t = v.t ∧ w.o₃ = v.o₃ ∨ ∃ o m r, s = .key o m ∧ (E.step p s).1 = .ok r)
  /-- The step Key replies only after the cubes and on two MACs, with the share of t on the opening that they vouch for. -/
  key : ∀ (E : Setting) p other tags r p', E.step p (.key other tags) = (.ok r, p') → ∃ v ∈ p.view, v.cubes ≠ [] ∧
    Vouched E v p 3 v.U₂ v.cubes other tags ∧
    ∃ v' ∈ p'.view, v'.o₃ = line p.disk.me v.cubes other.1 other.2 0 ∧ ∃ m, r = .vector v'.t m
  /-- The step Final replies only after the share of t and on two MACs, and ends on the replies of the view. -/
  final : ∀ (E : Setting) p other tags r p', E.step p (.final other tags) = (.ok r, p') → ∃ v ∈ p.view, v.t ≠ [] ∧
    Vouched E v p 4 v.U₃ v.t other tags ∧ ∃ f ∈ p'.final,
      E.derive v.list v.bytes [v.o₁.getD [], v.o₂, v.o₃, line p.disk.me v.t other.1 other.2 0] = .ok f

end Refine.StatelessKeygen
