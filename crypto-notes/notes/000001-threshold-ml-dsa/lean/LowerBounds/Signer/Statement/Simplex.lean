import Mathlib
/-! # Simplex in ticks

The consensus beside which a signer runs. Time goes in ticks. All parties start in view 1 at tick 0, on the genesis
block. A vote is its voter and its subject, and nothing else. A block is *notarized*, or a view *nullified*, for a
party that has received such votes from `2f + 1` parties. In each tick a party records what arrives and then keeps
four rules, in this order.

1. If a block of its view is notarized, it passes the votes on, votes to finalize the block unless it voted to nullify
   the view, and enters the next view. Otherwise, if its view is nullified, it passes those votes on and enters the next.
2. If it leads the view that it entered in this tick, it proposes a block on a parent of the highest view that it may
   extend.
3. It votes to notarize a proposal of its view's leader on a parent that it may extend, if it has cast no vote in the
   view.
4. Once it has been in its view for `T` ticks, it votes to nullify the view.

It also passes on the votes to finalize a block once it has them from `2f + 1` parties. Proposals and votes go to all
parties, the sender included.

The model has no test of the application on payloads: it assumes that each payload passes. -/
noncomputable section
namespace LowerBounds.Signer.Lag
open Classical Finset

/-- A block: genesis, or a view, a parent and a payload. -/
inductive Block (Pay : Type) where
  | genesis
  | mk (view : ℕ) (parent : Block Pay) (payload : Pay)

/-- The subject of a vote. -/
inductive Vote (Pay : Type) where
  | notarize (b : Block Pay)
  | finalize (b : Block Pay)
  | nullify (view : ℕ)

variable {P Pay : Type}

/-- The view of a block. -/
def Block.view : Block Pay → ℕ
  | .genesis => 0
  | .mk v _ _ => v

/-- `a` is the second block or one of its ancestors. -/
def Block.Below (a : Block Pay) : Block Pay → Prop
  | .genesis => a = .genesis
  | .mk v p x => a = .mk v p x ∨ a.Below p

/-- The view of a vote. -/
def Vote.view : Vote Pay → ℕ
  | .notarize b | .finalize b => b.view
  | .nullify v => v

/-- A party's state in Simplex: its view, the tick at which it entered the view, the proposals and votes that it has
received, each with its author, and the votes that it has cast. -/
@[ext] structure Node (P Pay : Type) where
  (view since : ℕ)
  props : Set (P × Block Pay)
  seen : Set (P × Vote Pay)
  cast : Set (Vote Pay)

/-- What a party sends in Simplex in one tick: its proposals, and votes with their voters. -/
@[ext] structure Post (P Pay : Type) where
  props : Set (Block Pay)
  votes : Set (P × Vote Pay)

/-- The bound `f` on corrupt parties, the timeout `T` in ticks (not a threshold), and the leader of each view. -/
structure Simplex (P : Type) where
  (f T : ℕ)
  lead : ℕ → P

namespace Simplex
variable (R : Simplex P)

/-- The votes `seen` hold `s` from `2f + 1` parties. -/
def Quorum (seen : Set (P × Vote Pay)) (s : Vote Pay) : Prop :=
  ∃ Q : Finset P, 2 * R.f + 1 ≤ #Q ∧ ∀ q ∈ Q, (q, s) ∈ seen

/-- A block of view `v` may extend `b`: it is genesis or notarized, and each view between is nullified. -/
def Extends (seen : Set (P × Vote Pay)) (v : ℕ) (b : Block Pay) : Prop :=
  b.view < v ∧ (b = .genesis ∨ R.Quorum seen (.notarize b)) ∧ ∀ w, b.view < w → w < v → R.Quorum seen (.nullify w)

/-- Rule 1. It returns the new state and the votes that are passed on. -/
def enter (t : ℕ) (n : Node P Pay) : Node P Pay × Set (P × Vote Pay) :=
  if h : ∃ b : Block Pay, b.view = n.view ∧ R.Quorum n.seen (.notarize b) then
    ({ n with view := n.view + 1, since := t,
              cast := n.cast ∪ {s | s = .finalize h.choose ∧ .nullify n.view ∉ n.cast} },
      {e ∈ n.seen | e.2 = .notarize h.choose})
  else if R.Quorum n.seen (.nullify n.view) then
    ({ n with view := n.view + 1, since := t }, {e ∈ n.seen | e.2 = .nullify n.view})
  else (n, ∅)

/-- The parent that a leader takes. -/
def parent (n : Node P Pay) : Block Pay :=
  if h : ∃ b, R.Extends n.seen n.view b ∧ ∀ b', R.Extends n.seen n.view b' → b'.view ≤ b.view then h.choose
  else .genesis

/-- Rule 2, with the payload `pay` for a view and a parent. -/
def propose (p : P) (t : ℕ) (pay : ℕ → Block Pay → Pay) (n : Node P Pay) : Set (Block Pay) :=
  {b | R.lead n.view = p ∧ n.since = t ∧ b = .mk n.view (R.parent n) (pay n.view (R.parent n))}

/-- Rule 3. -/
def notarize (n : Node P Pay) : Node P Pay :=
  if h : (∀ s ∈ n.cast, s.view ≠ n.view) ∧
      ∃ b, (R.lead n.view, b) ∈ n.props ∧ ∃ a x, b = .mk n.view a x ∧ R.Extends n.seen n.view a then
    { n with cast := insert (.notarize h.2.choose) n.cast }
  else n

/-- Rule 4. -/
def timeout (t : ℕ) (n : Node P Pay) : Node P Pay :=
  if n.since + R.T ≤ t then { n with cast := insert (.nullify n.view) n.cast } else n

/-- One tick of party `p`, to which the proposals `props` and the votes `votes` arrive. It sends its proposal, the votes
that it passes on, and the votes that it casts in this tick. -/
def step (p : P) (t : ℕ) (pay : ℕ → Block Pay → Pay) (props : Set (P × Block Pay)) (votes : Set (P × Vote Pay))
    (n : Node P Pay) : Node P Pay × Post P Pay :=
  let r := R.enter t { n with props := n.props ∪ props, seen := n.seen ∪ votes }
  let n' := R.timeout t (R.notarize r.1)
  (n', ⟨R.propose p t pay r.1, r.2 ∪ {e ∈ n'.seen | ∃ b, e.2 = .finalize b ∧ R.Quorum n'.seen e.2} ∪
    {e | e.1 = p ∧ e.2 ∈ n'.cast \ n.cast}⟩)

end Simplex

/-- The state in which each party starts. -/
def Node.start : Node P Pay := ⟨1, 0, ∅, ∅, ∅⟩

end LowerBounds.Signer.Lag
