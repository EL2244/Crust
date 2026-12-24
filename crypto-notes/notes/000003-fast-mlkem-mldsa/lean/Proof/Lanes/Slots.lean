import Proof.Lanes.Entry
/-! # The entries of the live nodes, stored at places that the certificate names -/
namespace PQ.Lanes
open Isa

inductive Path where
  | here
  | left (p : Path)
  | right (p : Path)
  deriving DecidableEq, Repr, Inhabited, Hashable

inductive Slots where
  | nil
  | node (id : Nat) (e : Ent) (l r : Slots)
  deriving Repr, Inhabited

def Slots.Is (σ : Nat → W) : Slots → Prop
  | .nil => True
  | .node id e l r => e.Is σ (σ id).toNat ∧ l.Is σ ∧ r.Is σ

/-- What holds of any node. -/
def Ent.any (id : Nat) : Ent := .inp id 64 false 0 18446744073709551615

/-- The entry of node `i`, if it lies at the place; else what holds of any node. -/
def Path.get (i : Nat) : Path → Slots → Ent
  | .here, .node id e _ _ => bif Nat.beq id i then e else .any i
  | .left p, .node _ _ l _ => p.get i l
  | .right p, .node _ _ _ r => p.get i r
  | _, .nil => .any i

def Path.set (i : Nat) (e : Ent) : Path → Slots → Slots
  | .here, .node _ _ l r => .node i e l r
  | .here, .nil => .node i e .nil .nil
  | .left p, .node j f l r => .node j f (p.set i e l) r
  | .left p, .nil => .node 0 (.any 0) (p.set i e .nil) .nil
  | .right p, .node j f l r => .node j f l (p.set i e r)
  | .right p, .nil => .node 0 (.any 0) .nil (p.set i e .nil)

inductive Keep where
  | nil
  | node (k : Bool) (l r : Keep)
  deriving Repr, Inhabited

def Keep.prune : Keep → Slots → Slots
  | .node k a b, .node id e l r => bif k then .node id e (a.prune l) (b.prune r) else .node 0 (.any 0) (a.prune l) (b.prune r)
  | _, _ => .nil

theorem Ent.any_is (σ : Nat → W) (i : Nat) : (Ent.any i).Is σ (σ i).toNat := by
  refine ⟨rfl, by decide, fun t ht => ?_⟩
  have : t = 0 := by omega
  subst this
  have := (σ i).isLt
  simp only [bits, Bool.false_and, Bool.false_eq_true, ite_false, Nat.zero_mul, Nat.shiftRight_zero]
  omega

theorem Path.get_is {σ i} : ∀ {p : Path} {t : Slots}, t.Is σ → (p.get i t).Is σ (σ i).toNat
  | .here, .node id e _ _, h => by
    unfold Path.get
    cases c : Nat.beq id i
    · exact Ent.any_is σ i
    · exact Nat.eq_of_beq_eq_true c ▸ h.1
  | .left p, .node .., h => Path.get_is (p := p) h.2.1
  | .right p, .node .., h => Path.get_is (p := p) h.2.2
  | .here, .nil, _ | .left _, .nil, _ | .right _, .nil, _ => Ent.any_is σ i

theorem Path.set_is {σ i e} (he : Ent.Is σ e (σ i).toNat) : ∀ {p : Path} {t : Slots}, t.Is σ → (p.set i e t).Is σ
  | .here, .node .., h => ⟨he, h.2⟩
  | .here, .nil, _ => ⟨he, trivial, trivial⟩
  | .left p, .node .., h => ⟨h.1, Path.set_is he (p := p) h.2.1, h.2.2⟩
  | .left p, .nil, _ => ⟨Ent.any_is σ 0, Path.set_is he (p := p) (t := .nil) trivial, trivial⟩
  | .right p, .node .., h => ⟨h.1, h.2.1, Path.set_is he (p := p) h.2.2⟩
  | .right p, .nil, _ => ⟨Ent.any_is σ 0, trivial, Path.set_is he (p := p) (t := .nil) trivial⟩

theorem Keep.prune_is {σ} : ∀ {k : Keep} {t : Slots}, t.Is σ → (k.prune t).Is σ
  | .node k a b, .node .., h => by
    unfold Keep.prune
    cases k
    · exact ⟨Ent.any_is σ 0, prune_is h.2.1, prune_is h.2.2⟩
    · exact ⟨h.1, prune_is h.2.1, prune_is h.2.2⟩
  | .nil, _, _ => by unfold Keep.prune; trivial
  | .node .., .nil, _ => trivial

end PQ.Lanes
