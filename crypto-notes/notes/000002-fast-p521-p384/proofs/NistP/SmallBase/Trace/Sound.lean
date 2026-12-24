import NistP.SmallBase.Trace.Poly
/-! # Trees of conditions and results -/
namespace NistP.SmallBase.Trace
variable {p : ℕ} {D : Ideal} {ι : ℕ → List ℕ} {ρ : ℕ → ZMod p}

/-- The conditions along the path hold, and it returns `r`. -/
def RTree.Holds (D : Ideal) : RTree (List ℕ) → List (List ℕ) → Prop
  | .ret n v, r => (∀ x ∈ n, D.pre x.1 x.2) ∧ v = r
  | .fork n c a b, r => (∀ x ∈ n, D.pre x.1 x.2) ∧ ∃ k, c = [k] ∧ if k ≠ 0 then a.Holds D r else b.Holds D r
  | .more, _ => False

def RTree.map {α β : Type} (f : α → β) : RTree α → RTree β
  | .ret n v => .ret (n.map fun x => (x.1, x.2.map f)) (v.map f)
  | .fork n c a b => .fork (n.map fun x => (x.1, x.2.map f)) (f c) (a.map f) (b.map f)
  | .more => .more

theorem each_some {α β : Type} {f : α → Option β} : ∀ {l r}, each f l = some r → List.Forall₂ (fun a b => f a = some b) l r
  | [], _, e => by cases e; exact .nil
  | a :: l, _, e => by
    simp only [each, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨b, h, r, h', rfl⟩ := e
    exact .cons h (each_some h')

end NistP.SmallBase.Trace
