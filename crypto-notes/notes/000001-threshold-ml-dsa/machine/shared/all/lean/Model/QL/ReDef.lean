import Model.QM.FS
/-! Fresh values at points that are drawn at random, in the abstract. -/
namespace Skel.Q
open Skel Skel.Prog

/-- A call q draws a from D q, which names the points pts q a. -/
structure Re (X Q A : Type) where
  D : Q → Dist A
  pts : Q → A → List X
namespace Re
variable {X Y Q A : Type} [DecidableEq X] (S : Re X Q A) (uY : List Y)
def real (_ : Unit) : X ⊕ Q → Prog X Y ((Y ⊕ A) × Unit)
  | .inl x => .ask x fun y => .ret (.inl y, ())
  | .inr q => .coin (S.D q) fun a => .ret (.inr a, ())
/-- The points get fresh values. The run stops if one of them was written before. -/
noncomputable def stop (ov : Table X Y) : X ⊕ Q → Prog X Y ((Y ⊕ A) × Table X Y)
  | .inl x => Pubs.askH ov x fun y => .ret (.inl y, ov)
  | .inr q => .coin (S.D q) fun a => if (S.pts q a).any fun x => (look ov x).isSome then Prog.fail else
      .coin ((pickProg (fun _ => false) (S.pts q a)).run (lazy uY) []) fun r => .ret (.inr a, r.2 ++ ov)
def isH : X ⊕ Q → Nat | .inl _ => 1 | _ => 0
def isD : X ⊕ Q → Nat | .inl _ => 0 | _ => 1
variable {R : Reg X Y}
def realG (T : QP R (X ⊕ Q) (Y ⊕ A) Bool) : QP R X Y Bool := (T.via S.real (fun _ => []) ()).map Prod.fst
noncomputable def stopG (T : QP R (X ⊕ Q) (Y ⊕ A) Bool) : QP R X Y Bool := (T.via (S.stop uY) id []).map Prod.fst
end Re
def reL (η p : Rat) (L n m : Nat) : Rat := m * (L * η + (1 + η⁻¹) * p * (4 * n) + (L * m : Nat) * p)
/-- n calls of the oracle, classical or in superposition, and m draws. -/
def StmtRe : Prop := ∀ (X Y Q A : Type) [DecidableEq X] [DecidableEq Y] (R : Reg X Y) (S : Re X Q A) (uY : List Y) (η p : Rat) (L : Nat),
  0 < η → 0 ≤ p → Full uY → (∀ q a, (S.pts q a).length ≤ L) → (∀ q x, (S.D q).Pr (fun a => decide (x ∈ S.pts q a)) ≤ p) →
  ∀ (T : QP R (X ⊕ Q) (Y ⊕ A) Bool) (n m : Nat), T.Budget Re.isH 1 n → T.Budget Re.isD 0 m →
    val uY [] (S.realG T) ≤ val uY [] (S.stopG uY T) + reL η p L n m

end Skel.Q
