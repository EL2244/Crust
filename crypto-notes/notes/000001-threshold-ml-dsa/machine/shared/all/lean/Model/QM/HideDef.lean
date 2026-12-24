import Model.QM.Bridge
/-! Hidden entries of an oracle, in the abstract. -/
namespace Skel.Q
open Skel Skel.Prog

/-- D s is the law of the hidden part u in the state s; W s u are the hidden entries and ov s the open ones. -/
structure Hider (X Y Q A σ U : Type) where
  I : σ → Prop
  D : σ → Dist U
  W : σ → U → Table X Y
  ov : σ → Table X Y
  sI : σ → Q → Dist (A × σ)
  sR : σ → U → Q → Dist (A × σ)
  cost : Q → Nat
namespace Hider
variable {X Y Q A σ U : Type} [DecidableEq X] (S : Hider X Y Q A σ U)
def implI (s : σ) : X ⊕ Q → Prog X Y ((Y ⊕ A) × σ)
  | .inl x => Pubs.askH (S.ov s) x fun y => .ret (.inl y, s)
  | .inr q => .coin (S.sI s q) fun r => .ret (.inr r.1, r.2)
def implR (u : U) (s : σ) : X ⊕ Q → Prog X Y ((Y ⊕ A) × σ)
  | .inl x => Pubs.askH (S.W s u ++ S.ov s) x fun y => .ret (.inl y, s)
  | .inr q => .coin (S.sR s u q) fun r => .ret (.inr r.1, r.2)
def isH : X ⊕ Q → Nat | .inl _ => 1 | _ => 0
def isC : X ⊕ Q → Nat | .inl _ => 0 | .inr q => S.cost q
structure Ok (ε ε' : Rat) : Prop where
  e0 : 0 ≤ ε
  e1 : 0 ≤ ε'
  keep : ∀ s q r, S.I s → (S.sI s q).Supp r → S.I r.2
  hit : ∀ s x, S.I s → (S.D s).Pr (fun u => (look (S.W s u) x).isSome) ≤ ε
  step : ∀ s q (F : A → σ → U → Rat) (c : Rat), S.I s → (∀ a s' u, 0 ≤ F a s' u ∧ F a s' u ≤ c) →
    (S.D s).E (fun u => (S.sR s u q).E fun r => F r.1 r.2 u) ≤ (S.sI s q).E (fun r => (S.D r.2).E (F r.1 r.2)) + S.cost q * ε' * c
end Hider

def StmtHide : Prop := ∀ (X Y Q A σ U α : Type) [DecidableEq X] (R : Reg X Y) (S : Hider X Y Q A σ U) (ε ε' e : Rat), S.Ok ε ε' → 0 < e →
  ∀ (h : X → Y) (g : α → Rat), Test g → ∀ (T : QP R (X ⊕ Q) (Y ⊕ A) α) (q a t : Nat) (s : σ) (v : R.V), S.I s →
  T.Budget (fun _ => 0) 1 q → T.Budget Hider.isH 0 a → T.Budget S.isC 0 t →
    (S.D s).E (fun u => ev h (fun r => g r.1) (T.via (S.implR u) (fun s => S.W s u ++ S.ov s) s) v) ≤
      (1 + e) ^ q * (ev h (fun r => g r.1) (T.via S.implI S.ov s) v + (((1 + e⁻¹) * (4 * q) + a) * ε + t * ε') * R.nrm v)

end Skel.Q
