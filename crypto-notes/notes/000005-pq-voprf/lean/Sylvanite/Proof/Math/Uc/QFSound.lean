import Sylvanite.Proof.Math.Uc.QForeignDefs
import Sylvanite.Proof.Math.Uc.QFLeftDefs
/-! The hypotheses of online key extraction. -/
open ENNReal
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
namespace Foreign
variable {K T Z : Type} {RK : K → Type} {RZ : Z → Type} {A N Ref Key Ld CK Lk : Type}
  (F : Foreign RK T RZ N Ref Key Ld CK) [DecidableEq Ref] [DecidableEq K] [DecidableEq T]
  [DecidableEq Z] [DecidableEq N] [∀ c, Fintype (RK c)] [∀ c, Nonempty (RK c)] [Fintype A] [Nonempty A]
  [∀ z, Fintype (RZ z)] [∀ z, Nonempty (RZ z)] [Fintype Lk] [DecidableEq Lk] [Nonempty Lk]
  {M : Reg (Q3 K T Z)} {α : Type}

abbrev RY (A : Type) (RZ : Z → Type) : T ⊕ Z → Type := SumR (fun _ => A) RZ
abbrev Found (_ : Foreign RK T RZ N Ref Key Ld CK) := CK × (Part RK → Option Key)

/-- A program over all three parts, on the linked oracle. -/
def linked (V : Links (T ⊕ Z)) (η : ∀ y : T ⊕ Z, RY A RZ y) {γ} (p : Comp (Q3 K T Z) (R3 RK A RZ) γ) :
    Comp (K ⊕ VY (T ⊕ Z) Lk) (SumR RK (VR (RY A RZ) Lk)) γ :=
  p.subst fun
    | .inl c => ask (R := SumR RK (VR (RY A RZ) Lk)) (.inl c)
    | .inr y => liftR (V.link η y)

variable (A Lk) in
/-- What makes the extractor of a load right. -/
structure Sound (V : Links (T ⊕ Z)) (cl co : ℕ) (m : ℕ → ℝ≥0∞) (e εA : ℝ≥0∞) where
  det : ∀ l, (F.load l).Det
  cost : ∀ l, (F.load l).QBound cl
  costP : ∀ k n, (F.point k n).QBound co
  rel : K → Prop
  nice : F.Found → Prop
  insens : ∀ x, nice x → Insens rel e x.2
  bad : ∀ z, RZ z → Prop
  rare : ∀ z, Pr (unif RZ z) (bad z) ≤ εA
  src : Ld → Z
  z₀ : Z
  src_bad : ∀ (H : ∀ q : Q3 K T Z, R3 RK A RZ q) l x, some x ∈ ((onKZ (F.load l)).eval H).support → ¬ nice x →
    bad (src l) (H (.inr (.inr (src l))))
  Good : (∀ y : T ⊕ Z, RY A RZ y) → Part (SumR RK (VR (RY (T := T) A RZ) Lk)) → Prop
  empty : ∀ η, Good η fun _ => none
  cap : ∀ η s c, Cap (Good η) (fun _ => True) s c (m s)
  ok : ∀ η l (L : Log _ _) x, L.evalLog (linked V η (onKZ (F.load l))) = some (some x) → nice x →
    ∀ p, (∀ q r, L.get q = some r → p q = some r) → Good η p → x.2 p.left = some (F.keyOf x.1)

end Foreign
end Sylvanite.Quantum
