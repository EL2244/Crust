import Sylvanite.Spec.Uc.QMixOpen
import Sylvanite.Proof.Math.Uc.QFWhole
import Sylvanite.Proof.Math.Uc.QMixPassCopy
import Sylvanite.Proof.Math.Uc.QMixWorld
import Sylvanite.Proof.Math.Final.Basic
import Sylvanite.Proof.Math.Quantum.ZkDefs
import Sylvanite.Proof.Math.Quantum.ClaimTools
/-! The engine with its side table fixed, and world 1 on the two oracles of the inner engine. -/
namespace Sylvanite.Quantum
open Sylvanite.Comp
variable {Q Q₁ Q₂ G : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {RG : G → Type} [DecidableEq Q₁]
  [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)]

/-- `Local.phys` with the function `T` in place of the table. -/
noncomputable def Local.physAt (S : Local R R₁ R₂) (T : ∀ q, R₂ q) (M : Reg Q) (hash : ∀ q, Comp G RG (R₁ q)) :
    Phys R R₁ M (Q ⊕ G) (SumR R RG) G RG where
  Z := Unit
  reg := S.reg M
  e := (Equiv.prodUnique _ _).symm
  z₀ := ()
  init_eq _ := rfl
  σ := Unit
  init := ()
  query q _ := ask (Q := Op R₁ (S.reg M) ⊕ G) (R := SumR OpR RG) (.inl (.query (S.query q T)))
  call
    | .inl x, u => (·, u) <$> liftR (((S.link x).subst (Local.fixR' T)).subst hash)
    | .inr g, u => (·, u) <$> ask (Q := Op R₁ (S.reg M) ⊕ G) (R := SumR OpR RG) (.inr g)
  query_local q _ K h := by
    rw [onLeft_unit]
    exact Prog.Commutes.askOp (M := S.reg M) (o := .query (S.query q T))
      ⟨fun _ => h.1 _, fun v w e => congrArg (Option.bind · _) (h.2 v w e)⟩
  call_local
    | .inl _, _, _ => (Prog.Commutes.liftR _).map _
    | .inr _, _, _ => (Prog.Commutes.askCall _).map _

end Sylvanite.Quantum

namespace Sylvanite.Final.Uc.QF
open Quantum Bridge Foreign Wrap Nizk
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {E : Type} [Field E] [Fintype E] [Algebra (ZMod P.q) E]
  {c : ClientCfg P E} {k : KeyCfg P} (W : (C.suite (Nz C c k)).Codec) (Good : P.PkWit → Prop)
  (β : Bridge Bytes Block (C.seeding (Nz C c k)).Q (C.seeding (Nz C c k)).R) {M : Reg Bytes}

variable (C c k) in
abbrev RL : Bytes ⊕ Q₂' C c k → Type := RT (RB Bytes Block) (R₂' C c k)
variable (C c k) in
abbrev RLC : (Bytes ⊕ Q₂' C c k) ⊕ CC C c k → Type := RE (RB Bytes Block) (R₂' C c k) (RCC C c k)
variable (C c k) in
/-- Engines on the two oracles. -/
abbrev Inner (M : Reg Bytes) := Open (RB Bytes Block) Digest (RL C c k) (RLC C c k) M ℕ

def askZ (q : ZZ C c k) : Comp (CC C c k) (RCC C c k) (RZZ C c k q) := ask (R := RCC C c k) (.inl q)

open Classical in
noncomputable def raised (V : Inner C c k M) : Open (RB Bytes Block) Digest (RZZ C c k) (RCC C c k) M ℕ :=
  V.comp (((joint β).phys V.reg.left id askZ).beside (YQ Bytes) (YR (RB Bytes Block) Digest))

open Classical in
noncomputable def raisedAt (T : ∀ q, β.SideR q) (V : Inner C c k M) :
    Open (RB Bytes Block) Digest (RZZ C c k) (RCC C c k) M ℕ :=
  V.comp (((joint β).physAt T V.reg.left askZ).beside (YQ Bytes) (YR (RB Bytes Block) Digest))

section
variable {S : Scheme Bytes (RB Bytes Block) ℕ} (K : Kit S Digest)
  (X : Final.QSim (RB Bytes Block) (R₂' C c k) M ℕ) (blank : Digest)

/-- The engine with the side function `T`. -/
noncomputable def engineAt (T : ∀ q, β.SideR q) := raisedAt β T (engine₀ β K X blank)
end

/-- A typed query, read from the two oracles. The copy is not read. -/
noncomputable def lowZ : ∀ z : ZZ C c k, Comp (Bytes ⊕ Q₂' C c k) (RL C c k) (RZZ C c k z)
  | .inl (.inl q) => if QPrf.keyed q then liftL (β.read (.inl (.inl q))) else ask (R := RL C c k) (.inr (.inl q))
  | .inl (.inr q) => ask (R := RL C c k) (.inr (.inr q))
  | .inr q => pure (Classical.arbitrary (KR C c k q))

/-- World 1 on the two oracles. -/
noncomputable def oneLow : ∀ x : ((Bytes ⊕ Q₂' C c k) ⊕ CC C c k) ⊕ Name C, Ren.Fixed Digest (Key P) →
    Comp (Bytes ⊕ Q₂' C c k) (RL C c k) (ROut (RLC C c k) (Name C) Digest x × Ren.Fixed Digest (Key P))
  | .inl (.inl q), s => (·, s) <$> ask q
  | .inl (.inr (.inl z)), s => pure (Classical.arbitrary (RLC C c k (.inr (.inl z))), s)
  | .inl (.inr (.inr x)), s => (one₀ (RR := KR C c k) W Good (.inl (.inr x)) s).subst (lowZ β)
  | .inr n, s => (one₀ (RR := KR C c k) W Good (.inr n) s).subst (lowZ β)

/-- The calls that an inner engine may make. -/
def used : (Bytes ⊕ Q₂' C c k) ⊕ CC C c k → Bool
  | .inr (.inl _) => false
  | _ => true

end Sylvanite.Final.Uc.QF
