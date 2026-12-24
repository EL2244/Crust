import Sylvanite.Proof.Math.Uc.QMixLeftInst
import Sylvanite.Proof.Math.Uc.QMixLayer
/-! The wrapper with dummy sessions in the ideal world for honest keys is world 1 of the foreign hop. -/
namespace Sylvanite.Final.Uc.Left
open Quantum Model Swap Mix Wrap Bridge Nizk QF
variable {P : Params} {C : Consts P} {E : Type} [Field E] [Fintype E] [Algebra (ZMod P.q) E]
  {c : ClientCfg P E} {k : KeyCfg P} (T : Final.Setting C (Nz C c k)) {α β : Type}
  {ι : ∀ q, Comp Bytes (RB Bytes Block) (TR C (Nz C c k) q)} {X₀ : (C.suite (Nz C c k)).cl.Sim} {code : X₀.Code}
  {M : Reg Bytes} (K : Kit (Sch T ι) Digest) {X : Final.QSim (RB Bytes Block) (R₂' C c k) M ℕ} {a cs}
  {I : X.σ → ℕ → List ℕ → Prop}
attribute [local instance] xrNe xrFin sumFin sumNe

/-- Up to a flag other than `early` and the verdict `B`, an event of the left game is one of world 1 with no flag. -/
theorem left (hι : Mix.Lowers T ι) (hW : T.W.Inj)
    (hX : X.Passes T.β (QPrf.passed C _) (QPrf.reading C _) a cs) (hT : Tame X I) (hw : Calm X)
    (hb : K.bytes = encD) (v u lim) (Z : Env (qrom (RB Bytes Block) M) (No Bytes) ℕ α)
    (j : List (Ask (Sch T ι)) → Comp Bytes (RB Bytes Block) β) (Ev : α → Prop) (B : β → Prop) :
    let w := wOneP (one₀ T.W T.Good) [] (toProg (midJ (Dum T ι code)
      ((engine T.β K X (Classical.arbitrary _)).engine encD (Classical.arbitrary _) (Name C)) v
      (fun _ => outWide (RCC C c k) encD (Classical.arbitrary _) (nameAt T.W)) u lim Z j))
    Pr (ideal (Sch T ι) (lifted (W := W₁ K) K X.peel.simulator) v ⊤
        (judged lim ((Dum T ι code).inside (fgn T.β)) u Z j)) (fun o => (Ev o.1.1 ∧ o.1.2 = false) ∨ B o.2) ≤
      Pr w (fun o => Ev o.1.1 ∧ ¬ o.1.2.flags.Any) + Pr w fun o => o.1.2.flags.odd ∨ o.1.2.flags.bind ∨
        o.1.2.flags.reused ∨ o.1.2.flags.dev ∨ o.1.2.flags.zero ∨ B o.2 := by
  intro w
  refine (left_low T hι hW K hX v hT hw hb u lim Z j Ev B).trans (le_trans (le_of_eq ?_)
    ((Nizk.Pr_mono' w (E := fun o => (Ev o.1.1 ∧ ¬ o.1.2.flags.early) ∨ B o.2 ∨ o.1.2.flags.bind)
      fun o h => ?_).trans (Privacy.Pr_or w _ _)))
  · obtain ⟨_, k₁, k₂, k₃, k₄⟩ := K
    cases hb
    have := fun K : Kit (Sch T ι) Digest => raised_law T.W T.Good T.β (engine₀_uses T.β K X (Classical.arbitrary _)) (Dum T ι code) encD
      (Classical.arbitrary _) (nameAt T.W) v u lim Z j
    refine congrArg (Pr · _) (Eq.trans ?_ ((this ⟨encD, k₁, k₂, k₃, k₄⟩).symm.trans ?_)) <;> congr 1
  · by_cases g : o.1.2.flags.Any
    · have : o.1.2.flags.early ∨ _ := g
      tauto
    · exact h.elim (fun e => .inl ⟨e.1, g⟩) fun e => by tauto

end Sylvanite.Final.Uc.Left
