import Sylvanite.Spec.QuantumExp
import Sylvanite.Proof.Math.Quantum.PrfPwKey
import Sylvanite.Proof.Math.Quantum.MultiLaw
import Sylvanite.Proof.Math.Quantum.KeyStepDefs
import Sylvanite.Proof.Math.Quantum.PrfKeysExp
/-! The programs of the searches as classical programs on strings. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Seeding Bridge Function Sylvanite.Cost Model
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N)
  (E : (C.suite N).cl.Thin) {u : ℕ} {M : Reg Bytes} {α : Type} (d : (C.suite N).ServerKey)

/-- The table apart from strings and symbols. -/
def apartE : ∀ x : Out C N u ⊕ (C.suite N).SymQ,
    Comp ((Bytes ⊕ (C.suite N).SymQ) ⊕ Ent (C.suite N) u)
      (SumR (SumR (RB Bytes Block) fun _ => (C.suite N).P.F) (EntR (C.suite N) u))
      (SumR (OutR C N u) (fun _ => (C.suite N).P.F) x)
  | .inl (.inl b) => liftL (liftL (ask b))
  | .inl (.inr x) => liftR (ask x)
  | .inr q => liftL (liftR (ask q))

/-- A program with its registers and its table, as a classical program on strings. -/
noncomputable def denE (c : EM T E u M Bool) : SymStr (C.suite N) Bool :=
  Prod.fst <$> ((den (fun q => ask (R := SumR (OutR C N u) fun _ => (C.suite N).P.F) (.inl q))
    c.dense).subst apartE).sim (keepL (ro (unif (EntR (C.suite N) u)))) []

theorem eval_denE (c : EM T E u M Bool) (G) (O : Bytes → Block) :
    ((denE T E c).subst (fixCalls G)).eval O = (PMF.uniformOfFintype (∀ x, EntR (C.suite N) u x)).bind
      fun τ => ((Quantum.flat G c.dense).subst (fixTab τ)).eval O := by
  rw [eval_subst_of (joinH O G) _ _ (by rintro (_ | _) <;> rfl), denE, eval_map, Quantum.eval_keepL,
    lazy_eq_eager_unif]
  refine congrArg _ (funext fun τ => ?_)
  rw [eval_fixL', eval_subst_of (joinH (joinH O τ) G) _ _ (by rintro ((_ | _) | _) <;> rfl),
    eval_subst_of (joinH O τ) _ _ (by rintro (_ | _) <;> rfl), Quantum.flat,
    eval_subst_of (joinH (joinH O τ) G) _ _ (by rintro (_ | _) <;> rfl)]

/-- Its value on a function of strings is the mean over the table. -/
theorem ex_denE (c : EM T E u M Bool) (G) (O : Bytes → Block) :
    Ex (((denE T E c).subst (fixCalls G)).eval O) (fun b => if b then 1 else 0) =
      Ex (PMF.uniformOfFintype (∀ x, EntR (C.suite N) u x)) fun τ => c.val (joinH O τ) G := by
  rw [eval_denE, ex_bind]
  refine ex_congr _ fun τ _ => ?_
  rw [eval_subst_of (joinH O τ) _ _ (by rintro (_ | _) <;> rfl), MProg.ex_dense]

theorem eval_algoE {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂]
    (κ₁ : (regE T E u M).D ↪ K₁) (κ₂ : domO C N u M ↪ K₂) {c : EM T E u M Bool} {V}
    (h : c.Cost wMulti V) (L G) :
    (Algo.den (c.algo κ₁ κ₂ (2 * V + 1) (16 * V + 1) (onLeftLog L))).eval G =
      Sylvanite.out (unif _) ((denE T E c).subst (fixCalls G)) L := by
  refine (MProg.eval_algo κ₁ κ₂ h (by omega) (by omega) _ G).trans ?_
  refine Eq.trans (by congr!) ((out_right_eager (Quantum.flat G c.dense) L).trans ?_)
  exact out_congr_eval fun O => by rw [eval_denE, eval_bind, eval_coin]

/-- The strings that the table and the check hash change are changed block by block. -/
def Blockwise : Prop := ∀ h : (C.suite N).HQ, (∀ s, h ≠ .expA s) → ∀ r w i,
  (T.β.split (.inl (.inl h))).symm (r, (T.β.split (.inl (.inl h)) w).2) i =
    putAt T (.inl (.inl h)) i r (w i)

end Sylvanite.Final.QPrf
