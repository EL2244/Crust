import Sylvanite.Spec.Lemmas.Math.Quantum.LocalInst
import Sylvanite.Proof.Math.Quantum.Local
/-!
Restriction to a part of the oracle as instances of `Local`: the law of `Emb.drop`, the calls of `Emb.keep`, and
`Local.right`, which keeps the right oracle, with its output and cost.
-/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Quantum
open Sylvanite.Comp
variable {Q Q₁ Q₂ : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {α : Type}

namespace Emb
variable (E : Emb R₁ R)

variable [DecidableEq Q] [DecidableEq Q₁]

variable [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [∀ q, Fintype (R₁ q)] [∀ q, Nonempty (R₁ q)]

theorem drop_law' (c : Comp Q R α) {L₁ L' L} (h : E.Joined L₁ L' L) :
    ((c.subst E.drop.link).run (prodH (ro (unif R)) (ro (unif R₁))) (L', L₁)).map Prod.fst =
      Sylvanite.out (unif R) c L := by
  rw [run_subst]
  refine run_fst_eq (fun s L => E.Joined s.2 s.1 L) (fun q s L h => ?_) c h
  cases e : E.dec q with
  | none => simpa [drop, e, prodH] using (E.step_rest h e).map_left
  | some a => simpa [drop, e, prodH, PMF.map_comp, Function.comp_def] using (E.step_emb h e).map_left

theorem drop_law : E.drop.Law := fun _ c => E.drop_law' c E.joined_nil

variable {M : Reg Q}

/-- An embedded input is passed on. -/
theorem keep_cl {q a} (e : E.dec q = some a) (L : Log Q R) :
    E.keep.cl q L = (fun r => (a.2 r, L)) <$> ask a.1 := by
  simp [Local.cl, keep, e, keepL]

end Emb

/-- Keeps the right oracle. -/
def Local.right : Local (SumR R₁ R₂) R₂ R₁ where
  Φ H₂ H₁ := joinH H₁ H₂
  link
    | .inl q => ask (Q := Q₂ ⊕ Q₁) (R := SumR R₂ R₁) (.inr q)
    | .inr q => ask (Q := Q₂ ⊕ Q₁) (R := SumR R₂ R₁) (.inl q)
  link_eval := by rintro _ _ (q | q) <;> rfl
  link_cost := by
    rintro (q | q)
    · exact (Cost.ask _).mono (Nat.zero_le _)
    · exact Cost.ask _
  src := Sum.getRight?
  side q := q.elim (fun y => {y}) fun _ => ∅
  dep := by
    rintro (q | q) _ _ _ _ h h'
    · exact h' q (by simp)
    · exact h q rfl

section
variable [DecidableEq Q₁] [DecidableEq Q₂] [∀ q, Fintype (R₁ q)] [∀ q, Nonempty (R₁ q)]
  [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)] [∀ q, Nonempty (SumR R₁ R₂ q)]
  {M : Reg (Q₁ ⊕ Q₂)}

theorem out_right (c : Prog (SumR R₁ R₂) M (Q₁ ⊕ Q₂) (SumR R₁ R₂) α) (L₁ L₂) :
    Sylvanite.out (unif R₂) (den ask (Local.right.prog c L₁)) L₂ =
      ((den ask c).run (prodH (ro (unif R₁)) (ro (unif R₂))) (L₁, L₂)).map Prod.fst := by
  classical
  have : ∀ q, Fintype (SumR R₁ R₂ q) := fun q => by cases q <;> infer_instance
  rw [Local.out_prog, run_subst, show (L₂, L₁) = Prod.swap (L₁, L₂) from rfl, ← run_map_state' Prod.swap
    (h := prodH (ro (unif R₁)) (ro (unif R₂))) _ _ (L₁, L₂), PMF.map_comp]
  · rfl
  rintro (q | q) s <;> simp [Local.right, prodH, PMF.map_comp, Function.comp_def]

theorem right_cost {c : Prog (SumR R₁ R₂) M (Q₁ ⊕ Q₂) (SumR R₁ R₂) α} {a n} {w : Q₂ → ℕ}
    (h : c.Cost (weight a (Sum.elim (fun _ => 0) w)) n) (L) :
    (Local.right.prog c L).Cost (weight a w) n :=
  Local.prog_cost' _ (by rintro (q | q) <;> exact Cost.ask _) h L

end

end Sylvanite.Quantum
