import Sylvanite.Spec.Math.Quantum.PrfMake
import Sylvanite.Proof.Math.Quantum.PrfInto
import Sylvanite.Proof.Math.Quantum.PrfTrans
import Sylvanite.Proof.Math.Protocol.Bytes.Watch
/-! One run of the keys phase, read on the oracle of strings and typed queries. -/
open ENNReal
namespace Sylvanite

theorem Comp.eval_congr_cost {Q α : Type} {R : Q → Type} {w : Q → ℕ} {c : Comp Q R α}
    (hc : c.Cost w 0) {H H' : ∀ q, R q} (h : ∀ q, w q = 0 → H q = H' q) : c.eval H = c.eval H' := by
  generalize e : 0 = n at hc
  induction hc with
  | pure a n => rfl
  | query q k n _ ih => simp only [Comp.eval, h q (by omega), ih _ (by omega)]
  | sample p k n _ ih => simp only [Comp.eval, ih _ e]

namespace Final.QPrf
open Quantum Suite Seeding Function
open Sylvanite.Comp hiding pure
variable {P : Params} (C : Consts P) (N : Proofs P C.hashes)

variable {C N}

def wCl : (C.seeding N).Q → ℕ
  | .inl (.inr (.inl _)) => 1
  | _ => 0

theorem keyGen_noCl (s) : ((C.seeding N).keyGen s).Cost wCl 0 := by
  have one : ∀ t, ((C.seeding N).keyAttempt t).Cost (fun q => wCl (.inl q)) 0 := fun t => by
    refine .bind (m := 0) (Cost.ask _) fun r => ?_
    dsimp only
    split
    · split_ifs
      · split
        · refine .bind (m := 0) (Cost.subst (w := fun _ => 0) (fun q => Cost.ask
            (w := fun q => wCl (.inl q)) (.inr (.inr q))) (Cost.zero _)) fun π => ?_
          split
          exacts [.bind (m := 0) (Cost.ask _) fun _ => .pure _ _, .pure _ _]
        · exact .pure _ _
      · exact .pure _ _
    · exact .pure _ _
  refine .bind (m := 0) (.bind (m := 0) (cost_forFin (m := 0) fun _ => Cost.ask _) fun _ =>
    cost_forFin (m := 0) fun _ => Cost.ask _) fun ts =>
    Cost.subst (w := fun q => wCl (.inl q)) (fun q => ?_) ?_
  · rcases q with (_ | _ | _ | _ | _ | _) | q
    case inl.kid =>
      exact .bind (m := 0) (Cost.ask _) fun _ => .bind (m := 0) (Cost.ask _) fun _ => Cost.ask _
    all_goals exact Cost.ask _
  · generalize List.finRange _ = l
    induction l with
    | nil => exact .pure _ _
    | cons a l ih =>
      refine .bind (m := 0) ((one _).map _) fun o => ?_
      cases o
      exacts [ih, .pure _ _]

variable (T : Setting C N)

theorem keysQ_eq (u : ℕ) : keysQ T u = iter (mk₂ T) u := by
  have : ∀ u, (typed T.W (attempts T.W) T.Good).keys u =
      iter (typed T.W (attempts T.W) T.Good).make u := fun u => by
    induction u with
    | zero => rfl
    | succ n ih => rw [Scheme.keys, ih]; rfl
  rw [keysQ, this]; exact iter_subst _ _ _

/-- The result of KeyGen for the seed `s`. -/
noncomputable def made (O : ∀ q, TR C N q) (s : Digest)
    (o : Option (Fin P.keyTries × (C.suite N).ServerKey)) : Made C N :=
  (0, o.map fun x => ((x.2, C.encSk s x.1 (O (.inr (.inr (.kid2 x.2.π)))) x.2.kid),
    T.W.pk (x.2.pk, x.2.π)))

theorem eval_make (O : ∀ q, TR C N q) : (typed T.W (attempts T.W) T.Good).make.eval O =
    (PMF.uniformOfFintype Digest).bind fun s =>
      (((C.seeding N).keyGen s).eval fun q => O (.inr q)).map (made T O s) := by
  simp only [Scheme.make, eval_bind, eval_coin]
  erw [PMF.bind_map]
  refine congrArg _ (funext fun s => ?_)
  simp only [typed, Function.comp, partialInv_left encD_injective _, attempts]
  refine (eval_subst_of (H := fun q => O (.inr q)) _ _ (fun _ => rfl) _).trans ?_
  erw [eval_bind, eval_map, PMF.bind_map]
  refine congrArg _ (funext fun o => ?_)
  rcases o with _ | ⟨a, k⟩
  · rfl
  · simp [made, extra]

theorem eval_mk₂ (O : ∀ q, TR C N q) : (mk₂ T).eval ((into C N).pull O) =
    (PMF.uniformOfFintype Digest).bind fun s =>
      (((C.seeding N).keyGen s).eval fun q => O (.inr q)).map (made T O s) := by
  let O' : ∀ q, TR C N q
    | .inr (.inl (.inr (.inl q))) => Classical.arbitrary ((C.suite N).cl.R q)
    | .inl _ => Classical.arbitrary Block
    | q => O q
  refine (eval_subst_of (H := O') _ _ (by rintro (_ | (_ | _ | _) | _) <;> rfl) _).trans ?_
  erw [eval_make]
  refine congrArg _ (funext fun s => ?_)
  rw [Comp.eval_congr_cost (keyGen_noCl s) (H' := fun q => O (.inr q))
    (by rintro ((_ | _ | _) | _) h <;> first | rfl | cases h)]
  rfl

theorem mk₂_cost : (mk₂ T).QBound (P.keyTries * (3 * T.cpk + 8) + 1) := by
  refine Cost.subst (w := fun _ => 1) (fun q => ?_) (.sample _ _ _ fun b => ?_)
  · rcases q with _ | (_ | _ | _) | _
    exacts [.pure _ _, Cost.ask _, .pure _ _, Cost.ask _, Cost.ask _]
  · change Cost _ (match partialInv encD b with | none => _ | some s => _) _
    split
    · exact .pure _ _
    refine Cost.liftR (((BW.qb_keyGen T.faithful T.costPk _).map _).bind fun o => ?_)
    rcases o with ⟨l, _ | ⟨a, k⟩⟩
    exacts [.pure _ _, (Cost.ask _).bind (m := 0) fun _ => .pure _ _]

end Final.QPrf
end Sylvanite
