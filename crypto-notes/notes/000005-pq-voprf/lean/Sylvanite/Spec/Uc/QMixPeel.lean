import Sylvanite.Spec.Uc.QMixPhys
import Sylvanite.Spec.Math.Quantum.OpenDefs
/-! A simulator that applies itself the part of a query that reads nothing. -/
namespace Sylvanite
open Quantum
variable {Q Q' Leak : Type} {R : Q → Type} {R' : Q' → Type} {M : Reg Q}

/-- The query on the basis states whose input is in `p`. -/
def Quantum.Query.part (q : Query R M) (p : Q → Bool) : Query R M where
  at' w := (q.at' w).filter p
  σ := q.onB (·.any p)
  dom w c h := q.dom w c (Option.filter_eq_some_iff.1 h).1
  reads _ _ w h := q.onB_reads _ fun hp c e => h c (by rw [e] at hp ⊢; simpa using hp)
  keeps H w := by rw [q.at_onB]

theorem Quantum.Query.onB_comm {q : Query R M} {K} (h : (Op.query q).Commutes K) (p H v w) :
    K (q.onB p H v) (q.onB p H w) = K v w := by
  by_cases e : q.at' v = q.at' w
  · rw [q.onB_apply, q.onB_apply, e]; split_ifs
    exacts [h.1 .., rfl]
  · rw [not_not.1 (mt (h.2 v w) e), not_not.1 (mt (h.2 _ _) (by rwa [q.at_onB, q.at_onB]))]

theorem Quantum.Query.part_comm {q : Query R M} {K} (h : (Op.query q).Commutes K) (p) :
    (Op.query (q.part p)).Commutes K :=
  ⟨fun _ => Query.onB_comm h _ _, fun v w e => congrArg (Option.filter p) (h.2 v w e)⟩

variable [∀ q, Nonempty (R q)]

noncomputable def Final.QSim.peel (X : Final.QSim R R' M Leak) : Final.QSim R R' M Leak :=
  { X with
    query := fun q s => X.wake s >>= fun s =>
      Comp.ask (Q := Op _ X.reg ⊕ _) (R := SumR OpR (Final.SimR R')) (.inl (.act
        ((Instr.perm (q.onB Option.isNone fun _ => Classical.arbitrary _)).onLeft X.e))) >>= fun _ =>
      X.query (q.part fun _ => true) s
    query_local := fun q s K h => (X.wake_local s K).bind fun s => (Prog.Commutes.askOp fun i => by
      change onLeft _ _ * onLeft _ _ = onLeft _ _ * onLeft _ _
      rw [onLeft_mul, onLeft_mul]
      congr 1; ext v w
      obtain ⟨v, rfl⟩ := (q.onB Option.isNone fun _ => Classical.arbitrary _).surjective v
      simp [Instr.perm, Matrix.mul_apply, Query.onB_comm h]).bind fun _ =>
      X.query_local _ s K (Query.part_comm h _) }

end Sylvanite
