import Faest.QProof.QRes0
/-! Superposition queries of the reductions. -/
namespace Faest
open Prog
theorem pFalse {S : Sig} {α : Type} (a : Prog S α) (n : Nat) : a.AtMost (fun _ => false) n := by
  induction a with
  | pure a => trivial
  | unif j k ih => exact ih
  | query q k ih => simpa [Prog.AtMost] using ih
namespace QProg
variable {S S' : Sig} {m d : Nat} {α σ : Type} {p : S.Q → Bool} {p' : Query → Bool}

theorem cl0 (a : Prog S α) : AtMost (fun _ => false) p' (ofProg a : QProg S m d α) 0 :=
  atMost_ofProg (pFalse _ _)

theorem atMost_sim_q {h : (q : S.Q) → σ → Prog S' (S.R q × σ)} {ov} {a : QProg S m d α} {n : Nat}
    (h₁ : AtMost p p' a n) (s : σ) : AtMost (fun _ => false) p' (a.simulate h ov s) n := by
  simpa using atMost_simulate (P := fun _ => false) (h := h) (ov := ov) (p₂ := fun _ => false) (c := 0) (n₂ := 0)
    (fun _ _ => pFalse _ _) h₁ (atMost_false _ _) s
end QProg
namespace Ctx
variable {C : Ctx} {d : Nat} {α β : Type} {F : C.QFam d α} {fin : C.Final α} {q : Tag → Nat} {qs : Nat}

theorem qSimRun_q {B : QProg C.WSig C.P.M d α} (hB : C.QBnd B q qs) {S : Sig} (ro : Query → Prog S C.Ans)
    (ov pk body) (fin : α → C.View → Prog C.O β) (t : Tag) :
    (C.qSimRun ro ov pk body B fin).AtMost (fun _ => false) (·.tag = t) (q t) := by
  unfold qSimRun
  exact (QProg.atMost_sim_q (hB.1 t) _).bind (n' := 0) fun _ => QProg.cl0 _

theorem qTreeAdv_q (hA : ∀ sel pk, C.QBnd (F sel pk) q qs) (t : Tag) :
    (C.qTreeAdv F fin).AtMost (fun _ => false) (·.tag = t) (q t) := by
  unfold qTreeAdv
  exact (QProg.cl0 _).bind0 fun _ => qSimRun_q (hA _ _) _ _ _ _ _ t

theorem qPrgAdv_q (hA : ∀ sel pk, C.QBnd (F sel pk) q qs) (t : Tag) (pk) :
    (C.qPrgAdv F fin pk).AtMost (fun _ => false) (·.tag = t) (q t) := fun _ =>
  (QProg.cl0 _).bind0 fun _ => (QProg.cl0 _).bind0 fun _ => qSimRun_q (hA _ _) _ _ _ _ _ t

theorem qInjAdv_q {F : C.QFam d (Bits × Bits)} {fin : C.Final (Bits × Bits)}
    (hA : ∀ sel pk, C.QBnd (F sel pk) q qs) (t : Tag) :
    (C.qInjAdv F fin).AtMost (fun _ => false) (·.tag = t) (q t) := by
  unfold qInjAdv
  exact (QProg.cl0 _).bind0 fun _ => (QProg.cl0 _).bind0 fun _ => qSimRun_q (hA _ _) _ _ _ _ _ t

end Ctx
end Faest
