import Model.QM.Game
import Model.QL.Lift
set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace Skel.Q
open Skel Skel.Dist Skel.Prog
variable {X Y Q A Q' A' α β τ : Type} {R : Reg X Y}
theorem bi_bind {c : Q → Nat} {cq : Nat} {I : α → Prop} {P : Prog Q A α} {f : α → QP R Q A β} {n m : Nat} (h : E2E.PG.BI c I P n)
    (hf : ∀ x, I x → (f x).Budget c cq m) : ((QP.ofProg P).bind f).Budget c cq (n + m) := by
  induction P generalizing n with
  | ret x => exact (hf x h).mono (by omega)
  | ask q k ih =>
    have h1 := h.1
    exact ⟨Nat.le_trans h1 (by omega), fun a => (ih a (h.2 a)).mono (by omega)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem budget_viaI {c : Q → Nat} {c' : Q' → Nat} {cq : Nat} {I : τ → Prop} (ov : τ → Table X Y)
    (hi : ∀ t q, I t → E2E.PG.BI c' (fun r => I r.2) (impl t q) (c q)) {T : QP R Q A α} {n : Nat} (h : T.Budget c cq n) (t : τ)
    (ht : I t) : (T.via impl ov t).Budget c' cq n := by
  induction T generalizing n t with
  | ret x => trivial
  | ask q k ih =>
    have a := h.1
    exact (bi_bind (hi t q ht) fun r hr => ih r.1 (h.2 r.1) r.2 hr).mono (by omega)
  | coin d k ih => exact fun b hb => ih b (h b hb) t ht
  | meas J k ih => exact fun o => ih o (h o) t ht
  | qry u k ih => exact ⟨h.1, ih h.2 t ht⟩
end Skel.Q

namespace E2E.QM
open MM Fields Classical Skel Skel.Q Skel.Dist Skel.Prog
variable {R : HReg} {α : Type}

def prjC : Ans → Option Y | .y y => some y | _ => none
def prjV : VA → Option Y | .y y => some y | _ => none
def prjH : AH → Option Y | .y y => some y | _ => none
theorem isLift_C : IsLift (α := α) Cmd.hash prjC liftC :=
  ⟨fun _ => rfl, fun x k => by rw [liftC]; exact congrArg (Prog.ask _) (funext fun a => by cases a <;> rfl), fun _ _ _ => rfl⟩
theorem isLift_V : IsLift (α := α) VQ.hash prjV liftV :=
  ⟨fun _ => rfl, fun x k => by rw [liftV]; exact congrArg (Prog.ask _) (funext fun a => by cases a <;> rfl), fun _ _ _ => rfl⟩
theorem isLift_H : IsLift (α := α) QH.hash prjH liftHH :=
  ⟨fun _ => rfl, fun x k => by rw [liftHH]; exact congrArg (Prog.ask _) (funext fun a => by cases a <;> rfl), fun _ _ _ => rfl⟩

theorem ctrl_passes (U : Setup) (cap : Caps) (E : Env) (named : Bool) (s : World) :
    Passes Cmd.hash prjC VQ.hash prjV (ctrl U cap E named) s :=
  passes_of isLift_V .y (fun _ => rfl) fun _ => by simp only [ctrl, askH]
theorem sim_passes (E : Env) (j : Nat) : Passes VQ.hash prjV QH.hash prjH (sim E j) {} :=
  passes_of isLift_H .y (fun _ => rfl) fun _ => by
    unfold sim
    rw [if_neg (by simp)]
    simp only [askH]
theorem noteReq_passes (l : List Bytes) : Passes Cmd.hash prjC Cmd.hash prjC noteReq l := ⟨some, fun _ => rfl, fun _ => rfl⟩

theorem prog_den (U : Setup) (cap : Caps) (named : Bool) (A : QAdv R α) (fin : α → World → Prog VQ VA Bool) (E : Env) :
    prog U cap named A.den fin E = (progQ U cap named A fin E).den liftV :=
  den_via_bind isLift_C isLift_V (ctrl_passes U cap E named {}) (A E) fun r => fin r.1 r.2
theorem simAdv_den (E : Env) (j : Nat) (T : QP R VQ VA α) : simAdv E j (T.den liftV) = (simQ E j T).den liftHH := by
  unfold simAdv simQ
  rw [den_via_bind isLift_V isLift_H (sim_passes E j)]
  refine congrArg (QP.den _) (congrArg _ (funext fun r => ?_))
  cases r.2.out <;> rfl
theorem keyToForge_den (A : QAdv R (Key × (Nat → Int))) : keyToForge A.den = (keyToForgeQ A).den := funext fun E =>
  den_via_bind isLift_C isLift_C (noteReq_passes []) (A E) fun r => (liftC (signZero E r.1.1 r.1.2 r.2)).map fun o => (r.1.1, o)

theorem progQ_bud (a b g : Nat) (U : Setup) (cap : Caps) (named : Bool) (E : Env) (A : QAdv R α)
    (fin : α → World → Prog VQ VA Bool) (hf : ∀ o s, Budget (PG.cv a b g) (fin o s) g) {qH qM : Nat} (hA : Within A qH qM) :
    (progQ U cap named A fin E).Budget (PG.cv a b g) a (a * qH + (a * 366 + b * 7) * qM + g) := by
  have h := ((hA E).1.scale a).add ((hA E).2.scale (a * 366 + b * 7))
  rw [Nat.mul_one, Nat.mul_zero, Nat.add_zero] at h
  exact (budget_viaI (I := fun s : World => PG.LInv s.procs) _ (PG.ctrl_bud a b g U cap E named) h {} fun _ x => nomatch x).bind
    fun _ => QP.Budget.ofProg (hf _ _)
theorem simQ_bud (a b : Nat) (E : Env) (j : Nat) {cq : Nat} {T : QP R VQ VA α} {n : Nat}
    (h : T.Budget (PG.cv a b (a * 3)) cq n) : (simQ E j T).Budget (PG.cf a b) cq n :=
  (QP.Budget.via _ (PG.sim_bud a b E j) h _).bind (m := 0) fun r => by
    split
    · trivial
    · exact QP.Budget.ofProg (budget_fail _ _)
theorem both_bud (U : Setup) (cap : Caps) (named : Bool) (E : Env) (j : Nat) (A : QAdv R α) (fin : α → World → Prog VQ VA Bool)
    (hf : ∀ a b g o s, Budget (PG.cv a b g) (fin o s) g) {qH qM : Nat} (hA : Within A qH qM) :
    (simQ E j (progQ U cap named A fin E)).Budget QH.isHash 1 (qH + 384 * qM + 3) ∧
    (simQ E j (progQ U cap named A fin E)).Budget QH.isMsg 0 (8 * qM) :=
  ⟨PG.cf_hash ▸ (simQ_bud 1 0 E j (progQ_bud _ _ _ U cap named E A fin (hf _ _ _) hA)).mono (by omega),
   PG.cf_msg ▸ (simQ_bud 0 1 E j (progQ_bud _ _ _ U cap named E A fin (hf _ _ _) hA)).mono (by omega)⟩
theorem within_key {A : QAdv R (Key × (Nat → Int))} {qH qM : Nat} (hA : Within A qH qM) : Within (keyToForgeQ A) (qH + 3) qM := fun E =>
  have nr : ∀ (c : Cmd → Nat) l q, Budget c (noteReq l q) (c q) := fun _ _ _ => ⟨Nat.le_refl _, fun _ => trivial⟩
  ⟨(QP.Budget.via _ (nr _) (hA E).1 _).bind fun _ => QP.Budget.ofProg (PG.bud_map
      ((isLift_C.budget (c := Cmd.isHash) (a := 1) (fun _ => rfl) (PG.signZero_bud ..)).mono (by omega)) _),
   (QP.Budget.via _ (nr _) (hA E).2 _).bind (m := 0) fun _ => QP.Budget.ofProg (PG.bud_map
      ((isLift_C.budget (c := Cmd.isMsg) (a := 0) (fun _ => rfl) (PG.signZero_bud ..)).mono (by omega)) _)⟩
theorem via_sup {Q A Q' A' τ : Type} {T : QP R Q A α} {u : Nat} (h : T.Budget (fun _ => 0) 1 u) (i : τ → Q → Prog Q' A' (A × τ)) (ov) (t : τ) :
    (T.via i ov t).Budget (fun _ => 0) 1 u := QP.Budget.via ov (fun _ _ => budget_zero _) h t
theorem sim_sup (U : Setup) (cap : Caps) (named : Bool) (E : Env) (j : Nat) {A : QAdv R α} (fin) {u : Nat} (h : Sup A u) :
    (simQ E j (progQ U cap named A fin E)).Budget (fun _ => 0) 1 u :=
  have a : (progQ U cap named A fin E).Budget (fun _ => 0) 1 u := (via_sup (h E) ..).bind (m := 0) fun _ => .ofProg (budget_zero _)
  (via_sup a ..).bind (m := 0) fun r => by
    split
    · trivial
    · exact .ofProg (budget_zero _)
theorem key_sup {A : QAdv R (Key × (Nat → Int))} {u : Nat} (h : Sup A u) : Sup (keyToForgeQ A) u := fun E =>
  (via_sup (h E) ..).bind (m := 0) fun _ => .ofProg (budget_zero _)
end E2E.QM
