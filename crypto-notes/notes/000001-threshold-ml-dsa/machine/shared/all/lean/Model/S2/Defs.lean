import Model.QM.Alg
namespace Skel.Q
open Skel
variable {X Y X' Y' : Type}

structure Reg2 (X Y X' Y' : Type) : Type 1 extends Reg X Y where
  y0' : Y'
  pt' : B → X'
  act' : Y' → B → B
  act_act' : ∀ y b, act' y (act' y b) = b
  pt_act' : ∀ y b, pt' (act' y b) = pt' b
@[reducible] def Reg2.snd (R : Reg2 X Y X' Y') : Reg X' Y' :=
  ⟨R.B, R.uB, R.nodup, R.all, R.b0, R.y0', R.pt', R.act', R.act_act', R.pt_act'⟩
def Ins.toSnd {R : Reg2 X Y X' Y'} {β : Type} (I : Ins R.toReg β) : Ins R.snd β := ⟨I.l, I.M, I.le⟩
def Ins.toFst {R : Reg2 X Y X' Y'} {β : Type} (I : Ins R.snd β) : Ins R.toReg β := ⟨I.l, I.M, I.le⟩

open Classical in
noncomputable def Reg.permM (R : Reg X Y) (h : X → Y) (b c : R.B) : Rat := if c = R.act (h (R.pt b)) b then 1 else 0
theorem lsum_pick {ι : Type} [DecidableEq ι] {u : List ι} (hn : u.Nodup) {a : ι} (ha : a ∈ u) (f : ι → Rat) :
    lsum u (fun c => (if c = a then 1 else 0) * f c) = f a := by
  induction u with
  | nil => cases ha
  | cons x u ih =>
    have hx := List.nodup_cons.1 hn
    rw [lsum_cons]
    by_cases e : x = a
    · subst e
      have : lsum u (fun c => (if c = x then (1 : Rat) else 0) * f c) = lsum u fun _ => 0 :=
        lsum_congr fun c hc => by rw [if_neg fun (e : c = x) => hx.1 (e ▸ hc), Rat.zero_mul]
      rw [this, lsum_zero, if_pos rfl]; grind
    · rw [if_neg e, ih hx.2 ((List.mem_cons.1 ha).resolve_left (Ne.symm e))]; grind
open Classical in
theorem Reg.app_permM (R : Reg X Y) (h : X → Y) (v : R.V) : R.app (R.permM h) v = R.orc h v :=
  funext fun _ => lsum_pick R.nodup (R.all _) v
noncomputable def Reg.perm (R : Reg X Y) (h : X → Y) : Ins R Unit :=
  ⟨[()], fun _ => R.permM h, fun v => by rw [lsum_cons, lsum_nil, R.app_permM, Reg.nrm_orc, Rat.add_zero]; exact Rat.le_refl⟩

inductive QP2 (R : Reg2 X Y X' Y') (Q A : Type) (α : Type) : Type 1
  | ret (x : α)
  | ask (q : Q) (k : A → QP2 R Q A α)
  | coin {β : Type} (d : Dist β) (k : β → QP2 R Q A α)
  | meas {β : Type} (I : Ins R.toReg β) (k : β → QP2 R Q A α)
  | qry (ov : Table X Y) (k : QP2 R Q A α)
  | qry' (ov : Table X' Y') (k : QP2 R Q A α)

namespace QP2
variable {R : Reg2 X Y X' Y'} {Q A Q' A' α τ : Type} [DecidableEq X] [DecidableEq X']
noncomputable def fixFst (h : X → Y) : QP2 R Q A α → QP R.snd Q A α
  | ret x => .ret x
  | ask q k => .ask q fun a => fixFst h (k a)
  | coin d k => .coin d fun b => fixFst h (k b)
  | meas I k => .meas I.toSnd fun o => fixFst h (k o)
  | qry ov k => .meas (R.toReg.perm (over ov h)).toSnd fun _ => fixFst h k
  | qry' ov k => .qry ov (fixFst h k)
def Budget (c : Q → Nat) (cq cq' : Nat) : QP2 R Q A α → Nat → Prop
  | ret _, _ => True
  | ask q k, n => c q ≤ n ∧ ∀ a, Budget c cq cq' (k a) (n - c q)
  | coin d k, n => ∀ b, d.Supp b → Budget c cq cq' (k b) n
  | meas _ k, n => ∀ o, Budget c cq cq' (k o) n
  | qry _ k, n => cq ≤ n ∧ Budget c cq cq' k (n - cq)
  | qry' _ k, n => cq' ≤ n ∧ Budget c cq cq' k (n - cq')
end QP2

end Skel.Q
