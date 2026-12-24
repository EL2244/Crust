import Model.QM.Bridge
namespace Skel.Q
open Skel Skel.Dist Skel.Prog

section laws
variable {Q A Q' A' α β γ τ : Type}
theorem pbind_assoc (T : Prog Q A α) (f : α → Prog Q A β) (g : β → Prog Q A γ) :
    (T.bind f).bind g = T.bind fun x => (f x).bind g := by
  induction T with
  | ret x => rfl
  | ask q k ih => exact congrArg (Prog.ask q) (funext ih)
  | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
theorem pvia_bind (i : τ → Q → Prog Q' A' (A × τ)) (T : Prog Q A α) (f : α → Prog Q A β) (t : τ) :
    (T.bind f).via i t = (T.via i t).bind fun r => (f r.1).via i r.2 := by
  induction T generalizing t with
  | ret x => rfl
  | ask q k ih => simp only [Prog.bind, via, pbind_assoc]; exact congrArg _ (funext fun r => ih r.1 r.2)
  | coin d k ih => exact congrArg (Prog.coin d) (funext fun b => ih b t)
theorem fail_bind (f : α → Prog Q A β) : (Prog.fail : Prog Q A α).bind f = Prog.fail :=
  congrArg (Prog.coin _) (funext fun b => b.elim)
theorem fail_via (i : τ → Q → Prog Q' A' (A × τ)) (t : τ) : (Prog.fail : Prog Q A α).via i t = Prog.fail :=
  congrArg (Prog.coin _) (funext fun b => b.elim)
end laws

section lift
variable {X Y Q A Q' A' α β τ : Type}
structure IsLift (inj : X → Q) (prj : A → Option Y) (L : Prog X Y α → Prog Q A α) : Prop where
  ret : ∀ x, L (.ret x) = .ret x
  ask : ∀ x k, L (.ask x k) = .ask (inj x) fun a => (prj a).elim Prog.fail fun y => L (k y)
  coin : ∀ (γ : Type) (d : Dist γ) k, L (.coin d k) = .coin d fun b => L (k b)
def Passes (inj : X → Q) (prj : A → Option Y) (inj' : X → Q') (prj' : A' → Option Y) (impl : τ → Q → Prog Q' A' (A × τ)) (t : τ) :
    Prop := ∃ f : A' → Option A, (∀ a', (f a').bind prj = prj' a') ∧
      ∀ x, impl t (inj x) = .ask (inj' x) fun a' => (f a').elim Prog.fail fun a => .ret (a, t)

variable {inj : X → Q} {prj : A → Option Y} {inj' : X → Q'} {prj' : A' → Option Y} {impl : τ → Q → Prog Q' A' (A × τ)} {t : τ}
theorem lift_via {L : Prog X Y α → Prog Q A α} {L' : Prog X Y α → Prog Q' A' α} (h : IsLift inj prj L) (h' : IsLift inj' prj' L')
    (p : Passes inj prj inj' prj' impl t) (P : Prog X Y α) : (L P).via impl t = (L' P).map fun x => (x, t) := by
  obtain ⟨f, hf, hi⟩ := p
  induction P with
  | ret x => rw [h.ret, h'.ret]; rfl
  | ask x k ih =>
    rw [h.ask, h'.ask]
    simp only [via, hi, Prog.map, Prog.bind]
    refine congrArg _ (funext fun a' => ?_)
    rw [← hf a']
    cases f a' with
    | none => simp only [Option.elim, Option.bind, fail_bind]
    | some a =>
      simp only [Option.elim, Option.bind, Prog.bind]
      cases prj a with
      | none => simp only [fail_via, fail_bind]
      | some y => exact ih y
  | coin d k ih => rw [h.coin, h'.coin]; exact congrArg (Prog.coin d) (funext ih)

theorem passes_of {L' : Prog X Y Y → Prog Q' A' Y} (h' : IsLift inj' prj' L') (mk : Y → A) (hm : ∀ y, prj (mk y) = some y)
    (hi : ∀ x, impl t (inj x) = (L' (.ask x .ret)).map fun y => (mk y, t)) : Passes inj prj inj' prj' impl t := by
  refine ⟨fun a => (prj' a).map mk, fun a => ?_, fun x => ?_⟩
  · show ((prj' a).map mk).bind prj = prj' a
    cases prj' a with
    | none => rfl
    | some y => exact hm y
  · rw [hi, h'.ask]
    simp only [Prog.map, Prog.bind]
    refine congrArg _ (funext fun a => ?_)
    cases prj' a with
    | none => exact fail_bind _
    | some y => simp only [Option.elim, Option.map, h'.ret, Prog.bind]

variable [DecidableEq X] {R : Reg X Y}
theorem den_via {L : Prog X Y (X → Y) → Prog Q A (X → Y)} {L' : Prog X Y (X → Y) → Prog Q' A' (X → Y)} (h : IsLift inj prj L)
    (h' : IsLift inj' prj' L') (p : Passes inj prj inj' prj' impl t) (T : QP R Q A α) :
    (T.den L).via impl t = (T.via impl (fun _ => []) t).den L' := by
  unfold QP.den
  rw [pvia_bind, lift_via h h' p, Prog.map, pbind_assoc]
  exact congrArg _ (funext fun g => (QP.born_via g impl T t R.v0).symm)
theorem den_via_bind {L : Prog X Y (X → Y) → Prog Q A (X → Y)} {L' : Prog X Y (X → Y) → Prog Q' A' (X → Y)} (h : IsLift inj prj L)
    (h' : IsLift inj' prj' L') (p : Passes inj prj inj' prj' impl t) (T : QP R Q A α) (f : α × τ → Prog Q' A' β) :
    ((T.den L).via impl t).bind f = ((T.via impl (fun _ => []) t).bind fun r => .ofProg (f r)).den L' := by
  rw [den_via h h' p, QP.den_bind_ofProg]
theorem out_den_coin {γ : Type} (L : Prog X Y (X → Y) → Prog Q A (X → Y)) (d : Dist γ) (k : γ → QP R Q A α) (f : α → Prog Q A β)
    (S : Sys Q A) (g : β → Rat) :
    ((((QP.coin d k).den L).bind f).out S).E g = d.E fun b => ((((k b).den L).bind f).out S).E g := by
  simp only [Prog.out, E_map, E_bind, E_run_bind, run_den_coin]
  exact E_comm _ _ _
theorem out_den_coin' {γ : Type} (L : Prog X Y (X → Y) → Prog Q A (X → Y)) (d : Dist γ) (k : γ → QP R Q A α)
    (S : Sys Q A) (g : α → Rat) : (((QP.coin d k).den L).out S).E g = d.E fun b => (((k b).den L).out S).E g := by
  simp only [Prog.out, E_map, E_bind, run_den_coin]
  exact E_comm _ _ _

omit [DecidableEq X] in
theorem IsLift.budget {L : Prog X Y α → Prog Q A α} (h : IsLift inj prj L) {c : Q → Nat} {a : Nat} (hc : ∀ x, c (inj x) = a)
    {P : Prog X Y α} {n : Nat} (hP : Budget (fun _ => 1) P n) : Budget c (L P) (a * n) := by
  induction P generalizing n with
  | ret x => rw [h.ret]; trivial
  | ask x k ih =>
    have h1 : 1 ≤ n := hP.1
    rw [h.ask]
    refine ⟨by rw [hc]; exact Nat.le_mul_of_pos_right a h1, fun r => ?_⟩
    show Budget c ((prj r).elim Prog.fail fun y => L (k y)) (a * n - c (inj x))
    rw [hc]
    cases prj r with
    | none => exact budget_fail _ _
    | some y => exact (ih y (hP.2 y)).mono (by show a * (n - 1) ≤ _; rw [Nat.mul_sub, Nat.mul_one]; omega)
  | coin d k ih => rw [h.coin]; exact fun b hb => ih b (hP b hb)
end lift
end Skel.Q
