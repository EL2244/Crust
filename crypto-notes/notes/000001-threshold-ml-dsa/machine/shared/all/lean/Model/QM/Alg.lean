import Model.QM.FS
namespace Skel.Q
open Skel Skel.Dist Skel.Prog
set_option linter.unusedSectionVars false
variable {X Y : Type} {R : Reg X Y}

theorem sq_nn (a : Rat) : 0 ≤ a * a := by
  rcases Rat.le_total (a := 0) (b := a) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (a := -a) (b := -a) (by grind) (by grind); grind
theorem inv_add_nn {η : Rat} (hη : 0 < η) : 0 ≤ 1 + η⁻¹ := by
  have := inv_nonneg' (Rat.le_of_lt hη); grind
theorem sq_near {η : Rat} (hη : 0 < η) (a b : Rat) : a * a ≤ (1 + η) * (b * b) + (1 + η⁻¹) * ((a - b) * (a - b)) := by
  have h := Rat.mul_nonneg (inv_nonneg' (Rat.le_of_lt hη)) (sq_nn (η * b - (a - b)))
  have e : η * η⁻¹ = 1 := Rat.mul_inv_cancel η (by grind)
  have e3 : η⁻¹ * ((η * b - (a - b)) * (η * b - (a - b))) =
      η * (b * b) - 2 * (b * (a - b)) + η⁻¹ * ((a - b) * (a - b)) := by grind
  rw [e3] at h; grind
theorem lsum_invol {ι : Type} {u : List ι} (hn : u.Nodup) (ha : ∀ b, b ∈ u) (σ : ι → ι) (hσ : ∀ b, σ (σ b) = b) (f : ι → Rat) :
    lsum u (fun b => f (σ b)) = lsum u f := by
  classical
  have e1 : lsum u (fun b => f (σ b)) = lsum u fun b => lsum u fun c => if σ b = c then f c else 0 :=
    lsum_congr fun b _ => (lsum_ite_eq hn (ha _) f).symm
  rw [e1, lsum_comm]
  refine lsum_congr fun c _ => Eq.trans (lsum_congr fun b _ => ?_) (lsum_ite_eq hn (ha (σ c)) fun _ => f c)
  by_cases e : σ b = c
  · rw [if_pos e, if_pos (by rw [← e, hσ])]
  · rw [if_neg e, if_neg fun e' => e (by rw [← e', hσ])]

namespace Reg
theorem nrm_v0 : R.nrm R.v0 = 1 := by
  classical
  refine Eq.trans (lsum_congr fun b _ => ?_) (lsum_ite_eq R.nodup (R.all R.b0) fun _ => (1 : Rat))
  unfold v0
  by_cases e : b = R.b0
  · rw [if_pos e, if_pos e.symm, Rat.mul_one]
  · rw [if_neg e, if_neg fun e' => e e'.symm, Rat.mul_zero]
theorem nrm_zero : R.nrm (fun _ => 0) = 0 :=
  (lsum_congr fun _ _ => Rat.mul_zero 0).trans (lsum_zero _)
theorem nrm_orc (h : X → Y) (v : R.V) : R.nrm (R.orc h v) = R.nrm v :=
  lsum_invol R.nodup R.all (fun b => R.act (h (R.pt b)) b) (fun b => by rw [R.pt_act, R.act_act]) fun b => v b * v b
theorem nrm_sub_comm (v w : R.V) : R.nrm (fun b => v b - w b) = R.nrm (fun b => w b - v b) :=
  lsum_congr fun b _ => by grind
theorem nrm_near {η : Rat} (hη : 0 < η) (v w : R.V) : R.nrm v ≤ (1 + η) * R.nrm w + (1 + η⁻¹) * R.nrm (fun b => v b - w b) := by
  unfold nrm
  rw [← lsum_mul_left, ← lsum_mul_left, ← lsum_add]
  exact lsum_le fun b _ => sq_near hη (v b) (w b)
theorem nrm_sub_le (v w : R.V) : R.nrm (fun b => v b - w b) ≤ 2 * R.nrm v + 2 * R.nrm w := by
  unfold nrm
  rw [← lsum_mul_left, ← lsum_mul_left, ← lsum_add]
  exact lsum_le fun b _ => by have := sq_nn (v b + w b); grind
theorem app_zero (M : R.B → R.B → Rat) : R.app M (fun _ => 0) = fun _ => 0 :=
  funext fun _ => (lsum_congr fun _ _ => Rat.mul_zero _).trans (lsum_zero _)
theorem app_sub (M : R.B → R.B → Rat) (v w : R.V) : R.app M (fun b => v b - w b) = fun b => R.app M v b - R.app M w b :=
  funext fun b => by unfold app; rw [← lsum_sub]; exact lsum_congr fun c _ => by grind
theorem app_smul (M : R.B → R.B → Rat) (c : Rat) (v : R.V) : R.app M (fun b => c * v b) = fun b => c * R.app M v b :=
  funext fun b => by unfold app; rw [← lsum_mul_left]; exact lsum_congr fun c _ => by grind
theorem nrm_smul (c : Rat) (v : R.V) : R.nrm (fun b => c * v b) = c * c * R.nrm v := by
  unfold nrm; rw [← lsum_mul_left]; exact lsum_congr fun b _ => by grind
theorem orc_sub (h : X → Y) (v w : R.V) : R.orc h (fun b => v b - w b) = fun b => R.orc h v b - R.orc h w b := rfl
end Reg

theorem Ins.dist {β : Type} (I : Ins R β) (v w : R.V) :
    lsum I.l (fun o => R.nrm fun b => R.app (I.M o) v b - R.app (I.M o) w b) ≤ R.nrm fun b => v b - w b :=
  Rat.le_trans (le_of_eq' (lsum_congr fun o _ => by rw [Reg.app_sub])) (I.le fun b => v b - w b)
theorem Ins.E_law {β : Type} (I : Ins R β) (v : R.V) (f : β → Rat) :
    R.nrm v * (I.law v).E f = lsum I.l fun o => R.nrm (R.app (I.M o) v) * f o := by
  show R.nrm v * lsum (I.l.map _) _ = _
  rw [lsum_map, ← lsum_mul_left]
  refine lsum_congr fun o ho => ?_
  show R.nrm v * ((R.nrm v)⁻¹ * R.nrm (R.app (I.M o) v) * f o) = _
  by_cases h0 : R.nrm v = 0
  · have h1 := le_lsum_of_mem (f := fun o => R.nrm (R.app (I.M o) v)) (fun _ _ => R.nrm_nonneg _) ho
    have h2 := I.le v
    have h3 := R.nrm_nonneg (R.app (I.M o) v)
    have h4 : R.nrm (R.app (I.M o) v) = 0 := by grind
    rw [h4, h0]; simp
  · have := Rat.mul_inv_cancel _ h0
    grind

section over
variable [DecidableEq X]
theorem over_nil (h : X → Y) : over [] h = h := rfl
theorem over_append (u w : Table X Y) (h : X → Y) : over (u ++ w) h = over u (over w h) := funext fun x => by
  unfold over; rw [look_append]; cases look u x <;> rfl
theorem over_cons (x : X) (y : Y) (w : Table X Y) (h : X → Y) : over ((x, y) :: w) h = setAt (over w h) x y := funext fun z => by
  unfold over setAt
  by_cases e : z = x
  · subst e; simp [look]
  · have : ¬ x = z := fun e' => e e'.symm
    simp [look, e, this]
end over

theorem prog_bind_assoc {Q A α β γ : Type} (T : Prog Q A α) (f : α → Prog Q A β) (g : β → Prog Q A γ) :
    (T.bind f).bind g = T.bind fun x => (f x).bind g := by
  induction T with
  | ret x => rfl
  | ask q k ih => exact congrArg (Prog.ask q) (funext ih)
  | coin d k ih => exact congrArg (Prog.coin d) (funext ih)

namespace QP
variable {Q A Q' A' α β γ τ : Type}
theorem bind_assoc (T : QP R Q A α) (f : α → QP R Q A β) (g : β → QP R Q A γ) :
    (T.bind f).bind g = T.bind fun x => (f x).bind g := by
  induction T with
  | ret x => rfl
  | ask q k ih => exact congrArg (QP.ask q) (funext ih)
  | coin d k ih => exact congrArg (QP.coin d) (funext ih)
  | meas I k ih => exact congrArg (QP.meas I) (funext ih)
  | qry ov k ih => exact congrArg (QP.qry ov) ih
theorem ofProg_bind (P : Prog Q A α) (f : α → Prog Q A β) :
    (ofProg (P.bind f) : QP R Q A β) = (ofProg P).bind fun x => ofProg (f x) := by
  induction P with
  | ret x => rfl
  | ask q k ih => exact congrArg (QP.ask q) (funext ih)
  | coin d k ih => exact congrArg (QP.coin d) (funext ih)
theorem via_ofProg (impl : τ → Q → Prog Q' A' (A × τ)) (ov : τ → Table X Y) (P : Prog Q A α) (t : τ) :
    (ofProg P : QP R Q A α).via impl ov t = ofProg (P.via impl t) := by
  induction P generalizing t with
  | ret x => rfl
  | ask q k ih =>
    simp only [ofProg, via, Prog.via, ofProg_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
  | coin d k ih => exact congrArg (QP.coin d) (funext fun b => ih b t)
theorem via_bind (impl : τ → Q → Prog Q' A' (A × τ)) (ov : τ → Table X Y) (T : QP R Q A α) (f : α → QP R Q A β) (t : τ) :
    (T.bind f).via impl ov t = (T.via impl ov t).bind fun r => (f r.1).via impl ov r.2 := by
  induction T generalizing t with
  | ret x => rfl
  | ask q k ih =>
    simp only [bind, via, bind_assoc]
    exact congrArg _ (funext fun r => ih r.1 r.2)
  | coin d k ih => exact congrArg (QP.coin d) (funext fun b => ih b t)
  | meas I k ih => exact congrArg (QP.meas I) (funext fun o => ih o t)
  | qry u k ih => exact congrArg (QP.qry (u ++ ov t)) (ih t)
section
variable [DecidableEq X] (h : X → Y)
theorem born_ofProg (P : Prog Q A α) (v : R.V) : born h (ofProg P : QP R Q A α) v = P := by
  induction P with
  | ret x => rfl
  | ask q k ih => exact congrArg (Prog.ask q) (funext ih)
  | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
theorem born_ofProg_bind (P : Prog Q A α) (f : α → QP R Q A β) (v : R.V) :
    born h ((ofProg P).bind f) v = P.bind fun x => born h (f x) v := by
  induction P with
  | ret x => rfl
  | ask q k ih => exact congrArg (Prog.ask q) (funext ih)
  | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
theorem born_bind_ofProg (T : QP R Q A α) (f : α → Prog Q A β) (v : R.V) :
    born h (T.bind fun x => ofProg (f x)) v = (born h T v).bind f := by
  induction T generalizing v with
  | ret x => exact born_ofProg h (f x) v
  | ask q k ih => exact congrArg (Prog.ask q) (funext fun a => ih a v)
  | coin d k ih => exact congrArg (Prog.coin d) (funext fun b => ih b v)
  | meas I k ih => exact congrArg (Prog.coin (I.law v)) (funext fun o => ih o _)
  | qry ov k ih => exact ih _
theorem born_via (impl : τ → Q → Prog Q' A' (A × τ)) (T : QP R Q A α) (t : τ) (v : R.V) :
    born h (T.via impl (fun _ => []) t) v = (born h T v).via impl t := by
  induction T generalizing t v with
  | ret x => rfl
  | ask q k ih =>
    simp only [via, born, Prog.via, born_ofProg_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2 v)
  | coin d k ih => exact congrArg (Prog.coin d) (funext fun b => ih b t v)
  | meas I k ih => exact congrArg (Prog.coin (I.law v)) (funext fun o => ih o t _)
  | qry u k ih => simp only [via, born, List.append_nil]; exact ih t _
theorem den_bind_ofProg (lift : Prog X Y (X → Y) → Prog Q A (X → Y)) (T : QP R Q A α) (f : α → Prog Q A β) :
    (T.bind fun x => ofProg (f x)).den lift = (T.den lift).bind f := by
  unfold den
  rw [prog_bind_assoc]
  exact congrArg _ (funext fun h => born_bind_ofProg h T f _)
end
variable {c : Q → Nat} {cq : Nat}
theorem Budget.mono {T : QP R Q A α} {n m : Nat} (h : T.Budget c cq n) (hnm : n ≤ m) : T.Budget c cq m := by
  induction T generalizing n m with
  | ret x => trivial
  | ask q k ih => exact ⟨Nat.le_trans h.1 hnm, fun a => ih a (h.2 a) (by omega)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb) hnm
  | meas I k ih => exact fun o => ih o (h o) hnm
  | qry ov k ih => exact ⟨Nat.le_trans h.1 hnm, ih h.2 (by omega)⟩
theorem Budget.bind {T : QP R Q A α} {f : α → QP R Q A β} {n m : Nat} (h : T.Budget c cq n) (hf : ∀ x, (f x).Budget c cq m) :
    (T.bind f).Budget c cq (n + m) := by
  induction T generalizing n with
  | ret x => exact (hf x).mono (by omega)
  | ask q k ih => have := h.1; exact ⟨by omega, fun a => (ih a (h.2 a)).mono (by omega)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
  | meas I k ih => exact fun o => ih o (h o)
  | qry ov k ih => have := h.1; exact ⟨by omega, (ih h.2).mono (by omega)⟩
theorem Budget.map {T : QP R Q A α} {n : Nat} (h : T.Budget c cq n) (f : α → β) : (T.map f).Budget c cq n :=
  h.bind (m := 0) fun _ => trivial
theorem Budget.ofProg {P : Prog Q A α} {n : Nat} (h : Prog.Budget c P n) : (ofProg P : QP R Q A α).Budget c cq n := by
  induction P generalizing n with
  | ret x => trivial
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem Budget.via {c' : Q' → Nat} {impl : τ → Q → Prog Q' A' (A × τ)} (ov : τ → Table X Y)
    (hi : ∀ t q, Prog.Budget c' (impl t q) (c q)) {T : QP R Q A α} {n : Nat} (h : T.Budget c cq n) (t : τ) :
    (T.via impl ov t).Budget c' cq n := by
  induction T generalizing n t with
  | ret x => trivial
  | ask q k ih =>
    have := h.1
    exact ((Budget.ofProg (hi t q)).bind fun r => ih r.1 (h.2 r.1) r.2).mono (by omega)
  | coin d k ih => exact fun b hb => ih b (h b hb) t
  | meas I k ih => exact fun o => ih o (h o) t
  | qry u k ih => exact ⟨h.1, ih h.2 t⟩
theorem Budget.add {c' : Q → Nat} {cq' : Nat} {T : QP R Q A α} {n m : Nat} (h : T.Budget c cq n) (h' : T.Budget c' cq' m) :
    T.Budget (fun q => c q + c' q) (cq + cq') (n + m) := by
  induction T generalizing n m with
  | ret x => trivial
  | ask q k ih =>
    have a := h.1; have b := h'.1
    exact ⟨by show c q + c' q ≤ n + m; omega,
      fun r => (ih r (h.2 r) (h'.2 r)).mono (by show _ ≤ n + m - (c q + c' q); omega)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb) (h' b hb)
  | meas I k ih => exact fun o => ih o (h o) (h' o)
  | qry ov k ih => have a := h.1; have b := h'.1; exact ⟨by omega, (ih h.2 h'.2).mono (by omega)⟩
theorem Budget.scale {T : QP R Q A α} {n : Nat} (a : Nat) (h : T.Budget c cq n) : T.Budget (fun q => a * c q) (a * cq) (a * n) := by
  induction T generalizing n with
  | ret x => trivial
  | ask q k ih => exact ⟨Nat.mul_le_mul_left _ h.1, fun r => by rw [← Nat.mul_sub]; exact ih r (h.2 r)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
  | meas I k ih => exact fun o => ih o (h o)
  | qry ov k ih => exact ⟨Nat.mul_le_mul_left _ h.1, by rw [← Nat.mul_sub]; exact ih h.2⟩
end QP

section ev
variable [DecidableEq X] {α β : Type} (h : X → Y)
def evK (G : α → R.V → Rat) : QP R X Y α → R.V → Rat
  | .ret x, v => G x v
  | .ask x k, v => evK G (k (h x)) v
  | .coin d k, v => d.E fun b => evK G (k b) v
  | .meas I k, v => lsum I.l fun o => evK G (k o) (R.app (I.M o) v)
  | .qry ov k, v => evK G k (R.orc (over ov h) v)
def pv (g : α → Rat) : Prog X Y α → Rat
  | .ret x => g x
  | .ask x k => pv g (k (h x))
  | .coin d k => d.E fun b => pv g (k b)
theorem ev_evK (g : α → Rat) (T : QP R X Y α) (v : R.V) : ev h g T v = evK h (fun x w => R.nrm w * g x) T v := by
  induction T generalizing v with
  | ret x => rfl
  | ask x k ih => exact ih _ v
  | coin d k ih => exact E_congr _ fun b => ih b v
  | meas I k ih => exact lsum_congr fun o _ => ih o _
  | qry ov k ih => exact ih _
theorem evK_bind (G : β → R.V → Rat) (T : QP R X Y α) (f : α → QP R X Y β) (v : R.V) :
    evK h G (T.bind f) v = evK h (fun x w => evK h G (f x) w) T v := by
  induction T generalizing v with
  | ret x => rfl
  | ask x k ih => exact ih _ v
  | coin d k ih => exact E_congr _ fun b => ih b v
  | meas I k ih => exact lsum_congr fun o _ => ih o _
  | qry ov k ih => exact ih _
theorem evK_ofProg (G : α → R.V → Rat) (P : Prog X Y α) (v : R.V) : evK h G (.ofProg P) v = pv h (fun x => G x v) P := by
  induction P with
  | ret x => rfl
  | ask x k ih => exact ih _
  | coin d k ih => exact E_congr _ ih
theorem evK_mono {G G' : α → R.V → Rat} (hG : ∀ x w, G x w ≤ G' x w) (T : QP R X Y α) (v : R.V) : evK h G T v ≤ evK h G' T v := by
  induction T generalizing v with
  | ret x => exact hG x v
  | ask x k ih => exact ih _ v
  | coin d k ih => exact E_mono _ fun b => ih b v
  | meas I k ih => exact lsum_le fun o _ => ih o _
  | qry ov k ih => exact ih _
theorem evK_add (G G' : α → R.V → Rat) (T : QP R X Y α) (v : R.V) :
    evK h (fun x w => G x w + G' x w) T v = evK h G T v + evK h G' T v := by
  induction T generalizing v with
  | ret x => rfl
  | ask x k ih => exact ih _ v
  | coin d k ih => exact (E_congr _ fun b => ih b v).trans (E_add ..)
  | meas I k ih => exact (lsum_congr fun o _ => ih o _).trans (lsum_add ..)
  | qry ov k ih => exact ih _
theorem pv_mul (c : Rat) (g : α → Rat) (P : Prog X Y α) : pv h (fun x => c * g x) P = c * pv h g P := by
  induction P with
  | ret x => rfl
  | ask x k ih => exact ih _
  | coin d k ih => exact (E_congr _ ih).trans (E_mul_left ..)
theorem pv_bind (g : β → Rat) (P : Prog X Y α) (f : α → Prog X Y β) : pv h g (P.bind f) = pv h (fun x => pv h g (f x)) P := by
  induction P with
  | ret x => rfl
  | ask x k ih => exact ih _
  | coin d k ih => exact E_congr _ ih
theorem pv_mono {g g' : α → Rat} (hg : ∀ x, g x ≤ g' x) (P : Prog X Y α) : pv h g P ≤ pv h g' P := by
  induction P with
  | ret x => exact hg x
  | ask x k ih => exact ih _
  | coin d k ih => exact E_mono _ ih
theorem pv_test {g : α → Rat} (hg : Test g) (P : Prog X Y α) : 0 ≤ pv h g P ∧ pv h g P ≤ 1 := by
  induction P with
  | ret x => exact hg x
  | ask x k ih => exact ih _
  | coin d k ih => exact ⟨E_nonneg _ fun b => (ih b).1, E_le_const _ zero_le_one' fun b _ => (ih b).2⟩
theorem ev_ofProg (g : α → Rat) (P : Prog X Y α) (v : R.V) : ev h g (.ofProg P : QP R X Y α) v = R.nrm v * pv h g P := by
  rw [ev_evK, evK_ofProg, pv_mul]
theorem ev_bind (g : β → Rat) (T : QP R X Y α) (f : α → QP R X Y β) (v : R.V) :
    ev h g (T.bind f) v = evK h (fun x w => ev h g (f x) w) T v := by
  rw [ev_evK, evK_bind]
  exact congrArg (fun G => evK h G T v) (funext fun x => funext fun w => (ev_evK h g (f x) w).symm)
theorem ev_bind_ofProg (g : β → Rat) (T : QP R X Y α) (f : α → Prog X Y β) (v : R.V) :
    ev h g (T.bind fun x => .ofProg (f x)) v = ev h (fun x => pv h g (f x)) T v := by
  rw [ev_bind, ev_evK]
  exact congrArg (fun G => evK h G T v) (funext fun x => funext fun w => ev_ofProg h g (f x) w)
theorem ev_ofProg_bind (g : β → Rat) (P : Prog X Y α) (f : α → QP R X Y β) (v : R.V) :
    ev h g ((QP.ofProg P).bind f) v = pv h (fun x => ev h g (f x) v) P := by
  rw [ev_bind, evK_ofProg]
theorem ev_zero (g : α → Rat) (T : QP R X Y α) : ev h g T (fun _ => 0) = 0 := by
  induction T with
  | ret x => show R.nrm _ * g x = 0; rw [Reg.nrm_zero, Rat.zero_mul]
  | ask x k ih => exact ih _
  | coin d k ih => exact (E_congr _ ih).trans (E_zero _)
  | meas I k ih => exact (lsum_congr fun o _ => by rw [Reg.app_zero]; exact ih o).trans (lsum_zero _)
  | qry ov k ih => exact ih
theorem ev_nonneg {g : α → Rat} (hg : ∀ x, 0 ≤ g x) (T : QP R X Y α) (v : R.V) : 0 ≤ ev h g T v := by
  induction T generalizing v with
  | ret x => exact Rat.mul_nonneg (R.nrm_nonneg v) (hg x)
  | ask x k ih => exact ih _ v
  | coin d k ih => exact E_nonneg _ fun b => ih b v
  | meas I k ih => exact lsum_nonneg fun o _ => ih o _
  | qry ov k ih => exact ih _
theorem ev_le {g : α → Rat} (hg : Test g) (T : QP R X Y α) (v : R.V) : ev h g T v ≤ R.nrm v := by
  induction T generalizing v with
  | ret x =>
    have := Rat.mul_le_mul_of_nonneg_left (hg x).2 (R.nrm_nonneg v)
    rwa [Rat.mul_one] at this
  | ask x k ih => exact ih _ v
  | coin d k ih => exact E_le_const _ (R.nrm_nonneg v) fun b _ => ih b v
  | meas I k ih => exact Rat.le_trans (lsum_le fun o _ => ih o _) (I.le v)
  | qry ov k ih => exact Rat.le_trans (ih _) (le_of_eq' (Reg.nrm_orc _ v))
theorem ev_mono {g g' : α → Rat} (hg : ∀ x, g x ≤ g' x) (T : QP R X Y α) (v : R.V) : ev h g T v ≤ ev h g' T v := by
  rw [ev_evK, ev_evK]
  exact evK_mono h (fun x w => Rat.mul_le_mul_of_nonneg_left (hg x) (R.nrm_nonneg w)) T v
theorem ev_add (g g' : α → Rat) (T : QP R X Y α) (v : R.V) : ev h (fun x => g x + g' x) T v = ev h g T v + ev h g' T v := by
  rw [ev_evK, ev_evK, ev_evK, ← evK_add]
  exact congrArg (fun G => evK h G T v) (funext fun x => funext fun w => Rat.mul_add ..)
theorem ev_near {η : Rat} (hη : 0 < η) {g : α → Rat} (hg : Test g) (T : QP R X Y α) (v w : R.V) :
    ev h g T v ≤ (1 + η) * ev h g T w + (1 + η⁻¹) * R.nrm (fun b => v b - w b) := by
  have i0 := inv_add_nn hη
  induction T generalizing v w with
  | ret x =>
    have a := Rat.mul_le_mul_of_nonneg_right (Reg.nrm_near hη v w) (hg x).1
    have b := Rat.mul_le_mul_of_nonneg_left (hg x).2 (Rat.mul_nonneg i0 (R.nrm_nonneg fun b => v b - w b))
    show R.nrm v * g x ≤ (1 + η) * (R.nrm w * g x) + _
    generalize R.nrm (fun b => v b - w b) = z at *
    generalize 1 + η⁻¹ = y at *
    grind
  | ask x k ih => exact ih _ v w
  | coin d k ih =>
    have a := E_mono d fun b => ih b v w
    rw [E_add, E_mul_left] at a
    have b := E_le_const d (f := fun _ => (1 + η⁻¹) * R.nrm fun b => v b - w b)
      (Rat.mul_nonneg i0 (R.nrm_nonneg fun b => v b - w b)) fun _ _ => Rat.le_refl
    exact Rat.le_trans a (Rat.add_le_add_left.2 b)
  | meas I k ih =>
    have a := lsum_le (u := I.l) fun o _ => ih o (R.app (I.M o) v) (R.app (I.M o) w)
    rw [lsum_add, lsum_mul_left, lsum_mul_left] at a
    exact Rat.le_trans a (Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_left (I.dist v w) i0))
  | qry ov k ih =>
    have a := ih (R.orc (over ov h) v) (R.orc (over ov h) w)
    rw [← Reg.orc_sub, Reg.nrm_orc] at a
    exact a
theorem ev_born (g : α → Rat) (T : QP R X Y α) (v : R.V) : ev h g T v = R.nrm v * pv h g (T.born h v) := by
  induction T generalizing v with
  | ret x => rfl
  | ask x k ih => exact ih _ v
  | coin d k ih => exact (E_congr _ fun b => ih b v).trans (E_mul_left ..)
  | meas I k ih => exact (lsum_congr fun o _ => ih o _).trans (I.E_law v _).symm
  | qry ov k ih => exact (ih _).trans (by rw [Reg.nrm_orc]; rfl)
end ev

end Skel.Q
