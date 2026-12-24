import Model.QM.Fam
namespace Skel.Q
open Skel Skel.Dist Skel.Prog
set_option linter.unusedSectionVars false
variable {X Y : Type} [DecidableEq X] [DecidableEq Y] {R : Reg X Y} {uY : List Y} {zs : List X}

def Wf (uY : List Y) (zs : List X) (G : QP R X Y Bool) (Ψ : Fam R) (t : Table X Y) : Rat :=
  (tabs uY R.y0 zs).E fun g => ev (over t g) ind G (Ψ g)
def Dn (uY : List Y) (zs : List X) (t : Table X Y) (Ψ : Fam R) : Rat :=
  lsum zs fun x => if look t x = none then Dx uY zs x Ψ else 0

theorem Wf_nonneg (G : QP R X Y Bool) (Ψ : Fam R) (t : Table X Y) : 0 ≤ Wf uY zs G Ψ t :=
  E_nonneg _ fun _ => ev_nonneg _ ind_nonneg _ _
theorem Wf_le (G : QP R X Y Bool) (Ψ : Fam R) (t : Table X Y) : Wf uY zs G Ψ t ≤ Nf uY zs Ψ :=
  E_mono _ fun _ => ev_le _ (test_ind id) _ _
theorem Wf_congr (G : QP R X Y Bool) (Ψ : Fam R) {t t' : Table X Y} (h : ∀ x, look t x = look t' x) : Wf uY zs G Ψ t = Wf uY zs G Ψ t' := by
  have e : ∀ g : X → Y, over t g = over t' g := fun g => funext fun x => by unfold over; rw [h x]
  unfold Wf
  exact E_congr _ fun g => by rw [e g]
theorem Dn_nonneg (t : Table X Y) (Ψ : Fam R) : 0 ≤ Dn uY zs t Ψ :=
  lsum_nonneg fun x _ => by
    split
    · exact Dx_nonneg x Ψ
    · exact Rat.le_refl
theorem Dn_const (t : Table X Y) (v : R.V) : Dn uY zs t (fun _ => v) = 0 := by
  have e : (fun b => v b - v b) = fun _ => (0 : Rat) := funext fun b => by grind
  have z : ∀ x, Dx uY zs x (fun _ => v) = 0 := fun x => by
    show (tabs uY R.y0 zs).E (fun _ => (unif uY).E fun _ => R.nrm fun b => v b - v b) = 0
    rw [e, Reg.nrm_zero, E_zero, E_zero]
  unfold Dn
  rw [lsum_congr (g := fun _ => 0) fun x _ => by rw [z x, ite_self], lsum_zero]
theorem Dn_mono {t t' : Table X Y} (h : ∀ x, look t x ≠ none → look t' x ≠ none) (Ψ : Fam R) : Dn uY zs t' Ψ ≤ Dn uY zs t Ψ :=
  lsum_le fun x _ => by
    by_cases a : look t' x = none
    · rw [if_pos a, if_pos (Classical.byContradiction fun b => h x b a)]; exact Rat.le_refl
    · rw [if_neg a]
      split
      · exact Dx_nonneg x Ψ
      · exact Rat.le_refl
theorem Dn_meas {β : Type} (I : Ins R β) (t : Table X Y) (Ψ : Fam R) :
    lsum I.l (fun o => Dn uY zs t fun g => R.app (I.M o) (Ψ g)) ≤ Dn uY zs t Ψ := by
  unfold Dn
  rw [lsum_comm]
  refine lsum_le fun x _ => ?_
  by_cases a : look t x = none
  · simp only [if_pos a]
    rw [sum_Dx]
    refine E_mono _ fun h => E_mono _ fun y => ?_
    refine Rat.le_trans (le_of_eq' (lsum_congr fun o _ => ?_)) (I.le fun b => Ψ h b - Ψ (setAt h x y) b)
    rw [Reg.app_sub]
  · simp only [if_neg a]
    exact le_of_eq' (lsum_zero _)
theorem Dn_cut (hY : Full uY) (hn : zs.Nodup) (t : Table X Y) (x : X) (Ψ : Fam R) :
    lsum uY (fun b => Dn uY zs ((x, b) :: t) (cut (fun g => g x) b Ψ)) ≤ Dn uY zs t Ψ := by
  have _ := hn
  unfold Dn
  rw [lsum_comm]
  refine lsum_le fun z _ => ?_
  have lk : ∀ b, look ((x, b) :: t) z = if x = z then some b else look t z := fun _ => rfl
  by_cases e : x = z
  · rw [lsum_congr (g := fun _ => 0) fun b _ => if_neg (by rw [lk, if_pos e]; exact fun h => nomatch h), lsum_zero]
    split
    · exact Dx_nonneg z Ψ
    · exact Rat.le_refl
  · by_cases a : look t z = none
    · rw [lsum_congr (g := fun b => Dx uY zs z (cut (fun g => g x) b Ψ)) fun b _ => if_pos (by rw [lk, if_neg e]; exact a),
        if_pos a, sum_Dx]
      refine E_mono _ fun h => E_mono _ fun y => ?_
      refine Rat.le_trans (le_of_eq' (lsum_congr fun o _ => ?_))
        (fam_ite_le hY.nodup (h x) (R.nrm_nonneg fun b => Ψ h b - Ψ (setAt h z y) b))
      unfold cut
      simp only [setAt_ne h y e]
      split
      · rfl
      · have e0 : (fun _ : R.B => (0 : Rat) - 0) = fun _ => 0 := funext fun _ => by grind
        exact (congrArg R.nrm e0).trans Reg.nrm_zero
    · rw [lsum_congr (g := fun _ => 0) fun b _ => if_neg (by rw [lk, if_neg e]; exact a), lsum_zero, if_neg a]
      exact Rat.le_refl
theorem Wf_cut (hY : Full uY) (G : QP R X Y Bool) (Ψ : Fam R) {t : Table X Y} {x : X} (hx : look t x = none) :
    Wf uY zs G Ψ t = lsum uY fun b => Wf uY zs G (cut (fun g => g x) b Ψ) ((x, b) :: t) := by
  have e : ∀ g : X → Y, over ((x, g x) :: t) g = over t g := fun g => funext fun z => by
    rw [over_cons]
    by_cases c : z = x
    · subst c; rw [setAt_self]; unfold over; rw [hx]; rfl
    · rw [setAt_ne _ _ c]
  unfold Wf
  rw [← E_cut hY.nodup (fun g : X → Y => g x) (fun g => hY.all _) _ (fun o g v => ev (over ((x, o) :: t) g) ind G v)
    (fun _ _ => ev_zero _ _ _) Ψ]
  exact E_congr _ fun g => by rw [e g]
theorem Wf_fresh (hY : Full uY) (hn : zs.Nodup) {e : Rat} (he : 0 < e) (G : QP R X Y Bool) (Ψ : Fam R) {t : Table X Y} {x : X}
    (hz : x ∈ zs) (hx : look t x = none) :
    Wf uY zs G Ψ t ≤ (1 + e) * (unif uY).E (fun b => Wf uY zs G Ψ ((x, b) :: t)) + (1 + e⁻¹) * Dx uY zs x Ψ := by
  have ne : uY ≠ [] := fun c => by have := hY.all R.y0; rw [c] at this; cases this
  have a : (unif uY).E (fun b => Wf uY zs G Ψ ((x, b) :: t)) =
      (tabs uY R.y0 zs).E fun g => (unif uY).E fun b => ev (over t g) ind G (Ψ (setAt g x b)) := by
    unfold Wf
    rw [E_comm, ← tabs_swap hY R.y0 hn hz fun g g' => ev (over t g') ind G (Ψ g)]
    exact E_congr _ fun g => E_congr _ fun b => by rw [over_cons, over_set t g b hx]
  rw [a]
  unfold Wf Dx
  rw [← E_mul_left, ← E_mul_left, ← E_add]
  refine E_mono _ fun g => ?_
  rw [← E_mul_left, ← E_mul_left, ← E_add]
  refine Rat.le_trans (le_of_eq' ?_) (E_mono _ fun b => ev_near (over t g) he (test_ind id) G (Ψ g) (Ψ (setAt g x b)))
  rw [E_const, mass_unif ne, Rat.one_mul]; rfl
theorem orc_other (p : X → Prop) [DecidablePred p] {T T' : X → Y} (h : ∀ z, p z → T z = T' z) (v : R.V) :
    R.nrm (fun b => R.orc T v b - R.orc T' v b) ≤ 4 * lsum R.uB fun b => (if p (R.pt b) then 0 else 1) * (v b * v b) := by
  have m : R.nrm (fun b => if p (R.pt b) then 0 else v b) = lsum R.uB fun b => (if p (R.pt b) then 0 else 1) * (v b * v b) :=
    lsum_congr fun b _ => by split <;> grind
  have a := Reg.nrm_orc T fun b => if p (R.pt b) then 0 else v b
  have a' := Reg.nrm_orc T' fun b => if p (R.pt b) then 0 else v b
  have k : R.nrm (fun b => R.orc T v b - R.orc T' v b) ≤ 2 * R.nrm (R.orc T fun b => if p (R.pt b) then 0 else v b) +
      2 * R.nrm (R.orc T' fun b => if p (R.pt b) then 0 else v b) := by
    unfold Reg.nrm
    rw [← lsum_mul_left, ← lsum_mul_left, ← lsum_add]
    refine lsum_le fun b _ => ?_
    simp only [Reg.orc, R.pt_act]
    by_cases c : p (R.pt b)
    · rw [if_pos c, if_pos c, h _ c]; grind
    · rw [if_neg c, if_neg c]
      have := fam_diff (v (R.act (T (R.pt b)) b)) (v (R.act (T' (R.pt b)) b)) 0
      grind
  rw [a, a', m] at k
  grind
theorem Wf_qry {e : Rat} (he : 0 < e) (G : QP R X Y Bool) (Ψ : Fam R) (u t t' : Table X Y) :
    Wf uY zs (.qry u G) Ψ t ≤ (1 + e) * Wf uY zs G (fun g => R.orc (over u (over t' g)) (Ψ g)) t +
      (1 + e⁻¹) * (4 * (tabs uY R.y0 zs).E fun g => lsum R.uB fun b =>
        (if look t (R.pt b) = look t' (R.pt b) then 0 else 1) * (Ψ g b * Ψ g b)) := by
  unfold Wf
  rw [← E_mul_left, ← E_mul_left, ← E_mul_left, ← E_add]
  refine E_mono _ fun g => ?_
  refine Rat.le_trans (ev_near (over t g) he (test_ind id) G (R.orc (over u (over t g)) (Ψ g)) (R.orc (over u (over t' g)) (Ψ g))) ?_
  refine Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_left ?_ (Rat.add_nonneg zero_le_one' (inv_nonneg' (Rat.le_of_lt he))))
  exact orc_other (fun z => look t z = look t' z) (fun z c => by unfold over; rw [c]) (Ψ g)
theorem Wf_meas {β : Type} (I : Ins R β) (k : β → QP R X Y Bool) (Ψ : Fam R) (t : Table X Y) :
    Wf uY zs (.meas I k) Ψ t = lsum I.l fun o => Wf uY zs (k o) (fun g => R.app (I.M o) (Ψ g)) t :=
  E_lsum _ I.l fun o g => ev (over t g) ind (k o) (R.app (I.M o) (Ψ g))
theorem Wf_coin {β : Type} (d : Dist β) (k : β → QP R X Y Bool) (Ψ : Fam R) (t : Table X Y) :
    Wf uY zs (.coin d k) Ψ t = d.E fun b => Wf uY zs (k b) Ψ t :=
  E_comm _ d fun g b => ev (over t g) ind (k b) (Ψ g)
theorem Wf_ret (x : Bool) (Ψ : Fam R) (t : Table X Y) : Wf uY zs (.ret x) Ψ t = Nf uY zs Ψ * ind x :=
  E_mul_right _ (ind x) fun g => R.nrm (Ψ g)

end Skel.Q
