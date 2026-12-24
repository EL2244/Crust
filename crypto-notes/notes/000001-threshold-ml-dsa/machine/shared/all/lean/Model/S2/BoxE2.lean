import Model.S2.BoxD
import Model.S2.BoxE1
namespace Skel.Q.ES
open Skel Skel.Dist Skel.Q Classical
set_option linter.unusedSectionVars false
variable {X Y : Type} [DecidableEq X] [DecidableEq Y] {uY : List Y} {zs : List X} {R : Reg X Y} {Ψ : Fam R}
theorem news_pos {x : X} {l : List X} {p : X → Prop} (h : p x) : news (x :: l) p = x :: news l fun z => p z ∧ z ≠ x := if_pos h
theorem news_neg {x : X} {l : List X} {p : X → Prop} (h : ¬ p x) : news (x :: l) p = news l p := if_neg h
theorem cut_ne (hY : Full uY) {x z : X} (h : z ≠ x) : lsum uY (fun b => Dx uY zs z (cut (fun g => g x) b Ψ)) ≤ Dx uY zs z Ψ := by
  rw [sum_Dx]
  refine E_mono _ fun g => E_mono _ fun y => ?_
  refine Rat.le_trans (le_of_eq' (lsum_congr fun o _ => ?_))
    (fam_ite_le hY.nodup (g x) (R.nrm_nonneg fun b => Ψ g b - Ψ (setAt g z y) b))
  unfold cut
  simp only [setAt_ne g y (Ne.symm h)]
  split
  · rfl
  · have e0 : (fun _ : R.B => (0 : Rat) - 0) = fun _ => 0 := funext fun _ => by grind
    exact (congrArg R.nrm e0).trans Reg.nrm_zero
end Skel.Q.ES

namespace E2E.S2.Bx.E
open MM Fields Classical Skel Skel.Dist Skel.Q Skel.Q.ES E2E E2E.RO E2E.SB E2E.S2 E2E.S2.Bx
set_option linter.unusedSectionVars false
variable {K : Kem1} {R : OReg K} {zs : List (Call K)} {Ψ : Fam R}

theorem lazyAll_PS (l : List (Call K)) (t : Tab K) (F : (Call K → Big) → Rat) (g : Call K → Big) :
    (lazyAll l t).E (fun t' => F (Q.over t' g)) = PS (univ Big) (news l fun z => look t z = none) (fun g' => F (Q.over t g')) g := by
  induction l generalizing t F with
  | nil => exact E_pure _ _
  | cons x l ih =>
    unfold lazyAll
    rw [E_bind]
    cases e : look t x with
    | some b => rw [E_lazy_some e, news_neg (p := fun z => look t z = none) (by rw [e]; exact nofun)]; exact ih t F
    | none =>
      rw [E_lazy_none e, news_pos (p := fun z => look t z = none) e]
      have d : ∀ y : Big, (fun z => look ((x, y) :: t) z = none) = fun z => look t z = none ∧ z ≠ x := fun y => funext fun z => propext (by
        rw [SB.look_cons]
        by_cases c : x = z
        · rw [if_pos c]; exact ⟨nofun, fun a => absurd c.symm a.2⟩
        · rw [if_neg c]; exact ⟨fun a => ⟨a, fun z' => c z'.symm⟩, fun a => a.1⟩)
      refine Eq.trans (E_congr _ fun y => (ih ((x, y) :: t) F).trans ?_)
        (((PS_E _ (unif (univ Big)) (fun y g' => F (Q.over t (setAt g' x y))) g).symm).trans
          (congrFun (PS_comm _ x fun g' => F (Q.over t g')) g))
      rw [d y]
      exact congrArg (fun f => PS (univ Big) _ f g) (funext fun g' => by rw [over_cons, over_set t g' y e])
theorem Wf_lazyAll (hn : zs.Nodup) {e : Rat} (he : 0 < e) (G : QP R (Call K) Big Bool) (Ψ : Fam R) (l : List (Call K)) (t : Tab K)
    (hz : ∀ x ∈ l, look t x = none → x ∈ zs) : Wf (univ Big) zs G Ψ t ≤ (1 + e) * (lazyAll l t).E (fun t' => Wf (univ Big) zs G Ψ t') +
      (1 + e⁻¹) * Skel.lsum zs fun x => if x ∈ l ∧ look t x = none then Dx (univ Big) zs x Ψ else 0 := by
  have hS : ∀ x ∈ news l fun z => look t z = none, x ∈ zs := fun x hx => hz x (news_mem hx).1 (news_mem hx).2
  have a : (lazyAll l t).E (fun t' => Wf (univ Big) zs G Ψ t') = (tabs (univ Big) R.y0 zs).E fun g =>
      PS (univ Big) (news l fun z => look t z = none) (fun g' => ev (Q.over t g) ind G (Ψ g')) g := by
    unfold Wf
    rw [E_comm]
    refine Eq.trans (E_congr _ fun g => lazyAll_PS l t (fun h => ev h ind G (Ψ g)) g) ?_
    exact swap_PS full_big hn hS fun u v => ev (Q.over t v) ind G (Ψ u)
  have b := Rat.le_trans (Rat.le_trans (es_fam full_big hn hS Ψ) (news_sum hn (fun x => Dx_nonneg x Ψ) l _ hz))
    (le_of_eq' (lsum_congr (g := fun x => if x ∈ l ∧ look t x = none then Dx (univ Big) zs x Ψ else 0) fun x _ => by
      by_cases c : x ∈ l ∧ look t x = none
      · rw [if_pos c, if_pos c]
      · rw [if_neg c, if_neg c]))
  have i0 : 0 ≤ 1 + e⁻¹ := Rat.add_nonneg zero_le_one' (inv_nonneg' (Rat.le_of_lt he))
  refine Rat.le_trans ?_ (Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_left b i0))
  rw [a, ← E_mul_left, ← E_mul_left, ← E_add]
  refine E_mono _ fun g => ?_
  have c := PS_lin full_big R.y0 (news l fun z => look t z = none) 0 (1 + e) (1 + e⁻¹) (fun g' => ev (Q.over t g) ind G (Ψ g'))
    (fun g' => R.nrm fun b => Ψ g b - Ψ g' b) g
  have k := PS_lin full_big R.y0 (news l fun z => look t z = none) (ev (Q.over t g) ind G (Ψ g)) 0 0 (fun _ => 0) (fun _ => 0) g
  have m := PS_mono (uY := univ Big) (news l fun z => look t z = none)
    (f := fun _ => ev (Q.over t g) ind G (Ψ g) + (0 * 0 + 0 * 0))
    (h := fun g' => 0 + ((1 + e) * ev (Q.over t g) ind G (Ψ g') + (1 + e⁻¹) * R.nrm fun b => Ψ g b - Ψ g' b))
    (fun g' => by
      have := ev_near (Q.over t g) he (test_ind id) G (Ψ g) (Ψ g')
      simp only [Rat.zero_mul, Rat.add_zero, Rat.zero_add]; exact this) g
  rw [c, k] at m
  simp only [Rat.zero_mul, Rat.add_zero, Rat.zero_add] at m
  exact m
theorem Dx_meas {β : Type} (I : Ins R β) (x : Call K) :
    Skel.lsum I.l (fun o => Dx (univ Big) zs x fun g => R.app (I.M o) (Ψ g)) ≤ Dx (univ Big) zs x Ψ := by
  rw [sum_Dx]
  refine E_mono _ fun h => E_mono _ fun y => ?_
  refine Rat.le_trans (le_of_eq' (lsum_congr fun o _ => ?_)) (I.le fun b => Ψ h b - Ψ (setAt h x y) b)
  rw [Reg.app_sub]
theorem Dx_cut_ne {x z : Call K} (h : z ≠ x) :
    Skel.lsum (univ Big) (fun b => Dx (univ Big) zs z (cut (fun g => g x) b Ψ)) ≤ Dx (univ Big) zs z Ψ := cut_ne full_big h
theorem cut_self (hn : zs.Nodup) {x : Call K} (hx : x ∈ zs) :
    Skel.lsum (univ Big) (fun b => Dx (univ Big) zs x (cut (fun g => g x) b Ψ)) ≤ 4 * Nf (univ Big) zs Ψ := by
  rw [sum_Dx]
  unfold Nf
  rw [← two_sides full_big R.y0 hn hx]
  refine E_mono _ fun h => E_mono _ fun y => ?_
  refine Rat.le_trans (lsum_le fun o _ => Reg.nrm_sub_le (cut (fun g => g x) o Ψ h) (cut (fun g => g x) o Ψ (setAt h x y))) ?_
  rw [lsum_add, lsum_mul_left, lsum_mul_left]
  have b1 := sum_cut full_big.nodup (fun g => g x) Ψ h
  have b2 := sum_cut full_big.nodup (fun g => g x) Ψ (setAt h x y)
  exact add_le' (Rat.mul_le_mul_of_nonneg_left b1 (by decide)) (Rat.mul_le_mul_of_nonneg_left b2 (by decide))
theorem Dx_cut_self (hn : zs.Nodup) {x : Call K} (hx : x ∈ zs) :
    Skel.lsum (univ Big) (fun b => Dx (univ Big) zs x (cut (fun g => g x) b Ψ)) ≤ Dx (univ Big) zs x Ψ + 4 * Nf (univ Big) zs Ψ :=
  Rat.le_trans (cut_self hn hx) (Rat.le_trans (le_of_eq' (Rat.zero_add _).symm) (Rat.add_le_add_right.2 (Dx_nonneg x Ψ)))
theorem Dx_qry (hn : zs.Nodup) (u t : Tab K) {x : Call K} (hx : x ∈ zs) :
    Dx (univ Big) zs x (fun g => R.orc (Q.over u (Q.over t g)) (Ψ g)) ≤
      Dx (univ Big) zs x Ψ + 4 * (tabs (univ Big) R.y0 zs).E fun g => R.nrm (msk x (Ψ g)) := by
  have loc : ∀ (h : Call K → Big) y z, z ≠ x → Q.over u (Q.over t (setAt h x y)) z = Q.over u (Q.over t h) z := fun h y z hz => by
    have := over_set_ne t h y hz
    unfold Q.over at this ⊢
    rw [this]
  rw [← two_sides full_big R.y0 hn hx]
  unfold Dx
  rw [← E_add]
  refine E_mono _ fun h => ?_
  rw [← E_add]
  exact E_mono _ fun y => orc_diff (loc h y) _ _
theorem pt_mem (b : R.B) : R.pt b ∈ R.pts := List.mem_map.2 ⟨b, R.all b, rfl⟩
theorem msk_out {x : Call K} (hx : x ∉ R.pts) (v : R.V) : R.nrm (msk x v) = 0 := by
  have e : msk x v = fun _ => 0 := funext fun b => if_neg fun (c : R.pt b = x) => hx (c ▸ pt_mem b)
  rw [e]; exact Reg.nrm_zero
theorem Dx_const (x : Call K) (v : R.V) : Dx (univ Big) zs x (fun _ => v) = 0 := by
  have e : (fun b => v b - v b) = fun _ => (0 : Rat) := funext fun b => by grind
  show (tabs (univ Big) R.y0 zs).E (fun _ => (unif (univ Big)).E fun _ => R.nrm fun b => v b - v b) = 0
  rw [e, Reg.nrm_zero, E_zero, E_zero]
theorem Dn_read (hn : zs.Nodup) (t : Tab K) (x : Call K) :
    Skel.lsum (univ Big) (fun b => Dn (univ Big) zs t (cut (fun g => g x) b Ψ)) ≤ Dn (univ Big) zs t Ψ + 4 * Nf (univ Big) zs Ψ := by
  have n0 : 0 ≤ 4 * Nf (univ Big) zs Ψ := Rat.mul_nonneg (by decide) (Nf_nonneg Ψ)
  unfold Dn
  rw [lsum_comm]
  refine Rat.le_trans (lsum_le (g := fun z => (if look t z = none then Dx (univ Big) zs z Ψ else 0) +
    if x = z then 4 * Nf (univ Big) zs Ψ else 0) fun z hz => ?_) ?_
  · by_cases a : look t z = none
    · simp only [if_pos a]
      by_cases c : x = z
      · subst c; rw [if_pos rfl]; exact Dx_cut_self hn hz
      · rw [if_neg c, Rat.add_zero]; exact Dx_cut_ne (Ne.symm c)
    · simp only [if_neg a]
      rw [lsum_zero, Rat.zero_add]
      split
      · exact n0
      · exact Rat.le_refl
  · rw [lsum_add]
    exact Rat.add_le_add_left.2 (fam_ite_le hn x n0)
theorem Dn_qry' (hn : zs.Nodup) (u t t' : Tab K) :
    Dn (univ Big) zs t (fun g => R.orc (Q.over u (Q.over t' g)) (Ψ g)) ≤ Dn (univ Big) zs t Ψ + 4 * Nf (univ Big) zs Ψ := by
  unfold Dn
  refine Rat.le_trans (lsum_le (g := fun x => (if look t x = none then Dx (univ Big) zs x Ψ else 0) +
    4 * (tabs (univ Big) R.y0 zs).E fun h => R.nrm (msk x (Ψ h))) fun x hx => ?_) ?_
  · by_cases a : look t x = none
    · simp only [if_pos a]; exact Dx_qry hn u t' hx
    · simp only [if_neg a]
      rw [Rat.zero_add]
      exact Rat.mul_nonneg (by decide) (E_nonneg _ fun _ => R.nrm_nonneg _)
  · rw [lsum_add, lsum_mul_left, ← E_lsum]
    exact Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_left (E_mono _ fun h => sum_msk hn (Ψ h)) (by decide))

end E2E.S2.Bx.E
