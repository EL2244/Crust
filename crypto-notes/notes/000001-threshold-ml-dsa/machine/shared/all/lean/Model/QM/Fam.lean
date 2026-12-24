import Model.QM.Bridge
namespace Skel.Q
open Skel Skel.Dist Skel.Prog
set_option linter.unusedSectionVars false
variable {X Y : Type} [DecidableEq X] {R : Reg X Y}

abbrev Fam (R : Reg X Y) := (X → Y) → R.V
section defs
variable (uY : List Y) (zs : List X)
def Nf (Ψ : Fam R) : Rat := (tabs uY R.y0 zs).E fun h => R.nrm (Ψ h)
def Dx (x : X) (Ψ : Fam R) : Rat :=
  (tabs uY R.y0 zs).E fun h => (unif uY).E fun y => R.nrm fun b => Ψ h b - Ψ (setAt h x y) b
def Df (Ψ : Fam R) : Rat := lsum zs fun x => Dx uY zs x Ψ
end defs
def cut {β : Type} [DecidableEq β] (φ : (X → Y) → β) (o : β) (Ψ : Fam R) : Fam R := fun h => if φ h = o then Ψ h else fun _ => 0

theorem over_set_ne (τ : Table X Y) (h : X → Y) {x z : X} (y : Y) (hz : z ≠ x) : over τ (setAt h x y) z = over τ h z := by
  unfold over; rw [setAt_ne _ _ hz]
theorem over_set (τ : Table X Y) (h : X → Y) {x : X} (y : Y) (hx : look τ x = none) :
    over τ (setAt h x y) = setAt (over τ h) x y := funext fun z => by
  by_cases e : z = x
  · subst e; simp only [over, hx, Option.getD_none, setAt_self]
  · rw [over_set_ne τ h y e, setAt_ne _ _ e]

variable {uY : List Y} {zs : List X}
theorem Nf_nonneg (Ψ : Fam R) : 0 ≤ Nf uY zs Ψ := E_nonneg _ fun _ => R.nrm_nonneg _
theorem Dx_nonneg (x : X) (Ψ : Fam R) : 0 ≤ Dx uY zs x Ψ := E_nonneg _ fun _ => E_nonneg _ fun _ => R.nrm_nonneg _
theorem Df_nonneg (Ψ : Fam R) : 0 ≤ Df uY zs Ψ := lsum_nonneg fun x _ => Dx_nonneg x Ψ
theorem Nf_v0 (hY : Full uY) : Nf uY zs (fun _ => R.v0) = 1 := by
  show (tabs uY R.y0 zs).E (fun _ => R.nrm R.v0) = 1
  rw [E_const, tabs_mass hY, Reg.nrm_v0, Rat.mul_one]
theorem Df_const (v : R.V) : Df uY zs (fun _ => v) = 0 := by
  have e : (fun b => v b - v b) = fun _ => (0 : Rat) := funext fun b => by grind
  have z : ∀ x, Dx uY zs x (fun _ => v) = 0 := fun x => by
    show (tabs uY R.y0 zs).E (fun _ => (unif uY).E fun _ => R.nrm fun b => v b - v b) = 0
    rw [e, Reg.nrm_zero, E_zero, E_zero]
  unfold Df
  rw [lsum_congr (g := fun _ => 0) fun x _ => z x, lsum_zero]

theorem fam_sq (a : Rat) : 0 ≤ a * a := by
  rcases Rat.le_total (a := 0) (b := a) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (a := -a) (b := -a) (by grind) (by grind); grind
theorem fam_diff (a c d : Rat) : (a - c) * (a - c) ≤ d * d + (2 * (a * a) + 2 * (c * c)) := by
  have h1 := fam_sq (a + c); have h2 := fam_sq d; grind
theorem fam_ite_le {ι : Type} [DecidableEq ι] {u : List ι} (hn : u.Nodup) (y : ι) {c : Rat} (hc : 0 ≤ c) :
    lsum u (fun x => if y = x then c else 0) ≤ c := by
  by_cases hy : y ∈ u
  · exact le_of_eq' (lsum_ite_eq hn hy fun _ => c)
  · rw [lsum_congr (g := fun _ => 0) fun x hx => if_neg fun e => hy (by rw [e]; exact hx), lsum_zero]; exact hc
theorem fam_count (hn : zs.Nodup) (l : List X) {c : Rat} (hc : 0 ≤ c) :
    lsum zs (fun x => if x ∈ l then c else 0) ≤ (l.length : Rat) * c := by
  rw [← lsum_const]
  induction l with
  | nil => rw [lsum_congr (g := fun _ => 0) fun x _ => if_neg List.not_mem_nil, lsum_zero]; exact Rat.le_refl
  | cons a l ih =>
    have h1 : lsum zs (fun x => if x ∈ a :: l then c else 0) ≤
        lsum zs (fun x => (if a = x then c else 0) + (if x ∈ l then c else 0)) := lsum_le fun x _ => by
      by_cases e : a = x
      · rw [if_pos (by rw [← e]; exact List.mem_cons_self), if_pos e]
        split <;> grind
      · by_cases m : x ∈ l
        · rw [if_pos (List.mem_cons_of_mem _ m), if_neg e, if_pos m]; grind
        · rw [if_neg (fun h => (List.mem_cons.1 h).elim (fun h => e h.symm) m), if_neg e, if_neg m]; grind
    rw [lsum_add] at h1
    have h2 := fam_ite_le hn a hc
    rw [lsum_cons]
    grind
theorem two_sides (hY : Full uY) (y0 : Y) (hn : zs.Nodup) {x : X} (hx : x ∈ zs) (F : (X → Y) → Rat) :
    ((tabs uY y0 zs).E fun h => (unif uY).E fun y => 2 * F h + 2 * F (setAt h x y)) = 4 * (tabs uY y0 zs).E F := by
  have ne : uY ≠ [] := fun e => by have := hY.all y0; rw [e] at this; cases this
  have a := tabs_resample hY y0 hn hx F
  have b : ∀ h, (unif uY).E (fun y => 2 * F h + 2 * F (setAt h x y)) =
      2 * F h + 2 * (unif uY).E (fun y => F (setAt h x y)) := fun h => by
    rw [E_add, E_const, mass_unif ne, Rat.one_mul, E_mul_left]
  refine (E_congr _ b).trans ?_
  rw [E_add, E_mul_left, E_mul_left, ← a]
  show 2 * (tabs uY y0 zs).E F + 2 * (tabs uY y0 zs).E F = _
  grind
theorem sum_Dx {β : Type} (l : List β) (Φ : β → Fam R) (x : X) : lsum l (fun o => Dx uY zs x (Φ o)) =
    (tabs uY R.y0 zs).E fun h => (unif uY).E fun y => lsum l fun o => R.nrm fun b => Φ o h b - Φ o (setAt h x y) b :=
  (E_lsum _ l fun o h => (unif uY).E fun y => R.nrm fun b => Φ o h b - Φ o (setAt h x y) b).symm.trans
    (E_congr _ fun h => (E_lsum _ l fun o y => R.nrm fun b => Φ o h b - Φ o (setAt h x y) b).symm)

def msk (x : X) (v : R.V) : R.V := fun b => if R.pt b = x then v b else 0
theorem nrm_msk_orc (x : X) (t : X → Y) (v : R.V) : R.nrm (msk x (R.orc t v)) = R.nrm (msk x v) := by
  have e : msk x (R.orc t v) = R.orc t (msk x v) := funext fun b => by simp only [msk, Reg.orc, R.pt_act]
  rw [e, Reg.nrm_orc]
theorem sum_msk (hn : zs.Nodup) (v : R.V) : lsum zs (fun x => R.nrm (msk x v)) ≤ R.nrm v := by
  unfold Reg.nrm
  rw [lsum_comm]
  refine lsum_le fun b _ => Rat.le_trans (le_of_eq' (lsum_congr fun x _ => ?_)) (fam_ite_le hn (R.pt b) (fam_sq (v b)))
  unfold msk
  split
  · rfl
  · exact Rat.mul_zero 0
theorem orc_diff {t t' : X → Y} {x : X} (h : ∀ z, z ≠ x → t' z = t z) (v w : R.V) :
    R.nrm (fun b => R.orc t v b - R.orc t' w b) ≤
      R.nrm (fun b => v b - w b) + (2 * R.nrm (msk x v) + 2 * R.nrm (msk x w)) := by
  rw [← Reg.nrm_orc t fun b => v b - w b, ← nrm_msk_orc x t v, ← nrm_msk_orc x t' w]
  unfold Reg.nrm
  rw [← lsum_mul_left, ← lsum_mul_left, ← lsum_add, ← lsum_add]
  refine lsum_le fun b _ => ?_
  by_cases e : R.pt b = x
  · simp only [msk, if_pos e]
    exact fam_diff _ _ _
  · simp only [msk, if_neg e, Reg.orc, h _ e]
    grind

theorem Nf_qry (tb : (X → Y) → X → Y) (Ψ : Fam R) : Nf uY zs (fun h => R.orc (tb h) (Ψ h)) = Nf uY zs Ψ :=
  E_congr _ fun _ => Reg.nrm_orc _ _
theorem Df_qry (hY : Full uY) (hn : zs.Nodup) {tb : (X → Y) → X → Y} (loc : ∀ h x y z, z ≠ x → tb (setAt h x y) z = tb h z)
    (Ψ : Fam R) : Df uY zs (fun h => R.orc (tb h) (Ψ h)) ≤ Df uY zs Ψ + 4 * Nf uY zs Ψ := by
  have one : ∀ x ∈ zs, Dx uY zs x (fun h => R.orc (tb h) (Ψ h)) ≤
      Dx uY zs x Ψ + 4 * (tabs uY R.y0 zs).E fun h => R.nrm (msk x (Ψ h)) := fun x hx => by
    rw [← two_sides hY R.y0 hn hx]
    unfold Dx
    rw [← E_add]
    refine E_mono _ fun h => ?_
    rw [← E_add]
    exact E_mono _ fun y => orc_diff (loc h x y) _ _
  refine Rat.le_trans (lsum_le one) ?_
  rw [lsum_add, lsum_mul_left, ← E_lsum]
  exact Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_left (E_mono _ fun h => sum_msk hn (Ψ h)) (by decide))
theorem Nf_meas {β : Type} (I : Ins R β) (Ψ : Fam R) : lsum I.l (fun o => Nf uY zs fun h => R.app (I.M o) (Ψ h)) ≤ Nf uY zs Ψ :=
  Rat.le_trans (le_of_eq' (E_lsum _ I.l fun o h => R.nrm (R.app (I.M o) (Ψ h))).symm) (E_mono _ fun h => I.le (Ψ h))
theorem Df_meas {β : Type} (I : Ins R β) (Ψ : Fam R) : lsum I.l (fun o => Df uY zs fun h => R.app (I.M o) (Ψ h)) ≤ Df uY zs Ψ := by
  unfold Df
  rw [lsum_comm]
  refine lsum_le fun x _ => ?_
  rw [sum_Dx]
  refine E_mono _ fun h => E_mono _ fun y => ?_
  refine Rat.le_trans (le_of_eq' (lsum_congr fun o _ => ?_)) (I.le fun b => Ψ h b - Ψ (setAt h x y) b)
  rw [Reg.app_sub]

theorem nrm_cut {β : Type} [DecidableEq β] (φ : (X → Y) → β) (o : β) (Ψ : Fam R) (h : X → Y) :
    R.nrm (cut φ o Ψ h) = if φ h = o then R.nrm (Ψ h) else 0 := by
  unfold cut
  split
  · rfl
  · exact Reg.nrm_zero
theorem sum_cut {β : Type} [DecidableEq β] {lβ : List β} (hβ : lβ.Nodup) (φ : (X → Y) → β) (Ψ : Fam R) (h : X → Y) :
    lsum lβ (fun o => R.nrm (cut φ o Ψ h)) ≤ R.nrm (Ψ h) :=
  Rat.le_trans (le_of_eq' (lsum_congr fun o _ => nrm_cut φ o Ψ h)) (fam_ite_le hβ (φ h) (R.nrm_nonneg _))

section split
variable {β : Type} [DecidableEq β] {lβ : List β} (hβ : lβ.Nodup) (φ : (X → Y) → β)
include hβ
theorem Nf_cut (Ψ : Fam R) : lsum lβ (fun o => Nf uY zs (cut φ o Ψ)) ≤ Nf uY zs Ψ :=
  Rat.le_trans (le_of_eq' (E_lsum _ lβ fun o h => R.nrm (cut φ o Ψ h)).symm) (E_mono _ fun h => sum_cut hβ φ Ψ h)
theorem Df_cut (hY : Full uY) (hn : zs.Nodup) (l : List X) (dep : ∀ h x y, x ∉ l → φ (setAt h x y) = φ h) (Ψ : Fam R) :
    lsum lβ (fun o => Df uY zs (cut φ o Ψ)) ≤ Df uY zs Ψ + 4 * (l.length : Rat) * Nf uY zs Ψ := by
  have n0 : 0 ≤ 4 * Nf uY zs Ψ := Rat.mul_nonneg (by decide) (Nf_nonneg Ψ)
  have one : ∀ x ∈ zs, lsum lβ (fun o => Dx uY zs x (cut φ o Ψ)) ≤
      Dx uY zs x Ψ + (if x ∈ l then 4 * Nf uY zs Ψ else 0) := fun x hx => by
    rw [sum_Dx]
    by_cases m : x ∈ l
    · have a : ((tabs uY R.y0 zs).E fun h => (unif uY).E fun y =>
            lsum lβ fun o => R.nrm fun b => cut φ o Ψ h b - cut φ o Ψ (setAt h x y) b) ≤ 4 * Nf uY zs Ψ := by
        unfold Nf
        rw [← two_sides hY R.y0 hn hx]
        refine E_mono _ fun h => E_mono _ fun y => ?_
        refine Rat.le_trans (lsum_le fun o _ => Reg.nrm_sub_le (cut φ o Ψ h) (cut φ o Ψ (setAt h x y))) ?_
        rw [lsum_add, lsum_mul_left, lsum_mul_left]
        have b1 := sum_cut hβ φ Ψ h
        have b2 := sum_cut hβ φ Ψ (setAt h x y)
        grind
      have d0 := Dx_nonneg (uY := uY) (zs := zs) x Ψ
      rw [if_pos m]
      grind
    · rw [if_neg m, Rat.add_zero]
      refine E_mono _ fun h => E_mono _ fun y => ?_
      refine Rat.le_trans (le_of_eq' (lsum_congr fun o _ => ?_))
        (fam_ite_le hβ (φ h) (R.nrm_nonneg fun b => Ψ h b - Ψ (setAt h x y) b))
      unfold cut
      rw [dep h x y m]
      split
      · rfl
      · have e : (fun _ : R.B => (0 : Rat) - 0) = fun _ => 0 := funext fun _ => by grind
        exact (congrArg R.nrm e).trans Reg.nrm_zero
  unfold Df
  rw [lsum_comm]
  refine Rat.le_trans (lsum_le one) ?_
  rw [lsum_add]
  have c := fam_count hn l n0
  exact Rat.add_le_add_left.2 (Rat.le_trans c (le_of_eq' (by grind)))
theorem E_cut (all : ∀ h, φ h ∈ lβ) (d : Dist (X → Y)) (F : β → (X → Y) → R.V → Rat) (F0 : ∀ o h, F o h (fun _ => 0) = 0)
    (Ψ : Fam R) : d.E (fun h => F (φ h) h (Ψ h)) = lsum lβ fun o => d.E fun h => F o h (cut φ o Ψ h) := by
  refine Eq.trans (E_congr _ fun h => ?_) (E_lsum d lβ fun o h => F o h (cut φ o Ψ h))
  refine (lsum_ite_eq hβ (all h) fun o => F o h (Ψ h)).symm.trans (lsum_congr fun o _ => ?_)
  unfold cut
  split
  · rfl
  · exact (F0 o h).symm
end split

end Skel.Q
