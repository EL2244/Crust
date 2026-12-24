import Quant.Q.Fam
/-! New values on a list of points: the law of the table stays, and a family of states moves little. -/
namespace MlDsa.Quant
open Skel Skel.Q Skel.Dist
variable {X Y : Type} [DecidableEq X] {R : Reg X Y} {uY : List Y} {zs : List X}

/-- The values of h at the points of a list are drawn again. -/
def again (uY : List Y) : List X → (X → Y) → Dist (X → Y)
  | [], h => .pure h
  | x :: l, h => (again uY l h).bind fun g => (unif uY).map (setAt g x)

theorem again_cons (x : X) (l : List X) (h : X → Y) (G : (X → Y) → Rat) :
    (again uY (x :: l) h).E G = (again uY l h).E fun g => (unif uY).E fun y => G (setAt g x y) := by
  simp only [again, E_bind, E_map]
theorem over_set_some {τ : Table X Y} {x : X} {y₀ : Y} (e : look τ x = some y₀) (h : X → Y) (y : Y) :
    over τ (setAt h x y) = over τ h := funext fun z => by
  by_cases c : z = x
  · subst c; simp only [over, e, Option.getD_some]
  · exact over_set_ne τ h y c
theorem fill_again (hY : Full uY) (y0 : Y) (l : List X) (τ : Table X Y) (h : X → Y) (G : (X → Y) → Rat) :
    (fill uY l τ).E (fun u => G (over u h)) = (again uY l h).E fun g => G (over τ g) := by
  induction l generalizing τ with
  | nil => simp only [fill, again, E_pure]
  | cons x l ih =>
    rw [again_cons]
    simp only [fill, E_bind]
    cases e : look τ x with
    | some y₀ =>
      rw [E_lazy_some e, ih]
      exact E_congr _ fun g => by simp only [over_set_some e]; rw [Br.unif_const hY y0]
    | none =>
      rw [E_lazy_none e, E_comm (again uY l h)]
      exact E_congr _ fun y => (ih _).trans (E_congr _ fun g => by rw [Br.over_set e])
theorem tabs_again (hY : Full uY) (y0 : Y) (hn : zs.Nodup) {l : List X} (hl : ∀ x ∈ l, x ∈ zs) (G : (X → Y) → Rat) :
    ((tabs uY y0 zs).E fun h => (again uY l h).E G) = (tabs uY y0 zs).E G := by
  induction l generalizing G with
  | nil => simp only [again, E_pure]
  | cons x l ih =>
    simp only [again_cons]
    rw [ih fun z hz => hl z (List.mem_cons_of_mem _ hz)]
    exact (tabs_resample hY y0 hn (hl x List.mem_cons_self) G).symm
theorem again_absorb (hY : Full uY) (y0 : Y) {x : X} {l : List X} (hx : x ∈ l) (h : X → Y) (G : (X → Y) → Rat) :
    ((again uY l h).E fun g => (unif uY).E fun y => G (setAt g x y)) = (again uY l h).E G := by
  induction l generalizing G with
  | nil => cases hx
  | cons z l ih =>
    rw [again_cons, again_cons]
    by_cases e : x = z
    · subst e
      exact E_congr _ fun g => by simp only [setAt_setAt]; rw [Br.unif_const hY y0]
    · rw [← ih ((List.mem_cons.1 hx).resolve_left e) fun g => (unif uY).E fun y => G (setAt g z y)]
      refine E_congr _ fun g => ?_
      rw [E_comm]
      exact E_congr _ fun y => E_congr _ fun y' => by rw [setAt_comm g e]

/-- How far the family moves. -/
def Dl (uY : List Y) (zs l : List X) (Ψ : Fam R) : Rat :=
  (tabs uY R.y0 zs).E fun h => (again uY l h).E fun g => R.nrm fun b => Ψ h b - Ψ g b
def Ds (uY : List Y) (zs l : List X) (Ψ : Fam R) : Rat := lsum zs fun z => if z ∈ l then Dx uY zs z Ψ else 0
theorem Ds_nonneg (l : List X) (Ψ : Fam R) : 0 ≤ Ds uY zs l Ψ := lsum_nonneg fun z _ => by
  split
  · exact Dx_nonneg z Ψ
  · exact Rat.le_refl
theorem Ds_new (hn : zs.Nodup) {x : X} {l : List X} (hx : x ∈ zs) (hl : x ∉ l) (Ψ : Fam R) :
    Ds uY zs (x :: l) Ψ = Ds uY zs l Ψ + Dx uY zs x Ψ := by
  unfold Ds
  rw [← lsum_ite_eq hn hx fun z => Dx uY zs z Ψ, ← lsum_add]
  refine lsum_congr fun z _ => ?_
  by_cases e : x = z
  · subst e; rw [if_pos List.mem_cons_self, if_neg hl, if_pos rfl, Rat.zero_add]
  · rw [if_neg e, Rat.add_zero]
    by_cases m : z ∈ l
    · rw [if_pos m, if_pos (List.mem_cons_of_mem _ m)]
    · rw [if_neg m, if_neg fun a => (List.mem_cons.1 a).elim (fun a => e a.symm) m]
theorem Ds_old {x : X} {l : List X} (hl : x ∈ l) (Ψ : Fam R) : Ds uY zs (x :: l) Ψ = Ds uY zs l Ψ :=
  lsum_congr fun z _ => by
    by_cases m : z ∈ l
    · rw [if_pos m, if_pos (List.mem_cons_of_mem _ m)]
    · rw [if_neg m, if_neg fun a => (List.mem_cons.1 a).elim (fun (a : z = x) => m (by rw [a]; exact hl)) m]
theorem Dl_step (hY : Full uY) (hn : zs.Nodup) {x : X} {l : List X} (hl : ∀ x ∈ l, x ∈ zs) {t : Rat} (ht : 0 < t) (Ψ : Fam R) :
    Dl uY zs (x :: l) Ψ ≤ (1 + t) * Dl uY zs l Ψ + (1 + t⁻¹) * Dx uY zs x Ψ := by
  unfold Dl Dx
  rw [← tabs_again hY R.y0 hn hl fun g => (unif uY).E fun y => R.nrm fun b => Ψ g b - Ψ (setAt g x y) b,
    ← E_mul_left, ← E_mul_left, ← E_add]
  refine E_mono _ fun h => ?_
  rw [again_cons, ← E_mul_left, ← E_mul_left, ← E_add]
  refine E_mono _ fun g => ?_
  rw [← Br.unif_const hY R.y0 ((1 + t) * _), ← E_mul_left, ← E_add]
  refine E_mono _ fun y => ?_
  have a := Reg.nrm_near ht (fun b => Ψ h b - Ψ (setAt g x y) b) fun b => Ψ h b - Ψ g b
  have e : (fun b => (Ψ h b - Ψ (setAt g x y) b) - (Ψ h b - Ψ g b)) = fun b => Ψ g b - Ψ (setAt g x y) b :=
    funext fun b => by grind
  rwa [e] at a
theorem ar_len {d d' k s x : Rat} (hk : 0 < k) (hs : 0 ≤ s) (h : d ≤ (1 + k⁻¹) * d' + (1 + k⁻¹⁻¹) * x) (h' : d' ≤ k * s) :
    d ≤ (k + 1) * (s + x) := by
  have _ := hs
  have e : k⁻¹ * k = 1 := Rat.inv_mul_cancel _ (by grind)
  have a := Rat.mul_le_mul_of_nonneg_left h' (inv_add_nn hk)
  rw [Rat.inv_inv] at h
  generalize k⁻¹ = i at *
  have : (1 + i) * (k * s) = (k + 1) * s := by grind
  grind
theorem Dl_le (hY : Full uY) (hn : zs.Nodup) {l : List X} (hl : ∀ x ∈ l, x ∈ zs) (Ψ : Fam R) :
    Dl uY zs l Ψ ≤ (l.length : Rat) * Ds uY zs l Ψ := by
  induction l with
  | nil =>
    have e : ∀ h, (fun b => Ψ h b - Ψ h b) = fun _ => (0 : Rat) := fun h => funext fun b => by grind
    simp only [Dl, again, E_pure, e, Reg.nrm_zero, E_zero]
    exact Rat.mul_nonneg Rat.natCast_nonneg (Ds_nonneg _ Ψ)
  | cons x l ih =>
    have hl' : ∀ z ∈ l, z ∈ zs := fun z hz => hl z (List.mem_cons_of_mem _ hz)
    have ih := ih hl'
    have s0 := Ds_nonneg (uY := uY) (zs := zs) l Ψ
    have c : (((x :: l).length : Nat) : Rat) = (l.length : Rat) + 1 := by
      rw [List.length_cons, Rat.natCast_add]; rfl
    rw [c]
    by_cases m : x ∈ l
    · have e : Dl uY zs (x :: l) Ψ = Dl uY zs l Ψ := E_congr _ fun h => by
        rw [again_cons]; exact again_absorb hY R.y0 m h fun g => R.nrm fun b => Ψ h b - Ψ g b
      rw [e, Ds_old m]
      grind
    · rw [Ds_new hn (hl x List.mem_cons_self) m]
      cases l with
      | nil =>
        have e : Dl uY zs [x] Ψ = Dx uY zs x Ψ := E_congr _ fun h => by rw [again_cons]; exact E_pure ..
        have z : ((([] : List X).length : Nat) : Rat) = 0 := rfl
        rw [e, z]
        grind
      | cons z l =>
        have k : (0 : Rat) < ((z :: l).length : Nat) := Rat.natCast_pos.2 (Nat.succ_pos _)
        exact ar_len k s0 (Dl_step hY hn hl' (Rat.inv_pos.2 k) Ψ) ih

/-- The payoff of K before and after new values on the list l. -/
theorem resample_list (hY : Full uY) (hn : zs.Nodup) {l : List X} (hl : ∀ x ∈ l, x ∈ zs) {η : Rat} (hη : 0 < η)
    (K : QP R X Y Bool) (Ψ : Fam R) : ((tabs uY R.y0 zs).E fun h => ev h ind K (Ψ h)) ≤
      (1 + η) * ((tabs uY R.y0 zs).E fun h => (fill uY l []).E fun u => ev (over u h) ind K (Ψ h)) +
        (1 + η⁻¹) * ((l.length : Rat) * Ds uY zs l Ψ) := by
  refine Rat.le_trans ?_ (Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_left (Dl_le hY hn hl Ψ) (inv_add_nn hη)))
  unfold Dl
  rw [← tabs_again hY R.y0 hn hl, ← E_mul_left, ← E_mul_left, ← E_add]
  refine E_mono _ fun h => ?_
  rw [fill_again hY R.y0 l [] h fun g => ev g ind K (Ψ h), ← E_mul_left, ← E_mul_left, ← E_add]
  refine E_mono _ fun g => ?_
  have a := ev_near g hη (test_ind id) K (Ψ g) (Ψ h)
  rwa [Reg.nrm_sub_comm] at a
theorem Ds_mean {γ : Type} (S : Dist γ) (pts : γ → List X) {π : Rat} (hp : ∀ x, S.Pr (fun c => decide (x ∈ pts c)) ≤ π)
    (Ψ : Fam R) : S.E (fun c => Ds uY zs (pts c) Ψ) ≤ π * Df uY zs Ψ := by
  unfold Ds Df
  rw [E_lsum, ← lsum_mul_left]
  refine lsum_le fun z _ => ?_
  refine Rat.le_trans (le_of_eq' ?_) (Rat.mul_le_mul_of_nonneg_right (hp z) (Dx_nonneg z Ψ))
  unfold Dist.Pr
  rw [← E_mul_right]
  refine E_congr _ fun c => ?_
  dsimp only
  by_cases m : z ∈ pts c
  · rw [if_pos m, decide_eq_true m, ind_true, Rat.one_mul]
  · rw [if_neg m, decide_eq_false m, ind_false, Rat.zero_mul]
end MlDsa.Quant
