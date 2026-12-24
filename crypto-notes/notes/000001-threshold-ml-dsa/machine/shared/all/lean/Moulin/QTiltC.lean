import Moulin.QTiltB
/-! An algorithm cannot tell two coins at a small angle apart. -/
namespace Threshold.Moulin.Tilt
open Skel Skel.Dist Skel.Q
variable {X Z : Type} [DecidableEq X] [DecidableEq Z] {R : Reg X Z} {uZ : List Z} {zs : List X} {co si η : Rat}

theorem ev_smul {α : Type} (h : X → Z) (g : α → Rat) (a : Rat) (T : QP R X Z α) (v : R.V) :
    ev h g T (fun b => a * v b) = a * a * ev h g T v := by
  induction T generalizing v with
  | ret x => show R.nrm _ * g x = a * a * (R.nrm v * g x); rw [Reg.nrm_smul, Rat.mul_assoc]
  | ask x k ih => exact ih _ v
  | coin d k ih => exact (E_congr _ fun b => ih b v).trans (E_mul_left ..)
  | meas I k ih => exact (lsum_congr fun o _ => by rw [Reg.app_smul]; exact ih o _).trans (lsum_mul_left ..)
  | qry ov k ih => exact ih (R.orc (over ov h) v)
def Vf (zs : List X) (p : X → Z × Z) (T : QP R X Z Bool) (φ : Fam R) : Rat := (coins zs).E fun c => ev (tb p c) ind T (φ c)
theorem Vf_ask (hZ : Full uZ) (p : X → Z × Z) (x : X) (k : Z → QP R X Z Bool) (φ : Fam R) :
    Vf zs p (.ask x k) φ = lsum uZ fun y => Vf zs p (k y) (part (fun c => tb p c x) y φ) := by
  refine Eq.trans (E_congr _ fun c => ?_) (E_lsum _ uZ fun y c => ev (tb p c) ind (k y) (part (fun c => tb p c x) y φ c))
  refine (lsum_ite_eq hZ.nodup (hZ.all (tb p c x)) fun y => ev (tb p c) ind (k y) (φ c)).symm.trans (lsum_congr fun y _ => ?_)
  unfold part
  split
  · rfl
  · exact (ev_zero ..).symm

theorem run (hZ : Full uZ) (h : co * co + si * si = 1) (hn : zs.Nodup) (hp : ∀ x ∈ R.pts, x ∈ zs) (hη : 0 < η) (p : X → Z × Z)
    (T : QP R X Z Bool) : ∀ (n : Nat) (φ ψ : Fam R) (t : Rat), Cov zs T → T.Budget (fun _ => 1) 1 n → 0 < t →
    Vf zs p T φ ≤ (1 + η) * Vf zs p T ψ + (1 + η⁻¹) * pot (si * si) n t (Df co si zs φ ψ) (Nf zs φ) := by
  have π0 := sq_nn si
  have a0 : 0 ≤ 1 + η := by grind
  have b0 := inv_add_nn hη
  have D0 : ∀ φ ψ : Fam R, 0 ≤ Df co si zs φ ψ := fun _ _ => Nf_nonneg _
  induction T with
  | ret x =>
    intro n φ ψ t _ _ ht
    have a := Nf_near (zs := zs) hη (turned co si zs φ) ψ
    rw [Nf_turned h hn] at a
    have b := Rat.mul_le_mul_of_nonneg_left (le_pot π0 ht (D0 φ ψ) (Nf_nonneg (zs := zs) φ) n) b0
    have c := Rat.mul_nonneg b0 (pot_nonneg π0 ht (D0 φ ψ) (Nf_nonneg (zs := zs) φ) n)
    have e : ∀ χ : Fam R, Vf zs p (.ret x) χ = Nf zs χ * ind x := fun χ => E_mul_right ..
    rw [e, e]
    cases x
    · rw [ind_false, Rat.mul_zero, Rat.mul_zero, Rat.mul_zero, Rat.zero_add]; exact c
    · rw [ind_true, Rat.mul_one, Rat.mul_one]; exact Rat.le_trans a (Rat.add_le_add_left.2 b)
  | ask x k ih =>
    intro n φ ψ t hc hb ht
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have : 1 ≤ n := hb.1; omega⟩
    have t1 : 0 < t + 1 := by grind
    rw [Vf_ask hZ, Vf_ask hZ]
    refine Rat.le_trans (lsum_le fun y _ => ih y m _ (part (fun c => tb p c x) y ψ) (t + 1) (hc.2 y) (hb.2 y) t1) ?_
    rw [lsum_add, lsum_mul_left, lsum_mul_left]
    exact Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_left (Rat.le_trans
      (pot_sum π0 t1 m uZ _ _ Rat.le_refl (le_of_eq' (Nf_part hZ (fun c => tb p c x) φ))) (pot_qry ht m (Df_ask hZ h hn hc.1 ht p φ ψ))) b0)
  | coin d k ih =>
    intro n φ ψ t hc hb ht
    have e : ∀ χ : Fam R, Vf zs p (.coin d k) χ = d.E fun b => Vf zs p (k b) χ := fun χ => E_comm ..
    rw [e, e]
    refine Rat.le_trans (E_mono_supp fun b hs => ih b n φ ψ t (hc b hs) (hb b hs) ht) ?_
    rw [E_add, E_mul_left]
    exact Rat.add_le_add_left.2 (E_le_const d (Rat.mul_nonneg b0 (pot_nonneg π0 ht (D0 φ ψ) (Nf_nonneg φ) n)) fun _ _ => Rat.le_refl)
  | meas I k ih =>
    intro n φ ψ t hc hb ht
    have e : ∀ χ : Fam R, Vf zs p (.meas I k) χ = lsum I.l fun o => Vf zs p (k o) fun c => R.app (I.M o) (χ c) := fun χ =>
      E_lsum _ I.l fun o c => ev (tb p c) ind (k o) (R.app (I.M o) (χ c))
    rw [e, e]
    refine Rat.le_trans (lsum_le fun o ho => ih o n _ (fun c => R.app (I.M o) (ψ c)) t (hc o ho) (hb o) ht) ?_
    rw [lsum_add, lsum_mul_left, lsum_mul_left]
    exact Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_left (pot_sum π0 ht n I.l _ _ (Df_meas I φ ψ) (Nf_meas I φ)) b0)
  | qry ov k ih =>
    intro n φ ψ t hc hb ht
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have : 1 ≤ n := hb.1; omega⟩
    have a := ih m (fun c => R.orc (over ov (tb p c)) (φ c)) (fun c => R.orc (over ov (tb p c)) (ψ c)) (t + 1) hc hb.2 (by grind)
    rw [Nf_orc] at a
    exact Rat.le_trans a (Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_left (pot_qry ht m (Df_qry h hn hp ht p ov φ ψ)) b0))

theorem tilted_unit (h : co * co + si * si = 1) {α : Bool → Rat} (hα : α false * α false + α true * α true = 1) :
    tilted co si α false * tilted co si α false + tilted co si α true * tilted co si α true = 1 := by
  simp only [tilted, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, if_true]
  generalize α false = a at *
  generalize α true = b at *
  have e : (co * a + -si * b) * (co * a + -si * b) + (co * b + si * a) * (co * b + si * a) = (co * co + si * si) * (a * a + b * b) := by grind
  rw [e, h, hα, Rat.one_mul]
/-- The coins with amplitudes α against the coins turned by the angle. -/
theorem coins_le (hZ : Full uZ) (h : co * co + si * si = 1) (hn : zs.Nodup) (hp : ∀ x ∈ R.pts, x ∈ zs) (hη : 0 < η) (p : X → Z × Z)
    {α : Bool → Rat} (hα : α false * α false + α true * α true = 1) (T : QP R X Z Bool) (c : Cov zs T) {n : Nat}
    (hT : T.Budget (fun _ => 1) 1 n) :
    ((prodF (fun _ => coin α hα) (fun _ => false) zs).E fun c => ev (tb p c) ind T R.v0) ≤
      (1 + η) * ((prodF (fun _ => coin (tilted co si α) (tilted_unit h hα)) (fun _ => false) zs).E fun c => ev (tb p c) ind T R.v0) +
        (1 + η⁻¹) * (4 * n * n * (si * si)) := by
  have k0 : (0 : Rat) < 2⁻¹ ^ zs.length := Rat.pow_pos (by decide +kernel)
  have v : ∀ (β : Bool → Rat) hβ, Vf zs p T (fun c b => amp β zs c * R.v0 b) =
      2⁻¹ ^ zs.length * (prodF (fun _ => coin β hβ) (fun _ => false) zs).E fun c => ev (tb p c) ind T R.v0 := fun β hβ =>
    (E_congr _ fun c => ev_smul ..).trans (coins_amp β hβ hn _)
  have N : Nf zs (fun c b => amp α zs c * R.v0 b) = 2⁻¹ ^ zs.length := by
    have m : ((prodF (fun _ : X => coin α hα) (fun _ => false) zs).E fun _ => 1) = 1 :=
      prodF_mass _ (fun _ => (E_coin α hα fun _ => 1).trans (by rw [Rat.mul_one, Rat.mul_one, hα])) zs
    refine Eq.trans (E_congr _ fun c => ?_) ((coins_amp α hα hn fun _ => 1).trans (by rw [m, Rat.mul_one]))
    rw [Reg.nrm_smul, Reg.nrm_v0]
  have D : Df co si zs (fun c b => amp α zs c * R.v0 b) (fun c b => amp (tilted co si α) zs c * R.v0 b) = 0 := by
    have e : (fun c b => turned co si zs (fun c b => amp α zs c * R.v0 b) c b - amp (tilted co si α) zs c * R.v0 b) =
        fun _ _ => (0 : Rat) := funext fun c => funext fun b => by
      have : (fun c => amp α zs c * R.v0 b) = fun c => R.v0 b * amp α zs c := funext fun c => Rat.mul_comm ..
      unfold turned
      rw [this, turn_smul, turn_amp α hn]
      grind
    unfold Df
    rw [e]
    exact (E_congr _ fun _ => Reg.nrm_zero).trans (E_zero _)
  have n0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  refine le_lim (c := (1 + η⁻¹) * (4 * n * (si * si)))
    (Rat.mul_nonneg (inv_add_nn hη) (Rat.mul_nonneg (by grind) (sq_nn si))) fun t ht => ?_
  have a := run hZ h hn hp hη p T n (fun c b => amp α zs c * R.v0 b) (fun c b => amp (tilted co si α) zs c * R.v0 b) t c hT ht
  rw [v α hα, v _ (tilted_unit h hα), N, D] at a
  refine Rat.le_of_mul_le_mul_left (Rat.le_trans a (le_of_eq' ?_)) k0
  unfold pot
  generalize 1 + η⁻¹ = y
  generalize t⁻¹ = r
  grind
end Threshold.Moulin.Tilt
