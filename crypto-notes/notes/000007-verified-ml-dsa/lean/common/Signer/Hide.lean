import Quant.Hide
import Quant.Tools
/-! One-way to hiding with classical queries and calls in superposition counted apart. -/
namespace MlDsa.Signer.Sd
open Skel Skel.Q Skel.Dist
open Quant Quant.Hd
variable {X Y γ δ : Type} [DecidableEq X] {R : Reg X Y}

namespace Hd
theorem E_unit {α : Type} {d : Dist α} (h : d.mass = 1) (c : Rat) : d.E (fun _ => c) = c := by rw [E_const, h, Rat.one_mul]
theorem pot_add {π t D B N : Rat} (ht : 0 < t) (hB : 0 ≤ B) (n : Nat) : pot π n t D N + B ≤ pot π n t (D + B) N := by
  have n0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have e := Rat.mul_inv_cancel t (Rat.ne_of_gt ht)
  have i := Rat.mul_nonneg n0 (Rat.mul_nonneg (inv_nonneg' (Rat.le_of_lt ht)) hB)
  have k : t * (t⁻¹ * B) = B := by rw [← Rat.mul_assoc, e, Rat.one_mul]
  unfold pot
  generalize t⁻¹ = r at *
  grind
theorem ar_split {x y z a b c p p' q B : Rat} (h1 : x ≤ y + (a * q + b * B)) (h2 : y ≤ a * (z + c * q) + b * p) (h3 : p + B ≤ p')
    (hb : 0 ≤ b) : x ≤ a * (z + (c + 1) * q) + b * p' := by
  have := Rat.mul_le_mul_of_nonneg_left h3 hb
  grind

theorem split_run {S : Dist γ} {u : γ → Table X Y} {η π : Rat} (hη : 0 < η)
    (hπ : ∀ x, S.Pr (fun c => (look (u c) x).isSome) ≤ π) {c s : Nat} {T : QP R X Y Bool}
    (hc : T.Budget (fun _ => 1) 0 c) (hs : T.Budget (fun _ => 0) 1 s) (h : X → Y) (v : γ → R.V) (w : R.V) {t : Rat} (ht : 0 < t) :
    S.E (fun a => ev (over (u a) h) ind T (v a)) ≤ (1 + η) * (S.E (fun _ => ev h ind T w) + c * (π * R.nrm w)) +
      (1 + η⁻¹) * pot π s t (S.E fun a => R.nrm fun b => v a b - w b) (R.nrm w) := by
  have π0 : 0 ≤ π := Rat.le_trans (E_nonneg _ fun _ => ind_nonneg _) (hπ (R.pt R.b0))
  have a0 : 0 ≤ 1 + η := by grind
  have b0 := inv_add_nn hη
  have D0 : ∀ (v : γ → R.V) (w : R.V), 0 ≤ S.E fun c => R.nrm fun b => v c b - w b := fun _ _ => E_nonneg _ fun _ => R.nrm_nonneg _
  have K0 : ∀ (c : Nat) (w : R.V), 0 ≤ (c : Rat) * (π * R.nrm w) := fun c w =>
    Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg π0 (R.nrm_nonneg w))
  induction T generalizing c s v w t with
  | ret x =>
    have a := E_mono S fun a => ev_near (over (u a) h) hη (test_ind id) (QP.ret x) (v a) w
    rw [E_add, E_mul_left, E_mul_left] at a
    refine ar_done a ?_ (le_pot π0 ht (D0 v w) (R.nrm_nonneg w) s) a0 b0
    have := K0 c w
    show S.E (fun _ => R.nrm w * ind x) ≤ S.E (fun _ => R.nrm w * ind x) + _
    grind
  | ask x k ih =>
    obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by have : 1 ≤ c := hc.1; omega⟩
    let bad : γ → Bool := fun a => (look (u a) x).isSome
    let v' : γ → R.V := fun a => if bad a then w else v a
    let Db := S.E fun a => ind (bad a) * R.nrm fun b => v a b - w b
    have e0 : (S.E fun a => R.nrm fun b => v a b - w b) = (S.E fun a => R.nrm fun b => v' a b - w b) + Db := by
      rw [← E_add]
      refine E_congr _ fun a => ?_
      cases e : bad a with
      | true =>
        have : (fun b => v' a b - w b) = fun _ => 0 := funext fun b => by simp only [v', e, if_true]; grind
        rw [this, Reg.nrm_zero, ind_true]; grind
      | false => simp only [v', e, ind_false, Bool.false_eq_true, if_false]; grind
    have m := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right (hπ x) (R.nrm_nonneg w)) a0
    have l : S.E (fun a => ev (over (u a) h) ind (.ask x k) (v a)) ≤ S.E (fun a => ev (over (u a) h) ind (k (h x)) (v' a)) +
        ((1 + η) * (π * R.nrm w) + (1 + η⁻¹) * Db) := by
      refine Rat.le_trans ?_ (Rat.add_le_add_left.2 (Rat.add_le_add_right.2 m))
      rw [Rat.mul_comm (S.Pr _), Dist.Pr, ← E_mul_left, ← E_mul_left, ← E_mul_left, ← E_add, ← E_add]
      refine E_mono _ fun a => ?_
      show ev _ ind (k (over (u a) h x)) (v a) ≤ _ + ((1 + η) * (R.nrm w * ind (bad a)) + (1 + η⁻¹) * (ind (bad a) * _))
      cases e : bad a with
      | true =>
        have a1 := ev_le (over (u a) h) (test_ind id) (k (over (u a) h x)) (v a)
        have a2 := ev_nonneg (over (u a) h) ind_nonneg (k (h x)) (v' a)
        have a3 := Reg.nrm_near hη (v a) w
        rw [ind_true, Rat.mul_one, Rat.one_mul]
        exact Rat.le_trans a1 (Rat.le_trans a3 (by grind))
      | false =>
        have e' : look (u a) x = none := by simpa [bad] using e
        have : over (u a) h x = h x := by unfold over; rw [e']; rfl
        simp only [this, v', e, ind_false, Bool.false_eq_true, if_false, Rat.mul_zero, Rat.zero_mul, Rat.add_zero]
        exact Rat.le_refl
    rw [e0, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]
    exact ar_split l (ih (h x) (c := c) (s := s) (hc.2 _) (hs.2 _) v' w ht)
      (pot_add ht (E_nonneg _ fun _ => Rat.mul_nonneg (ind_nonneg _) (R.nrm_nonneg _)) s) b0
  | coin d k ih =>
    show S.E (fun a => d.E fun b => ev _ ind (k b) (v a)) ≤ (1 + η) * (S.E (fun _ => d.E fun b => ev h ind (k b) w) + _) + _
    rw [E_comm, E_comm S d]
    refine Rat.le_trans (E_mono_supp fun b hb => ih b (hc b hb) (hs b hb) v w ht) ?_
    have p0 := Rat.mul_nonneg b0 (pot_nonneg π0 ht (D0 v w) (R.nrm_nonneg w) s)
    rw [E_add, E_mul_left, E_add]
    have a1 := E_le_const d (f := fun _ => (c : Rat) * (π * R.nrm w)) (K0 c w) fun _ _ => Rat.le_refl
    have a2 := E_le_const d p0 fun _ _ => Rat.le_refl
    exact Rat.le_trans (Rat.add_le_add_left.2 a2)
      (Rat.add_le_add_right.2 (Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_left.2 a1) a0))
  | meas I k ih =>
    show S.E (fun a => lsum I.l fun o => ev _ ind (k o) (R.app (I.M o) (v a))) ≤
      (1 + η) * (S.E (fun _ => lsum I.l fun o => ev h ind (k o) (R.app (I.M o) w)) + _) + _
    rw [E_lsum, E_lsum]
    refine Rat.le_trans (lsum_le fun o _ => ih o (hc o) (hs o) (fun a => R.app (I.M o) (v a)) (R.app (I.M o) w) ht) ?_
    rw [lsum_add, lsum_mul_left, lsum_add, lsum_mul_left, lsum_mul_left, lsum_mul_left]
    have a1 := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left (I.le w) π0) (Rat.natCast_nonneg (a := c))
    have a2 := pot_sum π0 ht s I.l (fun o => S.E fun a => R.nrm fun b => R.app (I.M o) (v a) b - R.app (I.M o) w b)
      (fun o => R.nrm (R.app (I.M o) w)) (D := S.E fun a => R.nrm fun b => v a b - w b)
      (by rw [← E_lsum]; exact E_mono _ fun a => I.dist (v a) w) (I.le w)
    exact Rat.le_trans (Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_left a2 b0))
      (Rat.add_le_add_right.2 (Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_left.2 a1) a0))
  | qry ov k ih =>
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by have : 1 ≤ s := hs.1; omega⟩
    have a := ih (c := c) (s := s) hc.2 hs.2 (fun a => R.orc (over ov (over (u a) h)) (v a)) (R.orc (over ov h) w) (t := t + 1) (by grind)
    rw [Reg.nrm_orc] at a
    exact Rat.le_trans a (Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_left (pot_qry ht s (qry_gap S u hπ ht ov h v w)) b0))
end Hd
open Sd.Hd

/-- c classical queries, s calls in superposition. -/
theorem hide_split {S : Dist γ} {u : γ → Table X Y} {η π : Rat} (hη : 0 < η)
    (hπ : ∀ x, S.Pr (fun c => (look (u c) x).isSome) ≤ π) {c s : Nat} {T : QP R X Y Bool}
    (hc : T.Budget (fun _ => 1) 0 c) (hs : T.Budget (fun _ => 0) 1 s) (h : X → Y) (v : R.V) :
    S.E (fun a => ev (over (u a) h) ind T v) ≤
      (1 + η) * (S.E (fun _ => ev h ind T v) + c * π * R.nrm v) + (1 + η⁻¹) * (4 * s * s * π) * R.nrm v := by
  have π0 : 0 ≤ π := Rat.le_trans (E_nonneg _ fun _ => ind_nonneg _) (hπ (R.pt R.b0))
  have n0 : (0 : Rat) ≤ s := Rat.natCast_nonneg
  refine le_lim (c := (1 + η⁻¹) * (4 * s * π * R.nrm v))
    (Rat.mul_nonneg (inv_add_nn hη) (Rat.mul_nonneg (Rat.mul_nonneg (by grind) π0) (R.nrm_nonneg v))) fun t ht => ?_
  have a := split_run hη hπ hc hs h (fun _ => v) v ht
  have z : (fun b => v b - v b) = fun _ => (0 : Rat) := funext fun b => by grind
  rw [z, Reg.nrm_zero, E_zero] at a
  refine Rat.le_trans a (le_of_eq' ?_)
  unfold pot
  generalize 1 + η⁻¹ = c
  generalize t⁻¹ = r
  grind
/-- T₀ is T d on a table with entries u a d at points that depend on a hidden value a, up to the error bad. -/
theorem hide_val {uY : List Y} (hY : Full uY) {S : Dist γ} {D : Dist δ} (hS : S.mass = 1) (hD : D.mass = 1) {u : γ → δ → Table X Y}
    {η π bad : Rat} (hη : 0 < η) (hπ : ∀ d x, S.Pr (fun a => (look (u a d) x).isSome) ≤ π) {c s : Nat}
    {T₀ : QP R X Y Bool} {T : δ → QP R X Y Bool} (hc : ∀ d, (T d).Budget (fun _ => 1) 0 c) (hs : ∀ d, (T d).Budget (fun _ => 0) 1 s)
    (need : List X) (again : ∀ zs : List X, zs.Nodup → (∀ x ∈ need, x ∈ zs) → (tabs uY R.y0 zs).E (fun h => ev h ind T₀ R.v0) ≤
      D.E (fun d => (tabs uY R.y0 zs).E fun h => S.E fun a => ev (over (u a d) h) ind (T d) R.v0) + bad) :
    val uY [] T₀ ≤ (1 + η) * (D.E (fun d => val uY [] (T d)) + c * π) + (1 + η⁻¹) * (4 * s * s * π) + bad := by
  obtain ⟨z, -, -, zm, c'⟩ := exists_cov hY (QP.coin D T) need
  obtain ⟨zs, hn, hp, hm, c₀⟩ := exists_cov hY T₀ z
  have c₁ : Cov zs (QP.coin D T) := c'.mono hm
  have mμ := tabs_mass hY R.y0 zs
  have e : D.E (fun d => val uY [] (T d)) = D.E fun d => (tabs uY R.y0 zs).E fun h => ev h ind (T d) R.v0 :=
    E_congr_supp fun d hd => val_eq hY hn hp (T d) (c₁ d hd) []
  rw [val_eq hY hn hp T₀ c₀, e]
  refine Rat.le_trans (again zs hn fun x hx => hm x (zm x hx)) (Rat.add_le_add_right.2 ?_)
  refine Rat.le_trans (E_mono _ fun d => E_mono _ fun h => hide_split hη (hπ d) (hc d) (hs d) h R.v0) (le_of_eq' ?_)
  simp only [E_add, E_mul_left, E_unit hS, E_unit hD, E_unit mμ, Reg.nrm_v0, Rat.mul_one]
end MlDsa.Signer.Sd
