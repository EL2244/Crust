import SelfTarget.RareA
/-! A walk stays in the band with small chance. -/
namespace Threshold.Target.Wk
open Skel Skel.Dist Classical
variable {V : Type} (band : V → Bool)

/-- The next w + 1 points lie in the band. -/
def stay (π : V → V) : Nat → V → Bool
  | 0, x => band (π x)
  | w + 1, x => band (π x) && stay π w (π x)
variable {band}
theorem stay_set {F : V → V} {l : List V} {x v : V} (hx : x ∉ l) (hF : ∀ y ∈ l, band (F y) = true → F y ∈ l) (w : Nat) {y : V}
    (hy : y ∈ l) : stay band (setAt F x v) w y = stay band F w y := by
  induction w generalizing y with
  | zero => simp only [stay, setAt_ne F v fun e : y = x => hx (e ▸ hy)]
  | succ w ih =>
    simp only [stay, setAt_ne F v fun e : y = x => hx (e ▸ hy)]
    cases z : band (F y)
    · rfl
    · rw [ih (hF y hy z)]
theorem lsum_ind (u : List V) : lsum u (fun v => ind (band v)) = (u.countP band : Nat) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [lsum_cons, ih, List.countP_cons]
    cases band a
    · simp
    · simp only [ind_true, if_true, Rat.natCast_add]; exact Rat.add_comm ..
theorem unif_band {u : List V} {β : Rat} (h0 : 0 < u.length) (h : ((u.countP band : Nat) : Rat) ≤ β * u.length) :
    (unif u).E (fun v => ind (band v)) ≤ β := by
  have p : (0 : Rat) < u.length := Rat.natCast_pos.2 h0
  rw [E_unif, lsum_ind]
  have a := Rat.mul_le_mul_of_nonneg_left h (inv_nonneg' (Rat.le_of_lt p))
  rwa [Rat.mul_comm β, ← Rat.mul_assoc, Rat.inv_mul_cancel _ (Ne.symm (Rat.ne_of_lt p)), Rat.one_mul] at a
theorem beta_nonneg {B m : Nat} {β : Rat} (hm : 0 < m) (h : (B : Rat) ≤ β * m) : 0 ≤ β := by
  have p : (0 : Rat) < m := Rat.natCast_pos.2 hm
  have q : (0 : Rat) ≤ B := Rat.natCast_nonneg
  refine Rat.not_lt.1 fun n => ?_
  have := Rat.mul_lt_mul_of_pos_right n p
  grind
theorem tail (v₀ : V) {B : Nat} {β : Rat} (w : Nat) {l u : List V} {x : V} (hl : l.Nodup) (hu : u.Nodup) (hx : x ∈ l)
    (h1 : band x = true → x ∉ u) (h2 : ∀ v ∈ u, band v = true → v ∈ l) (hw : w < u.length) (hB : u.countP band ≤ B)
    (hβ : (B : Rat) ≤ β * (u.length - w : Nat)) : (inj v₀ l u).E (fun π => ind (stay band π w x)) ≤ β ^ (w + 1) := by
  have b0 : 0 ≤ β := beta_nonneg (by omega) hβ
  have hb : (unif u).E (fun v => ind (band v)) ≤ β := unif_band (by omega) (Rat.le_trans (Rat.natCast_le_natCast.2 hB)
    (Rat.le_trans hβ (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2 (Nat.sub_le ..)) b0)))
  induction w generalizing l u x with
  | zero =>
    rw [inj_pull v₀ hx hu, Nat.zero_add, Rat.pow_one]
    refine Rat.le_trans (E_mono _ fun v => ?_) hb
    exact E_le_const _ (ind_nonneg _) fun F _ => by simp only [stay, setAt_self]; exact Rat.le_refl
  | succ w ih =>
    rw [inj_pull v₀ hx hu, Rat.pow_succ β (w + 1), Rat.mul_comm]
    refine Rat.le_trans (E_mono_supp (g := fun v => ind (band v) * β ^ (w + 1)) fun v hv => ?_)
      (by rw [E_mul_right]; exact Rat.mul_le_mul_of_nonneg_right hb (Rat.pow_nonneg b0))
    have vu := supp_unif hv
    cases z : band v
    · exact E_le_const _ (by rw [ind_false, Rat.zero_mul]; exact Rat.le_refl) fun F _ => by
        simp only [stay, setAt_self, z, Bool.false_and, ind_false, Rat.zero_mul]; exact Rat.le_refl
    · have k : ∀ y ∈ u, band y = true → y ∈ l.erase x := fun y hy by_ =>
        (List.mem_erase_of_ne fun e : y = x => h1 (e ▸ by_) (e ▸ hy)).2 (h2 y hy by_)
      have len : (u.erase v).length = u.length - 1 := List.length_erase_of_mem vu
      have e : (u.erase v).length - w = u.length - (w + 1) := by omega
      have cB : (u.erase v).countP band ≤ B := Nat.le_trans (List.erase_sublist.countP_le) hB
      have c := ih (hl.erase x) (hu.erase v) (k v vu z) (fun _ => hu.not_mem_erase) (fun y hy => k y (List.mem_of_mem_erase hy))
        (by omega) cB (e ▸ hβ) (unif_band (by omega) (Rat.le_trans (Rat.natCast_le_natCast.2 cB) (Rat.le_trans (e ▸ hβ)
          (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2 (Nat.sub_le ..)) b0))))
      rw [ind_true, Rat.one_mul]
      refine Rat.le_trans (le_of_eq' (E_congr_supp fun F hF => ?_)) c
      have s := (inj_supp v₀ (hl.erase x) (hu.erase v) hF).1
      simp only [stay, setAt_self, z, Bool.true_and]
      rw [stay_set hl.not_mem_erase (fun y hy by_ => k _ (List.mem_of_mem_erase (s y hy)) by_) w (k v vu z)]
end Threshold.Target.Wk
