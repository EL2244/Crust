import Quant.Q.Fam
/-! Tools for one-way to hiding: the potential and one query. -/
namespace MlDsa.Quant.Hd
open Skel Skel.Dist Skel.Q
variable {X Y γ : Type} [DecidableEq X] {R : Reg X Y}

def pot (π : Rat) (n : Nat) (t D N : Rat) : Rat := (n + t) * (t⁻¹ * D + 4 * n * π * N)
variable {π t D N : Rat}
theorem pot_mono (hπ : 0 ≤ π) (ht : 0 < t) (hD : 0 ≤ D) (hN : 0 ≤ N) {n m : Nat} (h : n ≤ m) : pot π n t D N ≤ pot π m t D N := by
  have a : (n : Rat) ≤ m := Rat.natCast_le_natCast.2 h
  have n0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have p := Rat.mul_nonneg hπ hN
  have i := Rat.mul_nonneg (inv_nonneg' (Rat.le_of_lt ht)) hD
  have b := Rat.mul_le_mul_of_nonneg_right a p
  have c := Rat.mul_nonneg n0 p
  unfold pot
  exact mul_le_mul' (by grind) (by grind) (by grind) (by grind)
theorem pot_nonneg (hπ : 0 ≤ π) (ht : 0 < t) (hD : 0 ≤ D) (hN : 0 ≤ N) (n : Nat) : 0 ≤ pot π n t D N := by
  have n0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have c := Rat.mul_nonneg n0 (Rat.mul_nonneg hπ hN)
  have i := Rat.mul_nonneg (inv_nonneg' (Rat.le_of_lt ht)) hD
  exact Rat.mul_nonneg (by grind) (by grind)
theorem le_pot (hπ : 0 ≤ π) (ht : 0 < t) (hD : 0 ≤ D) (hN : 0 ≤ N) (n : Nat) : D ≤ pot π n t D N := by
  refine Rat.le_trans (le_of_eq' ?_) (pot_mono hπ ht hD hN (Nat.zero_le n))
  have e := Rat.mul_inv_cancel t (Rat.ne_of_gt ht)
  unfold pot
  rw [show ((0 : Nat) : Rat) = 0 from rfl]
  grind
theorem pot_sum {β : Type} (hπ : 0 ≤ π) (ht : 0 < t) (n : Nat) (l : List β) (d m : β → Rat) (h1 : lsum l d ≤ D) (h2 : lsum l m ≤ N) :
    lsum l (fun o => pot π n t (d o) (m o)) ≤ pot π n t D N := by
  have n0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  unfold pot
  rw [lsum_mul_left, lsum_add, lsum_mul_left, lsum_mul_left]
  have a := Rat.mul_le_mul_of_nonneg_left h1 (inv_nonneg' (Rat.le_of_lt ht))
  have b := Rat.mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * (n : Rat) * π from Rat.mul_nonneg (by grind) hπ)
  exact Rat.mul_le_mul_of_nonneg_left (by grind) (by grind)
theorem pot_qry (ht : 0 < t) {D' : Rat} (n : Nat) (h : D' ≤ (1 + t) * (4 * (π * N)) + (1 + t⁻¹) * D) :
    pot π n (t + 1) D' N ≤ pot π (n + 1) t D N := by
  have n0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have e := Rat.mul_inv_cancel t (Rat.ne_of_gt ht)
  have t1 : 0 < t + 1 := by grind
  have e1 := Rat.inv_mul_cancel (t + 1) (Rat.ne_of_gt t1)
  have a := Rat.mul_le_mul_of_nonneg_left h (inv_nonneg' (Rat.le_of_lt t1))
  have b : (t + 1)⁻¹ * ((1 + t) * (4 * (π * N)) + (1 + t⁻¹) * D) = 4 * (π * N) + t⁻¹ * D := by
    have : 1 + t⁻¹ = (t + 1) * t⁻¹ := by grind
    rw [this]
    generalize (t + 1)⁻¹ = s at *
    generalize t⁻¹ = r at *
    have : s * ((1 + t) * (4 * (π * N)) + (t + 1) * r * D) = (s * (t + 1)) * (4 * (π * N) + r * D) := by grind
    rw [this, e1, Rat.one_mul]
  rw [b] at a
  unfold pot
  rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, show (n : Rat) + (t + 1) = n + 1 + t by grind]
  exact Rat.mul_le_mul_of_nonneg_left (by grind) (by grind)
theorem pot_ask (hπ : 0 ≤ π) (ht : 0 < t) (hN : 0 ≤ N) {c Dg Db : Rat} (hc : 1 ≤ c) (hg : 0 ≤ Dg) (hb : 0 ≤ Db) (n : Nat) :
    c * pot π n t Dg N + ((1 + t) * (π * N) + (1 + t⁻¹) * Db) ≤ c * pot π (n + 1) t (Dg + Db) N := by
  have n0 : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have e := Rat.mul_inv_cancel t (Rat.ne_of_gt ht)
  have i := inv_nonneg' (Rat.le_of_lt ht)
  have p := Rat.mul_nonneg hπ hN
  have z : 0 ≤ (1 + t) * (π * N) + (1 + t⁻¹) * Db := Rat.add_nonneg (Rat.mul_nonneg (by grind) p) (Rat.mul_nonneg (by grind) hb)
  have z1 := Rat.mul_le_mul_of_nonneg_right hc z
  have k : pot π n t Dg N + ((1 + t) * (π * N) + (1 + t⁻¹) * Db) ≤ pot π (n + 1) t (Dg + Db) N := by
    have a1 := Rat.mul_nonneg i hg
    have a2 := Rat.mul_nonneg n0 (Rat.mul_nonneg i hb)
    have a3 := Rat.mul_nonneg n0 p
    have a4 := Rat.mul_nonneg (Rat.le_of_lt ht) p
    have a5 : t * (t⁻¹ * Db) = Db := by rw [← Rat.mul_assoc, e, Rat.one_mul]
    unfold pot
    rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]
    generalize t⁻¹ = r at *
    generalize (n : Rat) = m at *
    have a6 : (m + 1 + t) * (r * (Dg + Db) + 4 * (m + 1) * π * N) = (m + t) * (r * Dg + 4 * m * π * N) +
      (r * Dg + m * (r * Db) + r * Db + t * (r * Db) + 8 * (m * (π * N)) + 4 * (π * N) + 4 * (t * (π * N))) := by grind
    rw [a6, a5]
    grind
  have k1 := Rat.mul_le_mul_of_nonneg_left k (show 0 ≤ c by grind)
  grind
theorem le_lim {x y c : Rat} (hc : 0 ≤ c) (h : ∀ t, 0 < t → x ≤ y + t * c) : x ≤ y := by
  refine Rat.not_lt.1 fun l => ?_
  have c1 : 0 < c + 1 := by grind
  have i := Rat.inv_pos.2 c1
  have e := Rat.inv_mul_cancel (c + 1) (Rat.ne_of_gt c1)
  have t0 : 0 < (x - y) * (c + 1)⁻¹ := Rat.mul_pos (by grind) i
  have a := h _ t0
  have b : (x - y) * (c + 1)⁻¹ * c = (x - y) * ((c + 1)⁻¹ * (c + 1)) - (x - y) * (c + 1)⁻¹ := by grind
  rw [b, e] at a
  grind

def mask (K : X → Bool) (w : R.V) : R.V := fun b => if K (R.pt b) then w b else 0
theorem orc_gap {a b : X → Y} (K : X → Bool) (h : ∀ x, K x = false → a x = b x) (w : R.V) :
    R.nrm (fun p => R.orc a w p - R.orc b w p) ≤ 4 * R.nrm (mask K w) := by
  have e : (fun p => R.orc a w p - R.orc b w p) = fun p => R.orc a (mask K w) p - R.orc b (mask K w) p := funext fun p => by
    simp only [Reg.orc, mask, R.pt_act]
    cases k : K (R.pt p) with
    | true => rfl
    | false => rw [h _ k]; grind
  have := Reg.nrm_sub_le (R.orc a (mask K w)) (R.orc b (mask K w))
  rw [Reg.nrm_orc, Reg.nrm_orc] at this
  rw [e]; grind
theorem mask_mean (S : Dist γ) (K : γ → X → Bool) (hπ : ∀ x, S.Pr (fun c => K c x) ≤ π) (w : R.V) :
    S.E (fun c => R.nrm (mask (K c) w)) ≤ π * R.nrm w := by
  unfold Reg.nrm
  rw [E_lsum, ← lsum_mul_left]
  refine lsum_le fun b _ => Rat.le_trans (le_of_eq' ?_) (Rat.mul_le_mul_of_nonneg_right (hπ (R.pt b)) (sq_nn (w b)))
  rw [Rat.mul_comm, Dist.Pr, ← E_mul_left]
  refine E_congr _ fun c => ?_
  unfold mask ind
  split <;> grind
theorem qry_gap (S : Dist γ) (u : γ → Table X Y) (hπ : ∀ x, S.Pr (fun c => (look (u c) x).isSome) ≤ π) (ht : 0 < t)
    (ov : Table X Y) (h : X → Y) (v : γ → R.V) (w : R.V) :
    S.E (fun c => R.nrm fun b => R.orc (over ov (over (u c) h)) (v c) b - R.orc (over ov h) w b) ≤
      (1 + t) * (4 * (π * R.nrm w)) + (1 + t⁻¹) * S.E fun c => R.nrm fun b => v c b - w b := by
  have m := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left
    (mask_mean S (fun c x => (look (u c) x).isSome) hπ w) (show (0 : Rat) ≤ 4 by decide)) (show 0 ≤ 1 + t by grind)
  refine Rat.le_trans ?_ (Rat.add_le_add_right.2 m)
  rw [← E_mul_left, ← E_mul_left, ← E_mul_left, ← E_add]
  refine E_mono _ fun c => ?_
  have a := Reg.nrm_near ht (fun b => R.orc (over ov (over (u c) h)) (v c) b - R.orc (over ov h) w b)
    fun b => R.orc (over ov (over (u c) h)) w b - R.orc (over ov h) w b
  have e : (fun b => (R.orc (over ov (over (u c) h)) (v c) b - R.orc (over ov h) w b) -
      (R.orc (over ov (over (u c) h)) w b - R.orc (over ov h) w b)) = R.orc (over ov (over (u c) h)) fun b => v c b - w b :=
    funext fun b => by simp only [Reg.orc]; grind
  rw [e, Reg.nrm_orc] at a
  have g := orc_gap (a := over ov (over (u c) h)) (b := over ov h) (fun x => (look (u c) x).isSome) (fun x k => by
    unfold over
    rw [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at k
    rw [k]; rfl) w
  exact Rat.le_trans a (Rat.add_le_add_right.2 (Rat.mul_le_mul_of_nonneg_left g (by grind)))
end MlDsa.Quant.Hd
