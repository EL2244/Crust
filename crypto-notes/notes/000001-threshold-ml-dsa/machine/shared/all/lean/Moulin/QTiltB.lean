import Moulin.QTiltA
/-! The potential, families of states over the coins, and the cost of one query. -/
namespace Threshold.Moulin.Tilt
open Skel Skel.Dist Skel.Q
section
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

end

variable {X Z : Type} [DecidableEq X] {R : Reg X Z} {zs : List X} {co si t : Rat}
abbrev Fam (R : Reg X Z) := (X → Bool) → R.V
def Nf (zs : List X) (φ : Fam R) : Rat := (coins zs).E fun c => R.nrm (φ c)
def turned (co si : Rat) (zs : List X) (φ : Fam R) : Fam R := fun c b => turn co si zs (fun c => φ c b) c
def Df (co si : Rat) (zs : List X) (φ ψ : Fam R) : Rat := Nf zs fun c b => turned co si zs φ c b - ψ c b
theorem Nf_nonneg (φ : Fam R) : 0 ≤ Nf zs φ := E_nonneg _ fun _ => R.nrm_nonneg _
theorem Nf_eq (φ : Fam R) : Nf zs φ = lsum R.uB fun b => ns zs fun c => φ c b := E_lsum _ R.uB fun b c => φ c b * φ c b
theorem Nf_near (ht : 0 < t) (φ ψ : Fam R) : Nf zs φ ≤ (1 + t) * Nf zs ψ + (1 + t⁻¹) * Nf zs fun c b => φ c b - ψ c b := by
  unfold Nf
  rw [← E_mul_left, ← E_mul_left, ← E_add]
  exact E_mono _ fun c => Reg.nrm_near ht (φ c) (ψ c)
theorem Nf_sub (φ ψ : Fam R) : (Nf zs fun c b => φ c b - ψ c b) ≤ 2 * Nf zs φ + 2 * Nf zs ψ := by
  unfold Nf
  rw [← E_mul_left, ← E_mul_left, ← E_add]
  exact E_mono _ fun c => Reg.nrm_sub_le (φ c) (ψ c)
theorem Nf_orc (h : (X → Bool) → X → Z) (φ : Fam R) : (Nf zs fun c => R.orc (h c) (φ c)) = Nf zs φ := E_congr _ fun _ => Reg.nrm_orc _ _
theorem Nf_meas {β : Type} (I : Ins R β) (φ : Fam R) : (lsum I.l fun o => Nf zs fun c => R.app (I.M o) (φ c)) ≤ Nf zs φ :=
  Rat.le_trans (le_of_eq' (E_lsum _ I.l fun o c => R.nrm (R.app (I.M o) (φ c))).symm) (E_mono _ fun c => I.le (φ c))
theorem turned_app (M : R.B → R.B → Rat) (φ : Fam R) :
    turned co si zs (fun c => R.app M (φ c)) = fun c => R.app M (turned co si zs φ c) :=
  funext fun c => funext fun b => congrFun (turn_lsum R.uB (M b) fun b' c => φ c b') c
theorem Df_meas {β : Type} (I : Ins R β) (φ ψ : Fam R) :
    (lsum I.l fun o => Df co si zs (fun c => R.app (I.M o) (φ c)) fun c => R.app (I.M o) (ψ c)) ≤ Df co si zs φ ψ := by
  refine Rat.le_trans (le_of_eq' (lsum_congr fun o _ => ?_)) (Nf_meas I fun c b => turned co si zs φ c b - ψ c b)
  unfold Df
  rw [turned_app]
  exact congrArg (Nf zs) (funext fun c => (Reg.app_sub ..).symm)

section
variable (h : co * co + si * si = 1) (hn : zs.Nodup)
include h hn
theorem Nf_turned (φ : Fam R) : Nf zs (turned co si zs φ) = Nf zs φ := by
  rw [Nf_eq, Nf_eq]
  exact lsum_congr fun b _ => turn_ns h hn (fun _ m => m) _
/-- The choice between φ and ψ by the coin of the point x b. -/
theorem gapF (x : R.B → X) (hx : ∀ b, x b ∈ zs) (φ ψ : Fam R) :
    (Nf zs fun c b => turned co si zs (fun c b => if c (x b) then ψ c b else φ c b) c b -
      if c (x b) then turned co si zs ψ c b else turned co si zs φ c b) ≤ si * si * (2 * Nf zs φ + 2 * Nf zs ψ) := by
  refine Rat.le_trans (le_of_eq' ?_) (Rat.mul_le_mul_of_nonneg_left (Nf_sub φ ψ) (sq_nn si))
  rw [Nf_eq, Nf_eq, ← lsum_mul_left]
  exact lsum_congr fun b _ => gap h hn hn (fun _ m => m) (hx b) (fun c => φ c b) fun c => ψ c b
end

/-- The table for the coins c: at each point one of two values. -/
def tb (p : X → Z × Z) (c : X → Bool) (x : X) : Z := if c x then (p x).2 else (p x).1
theorem orc_tb (p : X → Z × Z) (ov : Table X Z) (c : X → Bool) (v : R.V) : R.orc (over ov (tb p c)) v = fun b =>
    if c (R.pt b) then R.orc (over ov fun x => (p x).2) v b else R.orc (over ov fun x => (p x).1) v b := funext fun b => by
  simp only [Reg.orc, over, tb]
  cases c (R.pt b) <;> rfl
theorem Df_qry (h : co * co + si * si = 1) (hn : zs.Nodup) (hp : ∀ x ∈ R.pts, x ∈ zs) (ht : 0 < t) (p : X → Z × Z) (ov : Table X Z)
    (φ ψ : Fam R) : Df co si zs (fun c => R.orc (over ov (tb p c)) (φ c)) (fun c => R.orc (over ov (tb p c)) (ψ c)) ≤
      (1 + t) * (4 * (si * si * Nf zs φ)) + (1 + t⁻¹) * Df co si zs φ ψ := by
  have a := Nf_near (zs := zs) ht
    (fun c b => turned co si zs (fun c => R.orc (over ov (tb p c)) (φ c)) c b - R.orc (over ov (tb p c)) (ψ c) b)
    fun c b => turned co si zs (fun c => R.orc (over ov (tb p c)) (φ c)) c b - R.orc (over ov (tb p c)) (turned co si zs φ c) b
  have e : (fun c b => (turned co si zs (fun c => R.orc (over ov (tb p c)) (φ c)) c b - R.orc (over ov (tb p c)) (ψ c) b) -
      (turned co si zs (fun c => R.orc (over ov (tb p c)) (φ c)) c b - R.orc (over ov (tb p c)) (turned co si zs φ c) b)) =
      fun c => R.orc (over ov (tb p c)) fun b => turned co si zs φ c b - ψ c b := funext fun c => funext fun b => by
    simp only [Reg.orc]; grind
  rw [e, Nf_orc] at a
  have g := gapF h hn R.pt (fun b => hp _ (List.mem_map.2 ⟨b, R.all b, rfl⟩)) (fun c => R.orc (over ov fun x => (p x).1) (φ c))
    fun c => R.orc (over ov fun x => (p x).2) (φ c)
  rw [Nf_orc (fun _ => over ov fun x => (p x).1), Nf_orc fun _ => over ov fun x => (p x).2] at g
  have g' : (Nf zs fun c b => turned co si zs (fun c => R.orc (over ov (tb p c)) (φ c)) c b -
      R.orc (over ov (tb p c)) (turned co si zs φ c) b) ≤ 4 * (si * si * Nf zs φ) := by
    simp only [orc_tb]
    exact Rat.le_trans g (le_of_eq' (by grind))
  exact Rat.le_trans a (Rat.add_le_add_right.2 (Rat.mul_le_mul_of_nonneg_left g' (by grind)))

variable [DecidableEq Z] {uZ : List Z}
/-- The part of φ on which g takes the value y. -/
def part (g : (X → Bool) → Z) (y : Z) (φ : Fam R) : Fam R := fun c b => if g c = y then φ c b else 0
theorem Nf_part (hZ : Full uZ) (g : (X → Bool) → Z) (φ : Fam R) : (lsum uZ fun y => Nf zs (part g y φ)) = Nf zs φ := by
  refine (E_lsum _ uZ fun y c => R.nrm (part g y φ c)).symm.trans (E_congr _ fun c => ?_)
  refine (lsum_congr fun y _ => ?_).trans (lsum_ite_eq hZ.nodup (hZ.all (g c)) fun _ => R.nrm (φ c))
  unfold part
  split
  · rfl
  · exact Reg.nrm_zero
theorem turned_part (z y : Z) (φ : Fam R) : turned co si zs (part (fun _ => z) y φ) = part (fun _ => z) y (turned co si zs φ) :=
  funext fun c => funext fun b => by
    unfold turned part
    split
    · rfl
    · exact congrFun turn_zero c
theorem part_tb (p : X → Z × Z) (x : X) (y : Z) (φ : Fam R) : part (fun c => tb p c x) y φ = fun c b =>
    if c x then part (fun _ => (p x).2) y φ c b else part (fun _ => (p x).1) y φ c b := funext fun c => funext fun b => by
  by_cases e : c x = true
  · rw [if_pos e, part, part, show tb p c x = (p x).2 from if_pos e]
  · rw [if_neg e, part, part, show tb p c x = (p x).1 from if_neg e]
theorem Df_ask (hZ : Full uZ) (h : co * co + si * si = 1) (hn : zs.Nodup) {x : X} (hx : x ∈ zs) (ht : 0 < t) (p : X → Z × Z) (φ ψ : Fam R) :
    (lsum uZ fun y => Df co si zs (part (fun c => tb p c x) y φ) (part (fun c => tb p c x) y ψ)) ≤
      (1 + t) * (4 * (si * si * Nf zs φ)) + (1 + t⁻¹) * Df co si zs φ ψ := by
  have a : ∀ y, Df co si zs (part (fun c => tb p c x) y φ) (part (fun c => tb p c x) y ψ) ≤
      (1 + t) * (si * si * (2 * Nf zs (part (fun _ => (p x).1) y φ) + 2 * Nf zs (part (fun _ => (p x).2) y φ))) +
        (1 + t⁻¹) * Nf zs (part (fun c => tb p c x) y fun c b => turned co si zs φ c b - ψ c b) := fun y => by
    have a := Nf_near (zs := zs) ht (fun c b => turned co si zs (part (fun c => tb p c x) y φ) c b - part (fun c => tb p c x) y ψ c b)
      fun c b => turned co si zs (part (fun c => tb p c x) y φ) c b - part (fun c => tb p c x) y (turned co si zs φ) c b
    have e : (fun c b => (turned co si zs (part (fun c => tb p c x) y φ) c b - part (fun c => tb p c x) y ψ c b) -
        (turned co si zs (part (fun c => tb p c x) y φ) c b - part (fun c => tb p c x) y (turned co si zs φ) c b)) =
        part (fun c => tb p c x) y fun c b => turned co si zs φ c b - ψ c b := funext fun c => funext fun b => by
      generalize turned co si zs (part (fun c => tb p c x) y φ) c b = v
      unfold part
      split <;> grind
    rw [e] at a
    have g : (Nf zs fun c b => turned co si zs (part (fun c => tb p c x) y φ) c b - part (fun c => tb p c x) y (turned co si zs φ) c b) ≤
        si * si * (2 * Nf zs (part (fun _ => (p x).1) y φ) + 2 * Nf zs (part (fun _ => (p x).2) y φ)) := by
      rw [part_tb p x y φ, part_tb p x y (turned co si zs φ), ← turned_part (p x).2, ← turned_part (p x).1]
      exact gapF h hn (fun _ => x) (fun _ => hx) (part (fun _ => (p x).1) y φ) (part (fun _ => (p x).2) y φ)
    exact Rat.le_trans a (Rat.add_le_add_right.2 (Rat.mul_le_mul_of_nonneg_left g (by grind)))
  refine Rat.le_trans (lsum_le fun y _ => a y) (le_of_eq' ?_)
  rw [lsum_add, lsum_mul_left, lsum_mul_left, lsum_mul_left, lsum_add, lsum_mul_left, lsum_mul_left, Nf_part hZ, Nf_part hZ, Nf_part hZ]
  unfold Df
  grind
end Threshold.Moulin.Tilt
