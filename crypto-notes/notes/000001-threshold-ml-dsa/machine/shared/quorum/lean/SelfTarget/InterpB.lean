import SelfTarget.InterpA
/-! The Lagrange weights at the nodes i^2 h. -/
namespace Threshold.Target.Ip
open MM
variable {d i : Nat} {h x X K M : Rat}

theorem eq_of_mul {a b c : Rat} (hc : 0 < c) (e : a * c = b * c) : a = b :=
  Rat.le_antisymm (le_of_mul hc (Skel.le_of_eq' e)) (le_of_mul hc (Skel.le_of_eq' e.symm))
def others (d i : Nat) : List Nat := (List.range (d + 1)).filter (· ≠ i)
theorem others_self (i : Nat) : others i i = List.range i := by
  unfold others
  rw [List.range_succ, List.filter_append, List.filter_eq_self.2 fun j hj => decide_eq_true (Nat.ne_of_lt (List.mem_range.1 hj))]
  simp
theorem others_succ (l : i ≤ d) : others (d + 1) i = others d i ++ [d + 1] := by
  unfold others
  rw [List.range_succ, List.filter_append, List.filter_eq_self (l := [d + 1]).2 fun j hj => decide_eq_true (by
    rw [List.mem_singleton.1 hj]; omega)]
/-- d!^2 / ((d - i)! (d + i)!). -/
def bet (d : Nat) : Nat → Rat
  | 0 => 1
  | i + 1 => bet d i * (((d : Rat) - i) * ((d : Rat) + i + 1)⁻¹)
theorem bet_fact (i n : Nat) : bet (i + n) i * (F n * F (2 * i + n)) = F (i + n) * F (i + n) := by
  induction i generalizing n with
  | zero => simp only [bet, Nat.mul_zero, Nat.zero_add]; grind
  | succ i ih =>
    have a := ih (n + 1)
    have i0 := cast_nn i
    have n0 := cast_nn n
    have c := cancel (show (0 : Rat) < 2 * i + n + 2 by grind)
    have e : F (2 * (i + 1) + n) = (2 * i + n + 2) * F (2 * i + (n + 1)) := by
      rw [show 2 * (i + 1) + n = 2 * i + (n + 1) + 1 by omega, F]
      congr 1
      simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat]
      grind
    have e1 : ((i + (n + 1) : Nat) : Rat) - i = n + 1 := by simp only [Rat.natCast_add, Rat.natCast_ofNat]; grind
    have e2 : ((i + (n + 1) : Nat) : Rat) + i + 1 = 2 * i + n + 2 := by simp only [Rat.natCast_add, Rat.natCast_ofNat]; grind
    rw [bet, e, show i + 1 + n = i + (n + 1) by omega, e1, e2]
    rw [show F (n + 1) = (n + 1) * F n from rfl] at a
    generalize ((2 : Rat) * i + n + 2)⁻¹ = u at *
    grind
theorem bet_nn (l : i ≤ d) : 0 ≤ bet d i := by
  induction i with
  | zero => exact (by decide : (0 : Rat) ≤ 1)
  | succ i ih =>
    have a : (i : Rat) ≤ d := Rat.natCast_le_natCast.2 (by omega)
    have i0 := cast_nn i
    exact Rat.mul_nonneg (ih (by omega)) (Rat.mul_nonneg (by grind) (Rat.le_of_lt (inv_pos (by grind))))
theorem bet_le (l : i ≤ d) : bet d i ≤ 1 := by
  induction i with
  | zero => exact Rat.le_refl
  | succ i ih =>
    have a : (i : Rat) ≤ d := Rat.natCast_le_natCast.2 (by omega)
    have i0 := cast_nn i
    have p : (0 : Rat) < d + i + 1 := by grind
    have c := cancel p
    have b : ((d : Rat) - i) * ((d : Rat) + i + 1)⁻¹ ≤ 1 :=
      le_of_mul p (by rw [Rat.mul_assoc, Rat.mul_comm _ ((d : Rat) + i + 1), c]; grind)
    have q := Rat.mul_le_mul_of_nonneg_left b (bet_nn (show i ≤ d by omega))
    have := ih (by omega)
    rw [bet]
    grind
def ee (y : Rat) (i j : Nat) : Rat := if j = 0 then y else ratio i j
theorem ee_bd {y Y : Rat} (hy : Bd y Y) (k n : Nat) :
    Bd (lprod (others (k + 1 + n) (k + 1)) (ee y (k + 1))) (Y * (2 * bet (k + 1 + n) (k + 1))) := by
  have k0 := cast_nn k
  induction n with
  | zero =>
    have a := lower k 0
    have b := bet_fact (k + 1) 0
    have e : lprod (List.range k) (fun j => ee y (k + 1) (j + 1)) = 2 * bet (k + 1 + 0) (k + 1) := by
      rw [lprod_congr (g := fun j : Nat => ratio ((k : Rat) + (0 : Nat) + 1) ((j : Rat) + 1)) fun j _ => by
        unfold ee
        rw [if_neg (Nat.succ_ne_zero j), cast_succ, cast_succ]
        congr 1
        simp only [Rat.natCast_ofNat]
        grind]
      generalize lprod (List.range k) (fun j : Nat => ratio ((k : Rat) + (0 : Nat) + 1) ((j : Rat) + 1)) = L at a ⊢
      refine eq_of_mul (Rat.mul_pos (F_pos k) (F_pos (2 * (k + 1) + 0))) ?_
      have e3 : F (2 * (k + 1) + 0) = (2 * k + 2) * F (2 * k + 0 + 1) := by
        rw [show 2 * (k + 1) + 0 = 2 * k + 0 + 1 + 1 by omega, F]
        congr 1
        simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat]
        grind
      have e4 : F (k + 1) = (k + 1) * F k := rfl
      have e5 : F 0 = 1 := rfl
      simp only [Nat.add_zero] at *
      rw [e5] at a b
      grind
    rw [Nat.add_zero, others_self, prod_succ', e]
    exact Bd.mul (by unfold ee; rw [if_pos rfl]; exact hy) (Bd.self (Rat.mul_nonneg (by decide) (bet_nn (by omega))))
  | succ n ih =>
    have n0 := cast_nn n
    have p := Rat.mul_pos (show (0 : Rat) < n + 1 by grind) (show (0 : Rat) < 2 * k + n + 3 by grind)
    have c := cancel p
    have e1 : ee y (k + 1) (k + 1 + n + 1) = -((k + n + 2) * (k + n + 2) * (((n : Rat) + 1) * (2 * k + n + 3))⁻¹) := by
      unfold ee ratio
      rw [if_neg (Nat.succ_ne_zero _)]
      simp only [Rat.natCast_add, Rat.natCast_ofNat]
      rw [Rat.inv_eq_of_mul_eq_one (b := -(((n : Rat) + 1) * (2 * k + n + 3))⁻¹) (by
        generalize (((n : Rat) + 1) * (2 * k + n + 3))⁻¹ = u at *
        grind)]
      grind
    have e2 : bet (k + 1 + (n + 1)) (k + 1) =
        bet (k + 1 + n) (k + 1) * ((k + n + 2) * (k + n + 2) * (((n : Rat) + 1) * (2 * k + n + 3))⁻¹) := by
      have a := bet_fact (k + 1) n
      have b := bet_fact (k + 1) (n + 1)
      have e3 : F (2 * (k + 1) + (n + 1)) = (2 * k + n + 3) * F (2 * (k + 1) + n) := by
        rw [← Nat.add_assoc, F]
        congr 1
        simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat]
        grind
      have e4 : F (k + 1 + (n + 1)) = (k + n + 2) * F (k + 1 + n) := by
        rw [← Nat.add_assoc, F]
        congr 1
        simp only [Rat.natCast_add, Rat.natCast_ofNat]
        grind
      have e5 : F (n + 1) = (n + 1) * F n := rfl
      refine eq_of_mul (Rat.mul_pos (F_pos (n + 1)) (F_pos (2 * (k + 1) + (n + 1)))) ?_
      rw [b, e3, e4, e5]
      generalize (((n : Rat) + 1) * (2 * k + n + 3))⁻¹ = u at *
      grind
    have s : (0 : Rat) ≤ (k + n + 2) * (k + n + 2) * (((n : Rat) + 1) * (2 * k + n + 3))⁻¹ :=
      Rat.mul_nonneg (Rat.mul_nonneg (by grind) (by grind)) (Rat.le_of_lt (inv_pos p))
    rw [e2, ← Nat.add_assoc, others_succ (by omega), lprod_append, lprod_cons, lprod_nil, e1]
    have := ih.mul ((Bd.self s).neg.mul (Bd.self (a := 1) (by decide)))
    exact this.mono (Skel.le_of_eq' (by grind))
def node (h : Rat) (j : Nat) : Rat := (j : Rat) * j * h
theorem node_pos (hh : 0 < h) {j : Nat} (l : 1 ≤ j) : 0 < node h j :=
  have : (0 : Rat) < j := Rat.natCast_pos.2 l
  Rat.mul_pos (Rat.mul_pos this this) hh
theorem lag_bd (hh : 0 < h) (hi : 1 ≤ i) (hd : i ≤ d) (hx : Bd x X) {δ : Nat → Rat} (h0 : ∀ j, 0 ≤ δ j)
    (hδ : ∀ j, 1 ≤ j → Bd ((x - node h j) * (node h j)⁻¹) (1 + δ j)) (hK : lprod (others d i) (fun j => 1 + δ j) ≤ K) :
    Bd (lag (node h) (List.range (d + 1)) i x) (K * (X * (node h i)⁻¹ * (2 * bet d i))) := by
  have e : lag (node h) (List.range (d + 1)) i x = lprod (others d i) (fun j => if j = 0 then 1 else (x - node h j) * (node h j)⁻¹) *
      lprod (others d i) (ee (x * (node h i)⁻¹) i) := by
    rw [← lprod_mul]
    refine lprod_congr fun j hj => ?_
    have n : j ≠ i := of_decide_eq_true (List.mem_filter.1 hj).2
    unfold ee
    by_cases z : j = 0
    · have : node h j = 0 := by unfold node; rw [z]; simp
      rw [if_pos z, if_pos z, this]
      simp only [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero, Rat.one_mul]
    · have c1 := cancel (node_pos hh (show 1 ≤ j by omega))
      have m : ((i : Rat) - j) * (i + j) ≠ 0 := fun q => by
        have i1 : (0 : Rat) < i := Rat.natCast_pos.2 hi
        have j0 := cast_nn j
        rcases Rat.mul_eq_zero.1 q with q | q
        · exact n (Rat.natCast_inj.1 (by grind))
        · grind
      have c2 := Rat.mul_inv_cancel _ m
      rw [if_neg z, if_neg z, Rat.inv_eq_of_mul_eq_one (a := node h i - node h j) (b := (node h j)⁻¹ * ratio i j) (by
        unfold ratio
        generalize (node h j)⁻¹ = u at *
        generalize (((i : Rat) - j) * (i + j))⁻¹ = w at *
        unfold node at *
        grind), Rat.mul_assoc]
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, d = k + 1 + n := ⟨d - (k + 1), by omega⟩
  rw [e]
  refine Bd.mul (Bd.mono (Bd.lprod fun j _ => ?_) hK) (ee_bd (hx.mul (Bd.self (Rat.le_of_lt (inv_pos (node_pos hh hi))))) k n)
  split
  · have := h0 j
    exact ⟨by grind, by grind⟩
  · exact hδ j (by omega)
theorem core {Q : Rat → Rat} (hQ : IsPoly (d + 1) Q) (z : Q 0 = 0) (hh : 0 < h) (hx : Bd x X) {δ : Nat → Rat} (h0 : ∀ j, 0 ≤ δ j)
    (hδ : ∀ j, 1 ≤ j → Bd ((x - node h j) * (node h j)⁻¹) (1 + δ j)) (hK : ∀ i, lprod (others d i) (fun j => 1 + δ j) ≤ K)
    (hM : 0 ≤ M) {b : Nat → Rat} (hb : ∀ i, 1 ≤ i → i ≤ d → Bd (Q (node h i)) (b i) ∧ b i * bet d i ≤ M) :
    Bd (Q x) (K * X * h⁻¹ * M * (10 / 3)) := by
  have K0 : 0 ≤ K := Rat.le_trans (prod_nn fun j _ => by have := h0 j; grind) (hK 0)
  have c0 : 0 ≤ K * X * h⁻¹ * 2 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg K0 hx.nn) (Rat.le_of_lt (inv_pos hh))) (by decide)
  have D : Distinct (node h) (List.range (d + 1)) := Distinct.of_inj List.nodup_range fun i _ j _ e => by
    have a : (i : Rat) * i = j * j := eq_of_mul hh e
    rw [← Rat.natCast_mul, ← Rat.natCast_mul, Rat.natCast_inj] at a
    exact Nat.mul_self_inj.1 a
  rw [← interp_poly D hQ (by rw [List.length_range]; exact Nat.le_refl _) x]
  refine Bd.mono (Bd.lsum (g := fun j : Nat => K * X * h⁻¹ * 2 * M * ((j : Rat) * j)⁻¹) fun j hj => ?_) ?_
  · by_cases e : j = 0
    · have : node h j = 0 := by unfold node; rw [e]; simp
      show Bd (_ * Q (node h j)) _
      rw [this, z, e]
      simp only [Rat.natCast_ofNat, Rat.mul_zero, Rat.inv_zero]
      exact Bd.self Rat.le_refl
    · have j1 : 1 ≤ j := by omega
      have jd : j ≤ d := Nat.le_of_lt_succ (List.mem_range.1 hj)
      have jp : (0 : Rat) < (j : Rat) * j := Rat.mul_pos (Rat.natCast_pos.2 j1) (Rat.natCast_pos.2 j1)
      have e1 : (node h j)⁻¹ = ((j : Rat) * j)⁻¹ * h⁻¹ := Rat.inv_eq_of_mul_eq_one (by
        have c1 := cancel jp
        have c2 := cancel hh
        unfold node
        generalize ((j : Rat) * j)⁻¹ = u at *
        generalize h⁻¹ = w at *
        grind)
      refine ((lag_bd hh j1 jd hx h0 hδ (hK j)).mul (hb j j1 jd).1).mono ?_
      have q := Rat.mul_le_mul_of_nonneg_left (hb j j1 jd).2 (Rat.mul_nonneg c0 (Rat.le_of_lt (inv_pos jp)))
      rw [e1]
      generalize ((j : Rat) * j)⁻¹ = u at *
      generalize h⁻¹ = w at *
      grind
  · have q := Rat.mul_le_mul_of_nonneg_left (sum_inv_sq' d) (Rat.mul_nonneg c0 hM)
    rw [lsum_mul_left]
    generalize h⁻¹ = w at *
    grind
end Threshold.Target.Ip
