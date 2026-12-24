import Ogive.Proof.Circuit.Parts
/-! # Lines 7 to 10 of Kit on plain bits -/
noncomputable section
namespace Ogive.Wires.Point
open Classical Finset Function Common
variable (e : Point) (k : ℕ)

theorem start_wp (nb : ℕ) : e.Wp (Start nb) k fun x k' => 2 ≤ nb → k' = k + nb ∧ x.2.length = nb ∧
    e.num x.2 = (∑ g, numeral nb fun j => e.R g (k + j) e.n) % 2 ^ nb := by
  let cy (j : ℕ) : ZMod 2 := (e.R 0 (k + j) e.n + e.R 2 (k + j) e.n) * (e.R 1 (k + j) e.n + e.R 2 (k + j) e.n) + e.R 2 (k + j) e.n
  refine (Wp.each 0 1 (fun _ f k₀ => f = k₀) (fun _ _ => Wp.fresh.mono fun _ _ => And.symm) nb k).bind fun r k₁ =>
    (Wp.each 0 0 (fun j w _ => r.getD j 0 = k + j → e.ev w = cy j) (fun j _ => (Wp.one _ _).bind fun _ _ => Wp.ret fun h => ⟨h.2, fun f => ?_⟩) (nb - 1) k₁).bind
    fun c k₂ => (e.adder_wp k₂ _ c false).bind fun s _ => Wp.ret ?_
  · simp only [ev_add, h.1, ev_only, f, cy]
  rintro hs ⟨rfl, -, hc⟩ ⟨rfl, len, hr⟩ h2
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show nb ≠ 0 by omega)
  simp only [one_mul, zero_mul, add_zero, List.length_tail, List.length_map, len, Nat.succ_sub_one] at hs hc hr ⊢
  obtain ⟨rfl, lens, top, sum, -⟩ := hs (by omega)
  have x (j) (hj : j < n + 1) : e.ev (At (r.map .rand) j) = e.x (k + j) := by
    rw [At, List.getD_eq_getElem _ _ (by simpa [len] using hj), List.getElem_map, ← List.getD_eq_getElem _ 0, hr j hj, ev_rand]
  have tail : e.num (r.map .rand).tail = numeral n fun j => e.x (k + (j + 1)) := by
    rw [num, List.length_tail, List.length_map, len]
    exact numeral_congr fun j hj => by rw [← x _ (Nat.succ_lt_succ hj), At, At, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_tail]
  have save : ∑ g, numeral (n + 1) (fun j => e.R g (k + j) e.n) = numeral (n + 1) (fun j => e.x (k + j)) + 2 * numeral (n + 1) cy := by
    simp only [numeral, Fin.sum_univ_three, mul_sum, ← sum_add_distrib, Point.x]
    exact sum_congr rfl fun j _ => by rw [← add_mul, ← add_mul, ← full_adder]; ring
  refine ⟨rfl, by simp [lens], ?_⟩
  have lt : e.num s.1 < 2 ^ n := lens ▸ numeral_lt _ _
  have := ZMod.val_lt (e.x (k + 0))
  rw [tail, numeral_congr (x := fun j => e.ev (At c j)) fun j hj => hc j hj (hr j (by omega))] at sum
  rw [save, num, List.length_cons, numeral_succ', numeral_succ' n fun j => e.x (k + j), numeral_succ n cy, 
    show At (At (r.map .rand) 0 :: s.1) 0 = At (r.map .rand) 0 from rfl, x 0 n.succ_pos]
  refine (Nat.mod_eq_of_modEq ?_ (show _ + 2 * e.num s.1 < _ by rw [pow_succ]; omega)).symm
  refine .symm ((Nat.modEq_iff_dvd' (by omega)).2 ⟨top.val + (cy n).val, ?_⟩)
  rw [Nat.sub_eq_iff_eq_add (by omega), pow_succ]
  linear_combination (exp := 1) 2 * sum.symm
theorem num_split (x : List Wire) {h : ℕ} (hh : h ≤ x.length) : e.num (x.take h) = e.num x % 2 ^ h ∧ e.num (x.drop h) = e.num x / 2 ^ h := by
  have a : e.num (x.take h) = numeral h fun j => e.ev (At x j) := by
    rw [num, List.length_take, min_eq_left hh]
    exact numeral_congr fun j hj => by simp [At, List.getElem?_take_of_lt hj]
  have b : e.num x = e.num (x.take h) + 2 ^ h * e.num (x.drop h) := by
    rw [a, num, num, List.length_drop, ← Nat.add_sub_cancel' hh, numeral_add, Nat.add_sub_cancel_left]
    simp [At]
  have lt : e.num (x.take h) < 2 ^ h := a ▸ numeral_lt _ _
  exact ((Nat.div_mod_unique (Nat.two_pow_pos h)).2 ⟨b.symm, lt⟩).symm.imp .symm .symm
theorem split_le {H a v : ℕ} (hH : 0 < H) : (bit (a / H < v / H) + bit (a / H == v / H) * bit (a % H ≤ v % H) = bit (a ≤ v)) ∧
    (bit (a / H < v / H) + bit (a / H == v / H) * bit (a % H < v % H) = bit (a < v)) := by
  have ha := Nat.div_add_mod a H; have hv := Nat.div_add_mod v H
  rcases lt_trichotomy (a / H) (v / H) with h | h | h
  · have : a < v := Nat.lt_of_div_lt_div h
    simp [bit, h, h.ne, this, this.le]
  · rw [h] at ha ⊢; simp only [bit, lt_irrefl, decide_false, beq_self_eq_true, if_true, one_mul, Bool.false_eq_true, if_false, zero_add, decide_eq_true_eq]
    constructor <;> congr 1 <;> exact propext (by omega)
  · have : v < a := Nat.lt_of_div_lt_div h
    simp [bit, h.not_gt, h.ne', this.not_gt, this.not_ge]
theorem ends_wp (nb : ℕ) (x y : List Wire) (wrap : Wire) : e.Wp (Ends nb x y wrap) k fun b _ => x.length = nb → y.length = nb → nb ≤ 8 →
    ∀ v < 2 ^ nb, e.ev (At b v) = bit (e.num x ≤ v) + bit (e.num y < v) + e.ev wrap := by
  refine (e.mono_wp k _).bind fun fh _ => (e.mono_wp _ _).bind fun fl _ => (e.mono_wp _ _).bind fun th _ => (e.mono_wp _ _).bind fun tl _ =>
    (Wp.each 0 0 (fun v w _ => let h := nb - nb / 2; e.ev w = e.ev (Table fh (· < v >>> h)) + e.ev (Table th (· < v >>> h)) + e.ev wrap +
      (e.ev (Table fh (· == v >>> h)) * e.ev (Table fl (· ≤ v % 2 ^ h)) + e.ev (Table th (· == v >>> h)) * e.ev (Table tl (· < v % 2 ^ h))))
      (fun v _ => (Wp.dot _).bind fun _ _ => Wp.ret fun h => ⟨h.2, by simp [h.1]⟩) _ _).mono ?_
  rintro b _ ⟨-, -, hb⟩ ⟨-, tl⟩ ⟨-, th⟩ ⟨-, fl⟩ ⟨-, fh⟩ hx hy h8 v hv
  have sx := e.num_split x (h := nb - nb / 2) (by omega)
  have sy := e.num_split y (h := nb - nb / 2) (by omega)
  simp only [List.length_take, List.length_drop, hx, hy, sx.1, sx.2, sy.1, sy.2] at tl th fl fh
  rw [At, hb v hv]
  simp only [tl (by omega), th (by omega), fl (by omega), fh (by omega), Nat.shiftRight_eq_div_pow]
  linear_combination (split_le (a := e.num x) (v := v) (Nat.two_pow_pos (nb - nb / 2))).1 + (split_le (a := e.num y) (v := v) (Nat.two_pow_pos (nb - nb / 2))).2
end Ogive.Wires.Point
