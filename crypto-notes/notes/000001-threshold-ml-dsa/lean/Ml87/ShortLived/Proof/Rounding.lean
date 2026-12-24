import Ml87.ShortLived.Proof.Commit
import Ml87.Common.Tools.Norm
-- A copy of `ShortLived.Proof.Rounding` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The error of a decoded sum of rounded values -/
noncomputable section
namespace ShortLived
open Common Classical Function

/-- Rounding `N v/Q` to the nearest integer. -/
theorem round_near (N Q v : ℕ) (hQ : 0 < Q) : |(2 * Q * ((2 * N * v + Q) / (2 * Q) : ℕ) : ℤ) - 2 * N * v| ≤ Q := by
  have h1 := Nat.div_add_mod (2 * N * v + Q) (2 * Q)
  have h2 := Nat.mod_lt (2 * N * v + Q) (show 0 < 2 * Q by omega)
  generalize (2 * N * v + Q) % (2 * Q) = m at h1 h2
  generalize (2 * N * v + Q) / (2 * Q) = x at h1 ⊢
  zify at h1 h2
  have h3 : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  rw [abs_le]; constructor <;> linarith
theorem sum_round_near (N Q : ℕ) (hQ : 0 < Q) (l : List ℕ) :
    |(2 * Q * ((l.map fun v => (2 * N * v + Q) / (2 * Q)).sum : ℕ) : ℤ) - 2 * N * (l.sum : ℕ)| ≤ l.length * Q := by
  induction l with
  | nil => simp
  | cons v l ih =>
    have h := round_near N Q v hQ
    rw [List.map_cons, List.sum_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    rw [abs_le] at ih h ⊢
    constructor <;> linarith [ih.1, ih.2, h.1, h.2]
/-- Rounding there and back. -/
theorem back_near (N Q : ℕ) (hN : 0 < N) (hQ : 0 < Q) (l : List ℕ) :
    2 * N * (((2 * Q * (l.map fun v => (2 * N * v + Q) / (2 * Q)).sum + N) / (2 * N) : ℕ) - ((l.sum : ℕ) : ℤ)).natAbs ≤
      l.length * Q + N := by
  have h0 := sum_round_near N Q hQ l
  have h1 := round_near Q N (l.map fun v => (2 * N * v + Q) / (2 * Q)).sum hN
  generalize (l.map fun v => (2 * N * v + Q) / (2 * Q)).sum = X at h0 h1 ⊢
  generalize (2 * Q * X + N) / (2 * N) = d at h1 ⊢
  generalize l.sum = s at h0 ⊢
  zify
  rw [← abs_of_pos (show (0 : ℤ) < 2 * N by positivity), ← abs_mul, abs_le]
  rw [abs_le] at h0 h1
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
/-- Decoding reads a number modulo `N` as it would read the number itself. -/
theorem back_mod (N Q X : ℕ) (hN : 0 < N) :
    (((2 * Q * (X % N) + N) / (2 * N) : ℕ) : ZMod Q) = (((2 * Q * X + N) / (2 * N) : ℕ) : ZMod Q) := by
  have h : 2 * Q * X + N = 2 * Q * (X % N) + N + 2 * N * (Q * (X / N)) := by
    conv_lhs => rw [← Nat.mod_add_div X N]
    ring
  rw [h, Nat.add_mul_div_left _ _ (by omega), Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
theorem list_sum_apply {ι M : Type} [AddCommMonoid M] (l : List (ι → M)) (i : ι) : l.sum i = (l.map (· i)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.sum_cons, List.map_cons, Pi.add_apply, ih]
theorem enc_apply (b : ℕ) (w : Vec 8 Fq) (i : Fin (8 * 256)) :
    enc b w i = (((2 * 2 ^ b * (w i).val + q) / (2 * q) : ℕ) : ZMod (2 ^ b)) := by rw [enc, pow_succ']
theorem dec_apply {b : ℕ} (x : Pad b) (i : Fin (8 * 256)) :
    dec x i = (((2 * q * (x i).val + 2 ^ b) / (2 * 2 ^ b) : ℕ) : Fq) := by rw [dec, pow_succ']
/-- **Rounding.** The decoded sum of `T` rounded vectors lies within `T q/2^(b + 1) + 1/2` of their sum at each coefficient. -/
theorem dec_sum_enc (b : ℕ) (ws : List (Vec 8 Fq)) :
    2 ^ (b + 1) * size (centred (dec (ws.map (enc b)).sum - ws.sum)) ≤ ws.length * q + 2 ^ b := by
  have hN : 0 < 2 ^ b := by positivity
  have hq : 0 < q := by norm_num
  obtain ⟨l, hl⟩ : ∃ l : Fin (8 * 256) → List ℕ, ∀ i, l i = ws.map fun w => (w i).val := ⟨_, fun _ => rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Vec 8 ℤ, ∀ i, d i = ((2 * q * ((l i).map fun v => (2 * 2 ^ b * v + q) / (2 * q)).sum + 2 ^ b) /
    (2 * 2 ^ b) : ℕ) - (((l i).sum : ℕ) : ℤ) := ⟨_, fun _ => rfl⟩
  have he : dec (ws.map (enc b)).sum - ws.sum = modq d := funext fun i => by
    have h1 : (ws.map (enc b)).sum i = ((((l i).map fun v => (2 * 2 ^ b * v + q) / (2 * q)).sum : ℕ) : ZMod (2 ^ b)) := by
      rw [list_sum_apply, hl, Nat.cast_list_sum, List.map_map, List.map_map, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun w _ => enc_apply b w i)
    have h2 : ws.sum i = (((l i).sum : ℕ) : Fq) := by
      rw [list_sum_apply, hl, Nat.cast_list_sum, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun w _ => (ZMod.natCast_zmod_val (w i)).symm)
    rw [Pi.sub_apply, dec_apply, h1, h2, ZMod.val_natCast, back_mod _ _ _ hN, modq, hd, Int.cast_sub, Int.cast_natCast,
      Int.cast_natCast]
  have hb : ∀ i, 2 ^ (b + 1) * (d i).natAbs ≤ ws.length * q + 2 ^ b := fun i => by
    have := back_near (2 ^ b) q hN hq (l i)
    rw [← hd, hl, List.length_map] at this
    rw [pow_succ']; exact this
  rw [he]
  refine le_trans (Nat.mul_le_mul_left _ (size_centred_modq d)) ?_
  rw [mul_comm, ← Nat.le_div_iff_mul_le (by positivity), size_le_iff]
  exact fun i => (Nat.le_div_iff_mul_le (by positivity)).2 ((mul_comm _ _).trans_le (hb i))

/-! ## Values modulo `2^b` that stand for values modulo `q` -/
/-- `x/2^b` and `v/q` lie within `e/(2^(b + 1) q)` of each other on the circle. -/
def Stands (b : ℕ) (x : ZMod (2 ^ b)) (v : Fq) (e : ℕ) : Prop :=
  ∃ X V : ℤ, (X : ZMod (2 ^ b)) = x ∧ (V : Fq) = v ∧ |2 * (q : ℕ) * X - 2 * (2 ^ b : ℕ) * V| ≤ e
variable {b e e' : ℕ} {x x' : ZMod (2 ^ b)} {v v' : Fq}
theorem Stands.zero : Stands b 0 0 0 := ⟨0, 0, Int.cast_zero, Int.cast_zero, by simp⟩
theorem Stands.neg (h : Stands b x v e) : Stands b (-x) (-v) e := by
  obtain ⟨X, V, rfl, rfl, h⟩ := h
  exact ⟨-X, -V, Int.cast_neg _, Int.cast_neg _, by rw [← abs_neg] at h; convert h using 2; ring⟩
theorem Stands.add (h : Stands b x v e) (h' : Stands b x' v' e') : Stands b (x + x') (v + v') (e + e') := by
  obtain ⟨X, V, rfl, rfl, h⟩ := h
  obtain ⟨X', V', rfl, rfl, h'⟩ := h'
  refine ⟨X + X', V + V', Int.cast_add .., Int.cast_add .., ?_⟩
  rw [abs_le] at h h' ⊢
  rw [Nat.cast_add]
  constructor <;> linarith [h.1, h.2, h'.1, h'.2]
theorem stands_dec (y : Pad b) (i : Fin (8 * 256)) : Stands b (y i) (dec y i) (2 ^ b) := by
  have : NeZero (2 ^ b) := ⟨by positivity⟩
  refine ⟨(y i).val, ((2 * q * (y i).val + 2 ^ b) / (2 * 2 ^ b) : ℕ), by rw [Int.cast_natCast, ZMod.natCast_zmod_val],
    by rw [Int.cast_natCast, dec_apply], ?_⟩
  rw [abs_sub_comm]
  exact round_near q (2 ^ b) (y i).val (by positivity)
/-- Two values for which one value stands are near each other. -/
theorem Stands.near (h : Stands b x v e) (h' : Stands b x v' e') :
    ∃ D : ℤ, (D : Fq) = v - v' ∧ 2 * 2 ^ b * D.natAbs ≤ e + e' := by
  obtain ⟨X, V, rfl, rfl, h⟩ := h
  obtain ⟨X', V', hX, rfl, h'⟩ := h'
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub X' X (2 ^ b)).1 hX
  refine ⟨V - V' - (q : ℕ) * m, by rw [Int.cast_sub, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
    sub_zero], ?_⟩
  obtain rfl : X = X' + (2 ^ b : ℕ) * m := by linarith
  have hN : 0 < 2 ^ b := by positivity
  generalize 2 ^ b = N at h h' hN ⊢
  generalize q = Q at h h' ⊢
  zify
  rw [← abs_of_pos (show (0 : ℤ) < 2 * N by positivity), ← abs_mul, abs_le]
  rw [abs_le] at h h'
  constructor <;> linarith [h.1, h.2, h'.1, h'.2]
theorem size_of_stands {y : Pad b} {w w' : Vec 8 Fq} (h : ∀ i, Stands b (y i) (w i) e) (h' : ∀ i, Stands b (y i) (w' i) e') :
    2 * 2 ^ b * size (centred (w - w')) ≤ e + e' := by
  choose d hd hb using fun i => (h i).near (h' i)
  rw [show w - w' = modq d from funext fun i => (hd i).symm]
  refine le_trans (Nat.mul_le_mul_left _ (size_centred_modq d)) ?_
  rw [mul_comm, ← Nat.le_div_iff_mul_le (by positivity), size_le_iff]
  exact fun i => (Nat.le_div_iff_mul_le (by positivity)).2 ((mul_comm _ _).trans_le (hb i))
theorem stands_rot {y : Pad b} {w : Vec 8 Fq} (h : ∀ i, Stands b (y i) (w i) e) (g : ZMod 512) (i : Fin (8 * 256)) :
    Stands b (rot g y i) (rot g w i) e := by
  rw [Negacyclic.rot_apply, Negacyclic.rot_apply]
  split_ifs
  · exact (h _).neg
  · exact h _
end ShortLived
