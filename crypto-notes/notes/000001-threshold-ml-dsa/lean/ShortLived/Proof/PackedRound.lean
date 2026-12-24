import ShortLived.Proof.Packed
/-! # Rounding, steering, hints and sizes on packed vectors -/
namespace ShortLived.Packed
open Common Finset Fips204.Twin Fips204.Pack
variable {m m₁ m₂ n : ℕ}

theorem Is.cut {F : ℕ → ℕ} {v : Vec n (ZMod m)} (h : Is m n F v) : Is m n (cut n F) v := is_cut h
theorem Is.map (hm : 0 < m ∧ m ≤ 2 ^ 23) {f u φ} {w : Vec n (ZMod m)} (h : Is m₁ n f u) (e : ∀ i, (φ (u i).val : ZMod m) = w i) :
    Is m n (fun r => one m φ (f r)) w := fun r => (h r).one hm fun _ => e _
theorem Is.zip (hm : 0 < m ∧ m ≤ 2 ^ 23) {f g u v φ} {w : Vec n (ZMod m)} (h : Is m₁ n f u) (h' : Is m₂ n g v)
    (e : ∀ i, (φ (u i).val (v i).val : ZMod m) = w i) : Is m n (fun r => two m φ (f r) (g r)) w :=
  fun r => (h r).two hm (h' r) fun _ => e _
theorem Is.add [NeZero m] (hm : 0 < m ∧ m ≤ 2 ^ 23) {f g u v} (h : Is m n f u) (h' : Is m n g v) :
    Is m n (fun r => add m (f r) (g r)) (u + v) := fun r => (h r).add hm (h' r)
theorem Is.sub [NeZero m] (hm : 0 < m ∧ m ≤ 2 ^ 23) {f g u v} (h : Is m n f u) (h' : Is m n g v) :
    Is m n (fun r => sub m (f r) (g r)) (u - v) := fun r => (h r).sub hm (h' r)
theorem Is.rot (hm : 0 < m ∧ m ≤ 2 ^ 23) {f v} (g : ZMod 512) (h : Is m n f v) :
    Is m n (fun r => fold m (mono m g.val * f r)) (rot g v) := fun r => (h r).rot hm g
theorem Is.scale (hm : 0 < m ∧ m ≤ 2 ^ 23) {c f v} {cz : Fin 256 → ℤ} (hc : Has m c fun k => cz k) (h : Is m n f v) :
    Is m n (fun r => fold m (c * f r)) (scale cz v) := fun r => hc.scale hm (h r)
theorem IsM.cut {f A} (h : IsM f A) : IsM (cut 30 f) A := fun r c => by
  rw [cut_eq f (by have := r.isLt; have := c.isLt; omega)]; exact h r c
theorem IsM.column {f A} (h : IsM f A) : Is q 6 (fun r => f (5 * r)) (column A) := fun r => by
  have e : row (ShortLived.column A) r = A r 0 := funext fun k => by simp only [row, ShortLived.column, (parts r k).1, (parts r k).2]
  rw [e]; exact h r 0
/-- The vector with 1 at its first place. -/
theorem is_single : Is q 5 (fun r => poly q fun x => cond (Nat.beq (Nat.add r x) 0) 1 0) (Pi.single 0 1) := fun r =>
  has_poly hq fun k => by
    have : finProdFinEquiv (r, k) = 0 ↔ r.val + k.val = 0 := by
      rw [Fin.ext_iff, finProdFinEquiv_apply_val]; dsimp only; simp only [Fin.val_zero]; omega
    simp only [row, Pi.single_apply, Bool.cond_eq_ite, Nat.beq_eq, Nat.add_eq, this]
    split_ifs <;> simp

/-! ## Rounding -/
def encN (b x : ℕ) : ℕ := Nat.div (Nat.add (Nat.mul (2 ^ (b + 1)) x) q) (2 * q)
def decN (b x : ℕ) : ℕ := Nat.div (Nat.add (Nat.mul (2 * q) x) (2 ^ b)) (2 ^ (b + 1))
def upN (x : ℕ) : ℕ := Nat.mul (Nat.div (Nat.add x 4095) 8192) 8192
theorem Is.enc {b f w} (hb : b ≤ 23) (h : Is q 6 f w) : Is (2 ^ b) 6 (fun r => one (2 ^ b) (encN b) (f r)) (enc b w) :=
  h.map ⟨by positivity, Nat.pow_le_pow_right two_pos hb⟩ fun _ => rfl
theorem Is.dec {b f} {x : Pad b} (h : Is (2 ^ b) 6 f x) : Is q 6 (fun r => one q (decN b) (f r)) (dec x) := h.map hq fun _ => rfl
theorem Is.up {f t} (h : Is q 6 f t) : Is q 6 (fun r => one q upN (f r)) (scaleUp (high t)) := h.map hq fun i => by
  have l : (t i).val < 8380417 := ZMod.val_lt _
  have e : (high t i).val = ((t i).val + 4095) / 8192 := by
    simp only [high_form, modpm, Fin.val_ofNat]; split_ifs <;> omega
  simp only [scaleUp, e, upN, Nat.mul_eq, Nat.add_eq]
  rw [Nat.cast_mul]; rfl
def highN (x : ℕ) : ℕ := Nat.mod (Nat.div (Nat.add x 261887) 523776) 16
def lowN (x : ℕ) : ℕ := now (Nat.mod x 523776) fun r =>
  Nat.add (cond (Nat.ble r 261888) r (Nat.sub 523776 r)) (cond (Nat.ble 8118529 x) 1 0)
theorem highN_eq (x : Fq) : useHint false x = (highN x.val : ℕ) := by
  have l : x.val < 8380417 := ZMod.val_lt _
  have e : (decompose x).1 = (highN x.val : ℕ) := by
    show _ = (((x.val + 261887) / 523776 % 16 : ℕ) : ℤ)
    simp only [decompose_form, modpm, q]; split_ifs <;> omega
  simp only [useHint_form, Bool.false_eq_true, if_false, e, Int.cast_natCast]
theorem lowN_eq (x : Fq) : |(decompose x).2| = lowN x.val := by
  have l : x.val < 8380417 := ZMod.val_lt _
  rw [lowN, now_eq, Int.abs_eq_natAbs]
  simp only [decompose_form, modpm, q, Bool.cond_eq_ite, Nat.ble_eq, Nat.add_eq, Nat.sub_eq, show ∀ a b, Nat.mod a b = a % b from fun _ _ => rfl]
  split_ifs <;> omega

/-! ## Steering -/
def scoreN (R x : ℕ) : ℕ := now (Nat.sub (Nat.add R (lowN x)) 261888) fun y => Nat.mul y y
theorem Is.score {f w} (h : Is q 6 f w) (R : ℕ) : score R w = (Packed.total 6 (scoreN R) f : ℕ) := by
  rw [h.total, ShortLived.score, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [scoreN, now_eq, lowN_eq, Nat.mul_eq, Nat.cast_mul, sq]
  simp only [Nat.add_eq, Nat.sub_eq]
  congr 1 <;> omega
/-- The shift that the rule picks, for the matrix A and the sum W. -/
noncomputable def pickN (R : ℕ) (A W : ℕ → ℕ) : ℕ :=
  tab 16 (fun κ => total 6 (scoreN R) fun r => add q (W r) (fold q (mono q κ * A (5 * r)))) fun s =>
    (((List.finRange 16).argmin fun κ => (s κ.val : ℤ)).getD 0).val
theorem IsM.pick {f g A W} (hA : IsM f A) (hW : Is q 6 g W) (R : ℕ) : pickN R f g = (pick R A W).val := by
  rw [pickN, tab_eq, ShortLived.pick]
  refine congrArg (fun s : Fin 16 → ℤ => (((List.finRange 16).argmin s).getD 0).val) (funext fun κ => ?_)
  have e : (κ.val : ZMod 512).val = κ.val := ZMod.val_cast_of_lt (κ.isLt.trans (by decide))
  rw [cut_eq _ κ.isLt, (hW.add hq (hA.column.rot hq κ.val)).score, e]

/-! ## Hints and sizes -/
noncomputable def hintsN (u v : ℕ → ℕ) : ℕ :=
  total 6 id fun r => two 2 (fun x y => cond (Nat.beq (highN x) (highN y)) 0 1) (u r) (v r)
theorem Is.hints {f g u v} (h : Is q 6 f u) (h' : Is q 6 g v) : weight (makeHint (v - u) u) = hintsN f g := by
  have k := h.zip (m := 2) (φ := fun x y => cond (Nat.beq (highN x) (highN y)) 0 1)
    (w := fun i => if makeHint (v - u) u i then 1 else 0) (by decide) h' fun i => by
      have l (x) : highN x < 16 := Nat.mod_lt _ (by decide)
      have : (highN (u i).val : ZMod 16) = highN (v i).val ↔ highN (u i).val = highN (v i).val := by
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (l _), Nat.mod_eq_of_lt (l _)]
      simp only [makeHint_form, add_sub_cancel, highBits_form, highN_eq, Bool.cond_eq_ite, Nat.beq_eq, ne_eq, this, decide_eq_true_eq]
      split_ifs <;> simp
  rw [hintsN, k.total, weight, card_filter]
  exact sum_congr rfl fun i _ => by split_ifs <;> rfl
/-- The number of values of size B or more. -/
noncomputable def farN (n B : ℕ) (f : ℕ → ℕ) : ℕ := total n (fun x => cond (Nat.blt x B || Nat.blt (Nat.sub q x) B) 0 1) f
theorem Is.small {f} {v : Vec n Fq} (h : Is q n f v) {B : ℕ} (hB : 0 < B) : size (centred v) < B ↔ farN n B f = 0 := by
  rw [farN, h.total, sum_eq_zero_iff, size_lt_iff hB]
  refine forall_congr' fun i => ?_
  simp only [centred, ZMod.valMinAbs_natAbs_eq_min, Bool.cond_eq_ite, Bool.or_eq_true, Nat.blt_eq, Nat.sub_eq, mem_univ, true_implies,
    min_lt_iff, ite_eq_left_iff, one_ne_zero, imp_false, not_not]
end ShortLived.Packed
