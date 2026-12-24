import Model.Lighter.PoNorm
/-! The terms of a part and the last term. -/
set_option exponentiation.threshold 700
namespace Lighter.Po
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
open Rej.Num Rej.Num.NumSAux Rej.PiecesAux
variable {n : Nat} {U : Nat → Nat → ℝ} {c : Nat → ℝ}
noncomputable def lowK (n : Nat) (U : Nat → Nat → ℝ) (c : Nat → ℝ) (x : Cert) (k : Nat) (y : Nat → ℝ) : ℝ :=
  sumTo (x.R (k + 1)) fun r => piece n U c (k + 1) (2 * r) y
noncomputable def lowF (n : Nat) (U : Nat → Nat → ℝ) (c : Nat → ℝ) (x : Cert) (j : Nat) (y : Nat → ℝ) : ℝ :=
  if j % 80 < x.R (j / 80 + 1) then piece n U c (j / 80 + 1) (2 * (j % 80)) y else 0
theorem low_block (x : Cert) {k : Nat} (h : x.R (k + 1) ≤ 80) (y : Nat → ℝ) : sumTo 80 (fun r => lowF n U c x (k * 80 + r) y) = lowK n U c x k y := by
  rw [lowK, ← sum_cut _ h]
  exact sumTo_congr fun r hr => by rw [lowF, show (k * 80 + r) % 80 = r by omega, show (k * 80 + r) / 80 = k by omega]
theorem low_sum (x : Cert) (a K : Nat) (h : ∀ k, x.R (k + 1) ≤ 80) (y : Nat → ℝ) :
    sumTo (80 * K) (fun j => lowF n U c x (80 * a + j) y) = sumTo K fun k => lowK n U c x (a + k) y := by
  rw [Nat.mul_comm 80 K, sumTo_mul_index]
  exact sumTo_congr fun k _ => by
    rw [← low_block x (h _)]
    exact sumTo_congr fun r _ => by rw [show 80 * a + (k * 80 + r) = (a + k) * 80 + r by omega]
theorem R_far (x : Cert) {k : Nat} (h : x.rows.length ≤ k) : x.R (k + 1) = 0 := by
  rw [Cert.R, Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl
theorem LM_split {M : Nat} (hc : Cut c M) (hM : 160 ≤ M) (x : Cert) (h1 : x.rows.length ≤ x.chern.length) (h2 : x.chern.length ≤ n)
    (hR : ∀ k, x.R (k + 1) ≤ 80) (y : Nat → ℝ) :
    LM n U c M y = 1 + sumTo n (fun k => if x.chern.length + 1 ≤ k + 1 then ek n U c M (k + 1) y else 0)
      + sumTo x.chern.length (fun k => partR n U c (k + 1) (x.R (k + 1)) ((k + 1) * M + 1) y) + sumTo x.rows.length fun k => lowK n U c x k y := by
  have a : sumTo n (fun k => ek n U c M (k + 1) y) = sumTo n (fun k => if x.chern.length + 1 ≤ k + 1 then ek n U c M (k + 1) y else 0)
      + sumTo x.chern.length (fun k => ek n U c M (k + 1) y) := by
    rw [← sum_cut (fun k => ek n U c M (k + 1) y) h2, ← sumTo_add]
    refine sumTo_congr (fun k _ => ?_)
    by_cases h : k < x.chern.length
    · rw [if_pos h, if_neg (by omega)]; grind
    · rw [if_neg h, if_pos (by omega)]; grind
  have b : sumTo x.chern.length (fun k => lowK n U c x k y) = sumTo x.rows.length fun k => lowK n U c x k y :=
    WordsAux.sum_extend _ h1 fun i hi => by rw [lowK, R_far x hi, sumTo_zero]
  rw [LM_eq, a, sumTo_congr (f := fun k => ek n U c M (k + 1) y)
    (g := fun k => partR n U c (k + 1) (x.R (k + 1)) ((k + 1) * M + 1) y + lowK n U c x k y) (fun k _ => by
    rw [ek_eq hc, split_sel (R := x.R (k + 1)) _ (by have := hR k; have : M ≤ (k + 1) * M := Nat.le_mul_of_pos_left M (by omega); omega)]; rfl),
    sumTo_add, b]
  grind
theorem dv_nn (b s : Nat) : 0 ≤ (b : ℝ) / 2 ^ s := div_nn (Noise.cast_nonneg _) (Std.le_of_lt (two_pos' s))
theorem sum_div (n : Nat) (f : Nat → Nat) (s : Nat) : sumTo n (fun j => (f j : ℝ) / 2 ^ s) = ((sumTo n f : Nat) : ℝ) / 2 ^ s := by
  rw [cast_sumTo, Field.div_eq_mul_inv, ← sumTo_mul_right]
  exact sumTo_congr (fun j _ => Field.div_eq_mul_inv _ _)
theorem add_div (a b s : Nat) : (a : ℝ) / 2 ^ s + (b : ℝ) / 2 ^ s = ((a + b : Nat) : ℝ) / 2 ^ s := by
  rw [Noise.cast_add, Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.div_eq_mul_inv, Semiring.right_distrib]
theorem rem_norm (h : Hada n U) {x : Cert} (hc : Coef c x.e x.tail.tl) {M : Nat} (cu : Cut c M) (hM : 160 ≤ M) (g : GSeq)
    (ok : x.restOk n = true) (hR : ∀ k, x.R (k + 1) ≤ 80) {LL : Nat → (Nat → ℝ) → ℝ}
    (hT : NormEv g n 1 (fun N y => LL N y - LM n U c M y) (((1 : Nat) : ℝ) / 2 ^ 300)) :
    NormEv g n 1 (fun N y => LL N y - 1 - sumTo x.rows.length fun k => lowK n U c x k y) ((x.hb : ℝ) / 2 ^ 300) := by
  simp only [Cert.restOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, _⟩, h3⟩, h4⟩, _⟩, _⟩, _⟩, h8⟩, h9⟩ := ok
  have h3 := Nat.le_of_ble_eq_true h3
  have h4 := Nat.le_of_ble_eq_true h4
  have s := normEv_sumTo (g := g) (n := n) (q := 1) (by decide) x.chern.length
    (F := fun k _ => partR n U c (k + 1) (x.R (k + 1)) ((k + 1) * M + 1)) (a := fun k => (((x.chern.getD k (0, 0, 0, 0)).2.2.2 : Nat) : ℝ) / 2 ^ 300)
    (fun k _ => dv_nn _ _) (fun k hk => chern_norm h hc g (by omega) (by omega) h0 h1
      (h8 (x.chern.getD k (0, 0, 0, 0), k) (by
        rw [List.mk_mem_zipIdx_iff_getElem?, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl)) _)
  rw [sum_div] at s
  have a := (hT.add (by decide) (dv_nn _ _) (dv_nn _ _) (many_norm h hc cu g h9))
  rw [add_div] at a
  have b := a.add (by decide) (dv_nn _ _) (dv_nn _ _) s
  rw [add_div] at b
  refine b.congr fun N y => ?_
  rw [LM_split cu hM x h3 h4 hR y]; grind
theorem rat_den {r : Rat} (h0 : 0 ≤ r) : ofRat r * (r.den : ℝ) = ((r.num.toNat : Nat) : ℝ) := by
  rw [← Real.ofRat_natCast, ← Real.ofRat_natCast, ← Real.ofRat_mul]
  congr 1
  have : ((r.num.toNat : Nat) : Int) = r.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 h0)
  rw [← Rat.intCast_natCast r.num.toNat, this]
  have a := Rat.mkRat_self r
  rw [Rat.mkRat_eq_div] at a
  have b := Rat.div_mul_cancel (a := (r.num : Rat)) (b := (r.den : Rat)) (fun h => r.den_nz (Rat.natCast_eq_zero_iff.1 h))
  rwa [a] at b
theorem le_rat {a s : Nat} {r : Rat} (h0 : 0 ≤ r) (h : Cert.le a s r = true) : (a : ℝ) / 2 ^ s ≤ ofRat r := by
  have b := of_ble h
  have d := Noise.cast_pos (K := ℝ) r.den_pos
  have t := two_pos' s
  have e := rat_den h0
  have f : (a : ℝ) / 2 ^ s * 2 ^ s = a := Field.div_mul_cancel (Ne.symm (Std.ne_of_lt t))
  rw [Noise.cast_mul, Noise.cast_mul, cast_pow, Noise.cast_lit 2, ← e, ← f] at b
  generalize (a : ℝ) / 2 ^ s = x at *
  generalize (2 : ℝ) ^ s = w at *
  exact Noise.le_of_mul_le (mul_pos' t d) (by grind)
theorem piece_loc (h : Hada n U) (k m : Nat) {y y' : Nat → ℝ} (e : ∀ i, i < n → y i = y' i) : piece n U c k m y = piece n U c k m y' := by
  rw [piece_eq h, piece_eq h]
  exact sumSub_congr fun J _ => poly_congr 1 n m (fun _ _ _ => rfl) e
end Lighter.Po
