import MoulinTracked.Proof.Lines35.LayBand
import MoulinTracked.Proof.Lines35.LayTrace
import MoulinTracked.Proof.Lines35.Quad
open MoulinTracked.Proof.Lines35.Quad MoulinTracked.Proof.Lines35.Sharp

open Matrix Finset
open scoped Classical

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 100000

namespace MoulinTracked.Proof.Lines35.Lay

open Moulin.Proof.Renyi MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names MoulinTracked.Proof.Lines35.Sharp MoulinTracked.Proof.Lines35.High MoulinTracked.Proof.Lines35.Quad

def gk {K : Type} [Zero K] [One K] (k : ℕ) : K := if k < 4 then 0 else 1
def gi (P : Point) : ℝ := gk P.1
noncomputable def ov (ζ : Point → Bool) : ℝ := gi ⬝ᵥ sgn ζ
noncomputable def ol (ζ : Fin 93 → Bool) : ℝ := ∑ k : Fin 93, gk k * sgn ζ k

def xi : ℚ := 4073 / 10000
def mu : ℚ := 627 / 5000
def eta : ℚ := 1 / 10
def bb : ℚ := 263339
def cc : ℚ := xi / 1719569
def aa : ℚ := 675840 - tot (fun τ => Quad.pw τ 2) / 5981 ^ 2 + xi
def vq (τ k : ℕ) : ℚ := aw τ k / 5981 - gk k / 89
def cq : ℚ := 21 * ∑ k ∈ range 93, vq 0 k ^ 2 + 13 * ∑ k ∈ range 93, vq 2 k ^ 2
def rq : ℚ := ∑ k ∈ range 93, (21 * vq 0 k + 13 * vq 2 k) ^ 2
def mq : ℚ := 1 * (415589 / 5981 ^ 2) + cc

lemma c_psd : ∀ k < 93, aw 0 k ^ 2 ≤ 14641 ∧ aw 2 k ^ 2 ≤ 14641 ∧
    (5929 - aw 0 k * aw 2 k) ^ 2 ≤ (14641 - aw 0 k ^ 2) * (14641 - aw 2 k ^ 2) := by decide +kernel
lemma c_geo : 0 < eta ∧ 0 ≤ cc ∧ 0 ≤ mu ∧ 2 * 139 * (14641 / 5981 ^ 2) ≤ mu - mq ∧ cq + eta ≤ mu - mq ∧
    (21 + 13 + rq / eta) / 89 ≤ xi - mq := by decide +kernel
lemma c_one : ∀ τ < 3, ∑ k : Fin 93, aw τ k = 5981 ∧ ∀ k < 93, aw τ k ≤ 5981 := by decide +kernel
lemma c_bb : 19321 * ∑ k ∈ range 93, ((Quad.star fun τ => aw τ k * (5981 - aw τ k) : ℤ) / 5981 ^ 2 + cc * gk k) ^ 2 ≤ bb := by
  decide +kernel

lemma gk_sq (k : ℕ) : (gk k : ℝ) * gk k = gk k := by unfold gk; split_ifs <;> norm_num
lemma gk_sum : ∑ k : Fin 93, (gk k : ℝ) = 89 := by
  have h : ∑ k : Fin 93, (gk k : ℤ) = 89 := by decide +kernel
  have := congrArg (Int.cast : ℤ → ℝ) h
  simpa only [gk, Int.cast_sum, apply_ite (Int.cast : ℤ → ℝ), Int.cast_zero, Int.cast_one, Int.cast_ofNat] using this
lemma aw_gk (τ k : ℕ) : (aw τ k : ℝ) * gk k = aw τ k := by unfold aw gk; split_ifs <;> simp
lemma sum_place (f : ℕ → ℝ) : ∑ P : Point, f P.1 = 19321 * ∑ k : Fin 93, f k := by
  simp only [Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  push_cast; ring
lemma gi_gi : gi ⬝ᵥ gi = 1719569 := by
  simp only [dotProduct, gi, gk_sq]
  rw [sum_place gk, gk_sum]; norm_num
lemma aw_sum {τ : ℕ} (h : τ < 3) : ∑ k : Fin 93, (aw τ k : ℝ) / 5981 * gk k = 1 := by
  have := congrArg (Int.cast : ℤ → ℝ) (c_one τ h).1
  push_cast at this
  simp only [div_mul_eq_mul_div, aw_gk, ← sum_div, this]
  norm_num

lemma lines_inj (l : Fin H) (k : Fin 93) (m : Fin H) (j : Fin 93) (hd : dir l = dir m) (e : point l k = point m j) :
    l = m ∧ k = j := by
  obtain rfl : k = j := geo.pos l m k j e
  exact ⟨dir_inj e hd, rfl⟩

lemma gi_sgn (ζ : Point → Bool) (P : Point) : gi P * sgn ζ P ≤ gi P := by unfold gi gk sgn; split_ifs <;> norm_num
lemma gi_sum : ∑ P, gi P = 1719569 := by rw [← gi_gi]; exact sum_congr rfl fun P _ => (gk_sq _).symm

lemma ov_le (ζ : Point → Bool) : ov ζ ≤ 1719569 := (sum_le_sum fun P _ => gi_sgn ζ P).trans gi_sum.le

lemma ol_sum (ζ : Point → Bool) : (35 : ℕ) * ov ζ - 35155 ≤ ∑ l : Fin H, ol fun k => ζ (point l k) := by
  have h := all_le point (fun l : Fin H => dir l) lines_inj (w := fun P => gi P - gi P * sgn ζ P) fun P => sub_nonneg.2 (gi_sgn ζ P)
  have e1 : ∀ l : Fin H, ∑ k, (gi (point l k) - gi (point l k) * sgn ζ (point l k)) = 89 - ol fun k => ζ (point l k) :=
    fun l => by rw [sum_sub_distrib, ← gk_sum]; rfl
  rw [sum_congr rfl fun l _ => e1 l, sum_sub_distrib, sum_sub_distrib, gi_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  have e3 : ∑ P, gi P * sgn ζ P = ov ζ := rfl
  rw [e3] at h
  push_cast at h ⊢
  linarith

lemma qf_lines (x : Point → ℝ) :
    qf (Jm lines av) x = ∑ l, ((∑ k, av l k * x (point l k)) ^ 2 - ∑ k, (av l k * x (point l k)) ^ 2) := by
  rw [qf, Jm, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp only [dotProduct, Nm_mulVec, Em_mulVec, Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => ?_
  rw [pow_two, sum_mul, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by
    show x (point l k) * (av l k * (∑ j, av l j * x (point l j) - av l k * x (point l k))) = _
    ring

def fz (p : ZMod 139) : Fin 139 := ⟨p.val, ZMod.val_lt p⟩

lemma fz_sum (f : Fin 139 → ℝ) : ∑ p, f (fz p) = ∑ p, f p :=
  ((Fintype.bijective_iff_injective_and_card fz).2 ⟨fun _ _ h => ZMod.val_injective _ (congrArg Fin.val h), by simp⟩).sum_comp f

lemma point_fz (l : Fin H) (k : Fin 93) :
    point l k = (k, fz (ob l + dz (dir l) * cz k), fz (Sharp.oc l + dz (dir l) * dz (dir l) * cz k)) := by
  rw [point_eq]
  refine Prod.ext rfl (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
  · show ((PRO.dirOf l).2 / 139 + (dir l).val * k.val) % 139 = ZMod.val (_ : ZMod 139)
    rw [← ZMod.val_natCast, Nat.cast_add, Nat.cast_mul]; rfl
  · show ((PRO.dirOf l).2 % 139 + (dir l).val * (dir l).val * k.val) % 139 = ZMod.val (_ : ZMod 139)
    rw [← ZMod.val_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]; rfl

def Mixed (a : Fin 35) : Prop := 21 ≤ a.val ∧ a.val < 22
instance : DecidablePred Mixed := fun a => by unfold Mixed; infer_instance

lemma lines_le (z : Point → ℝ) : ∑ l, (∑ k, av l k * z (point l k)) ^ 2 ≤ 1 * (415589 / 5981 ^ 2) * (z ⬝ᵥ z) +
    ((xi - mq : ℚ) * ((gi ⬝ᵥ z) ^ 2 / 1719569) + (mu - mq : ℚ) * (z ⬝ᵥ z - (gi ⬝ᵥ z) ^ 2 / 1719569)) := by
  obtain ⟨η0, -, -, k1, k2, k3⟩ := c_geo
  have key := norm_le (F := ZMod 139) (A := {a // ¬ Mixed a}) (d := fun a => dz a.1) (cx := cz)
    (fun _ _ h => Subtype.ext (dz_inj h)) (fun _ _ h => cz_inj (sub_eq_zero.2 h)) (fun a => a.1.val < 21)
    (v0 := fun k => (aw 0 k : ℝ) / 5981) (v1 := fun k => (aw 2 k : ℝ) / 5981) (g := fun k => gk k) (a := 5929 / 5981 ^ 2)
    (b := (14641 - 5929) / 5981 ^ 2) (m := 89) (n0 := 21) (n1 := 13) (η := eta) (C := cq) (R := rq)
    (ξ := (xi - mq : ℚ)) (μ := (mu - mq : ℚ)) (by norm_num) (by norm_num) (fun k s t => by
      obtain ⟨h1, h2, h3⟩ := c_psd k k.2
      have := psd (a := aw 0 k) (b := aw 2 k) (A := 5929) (T := 14641) (by exact_mod_cast h1) (by exact_mod_cast h2)
        (by exact_mod_cast h3) s t
      calc _ = ((aw 0 k : ℝ) * s + aw 2 k * t) ^ 2 / 5981 ^ 2 := by ring
        _ ≤ _ := (div_le_div_of_nonneg_right this (by norm_num)).trans_eq (by ring))
    (by simp only [gk_sq, gk_sum]) (by norm_num) (aw_sum (by norm_num)) (aw_sum (by norm_num))
    (by exact_mod_cast (by decide +kernel : (univ.filter fun a : {a // ¬ Mixed a} => a.1.val < 21).card = 21))
    (by exact_mod_cast (by decide +kernel : (univ.filter fun a : {a // ¬ Mixed a} => ¬ a.1.val < 21).card = 13))
    (by exact_mod_cast η0) (le_of_eq (by
      simp only [cq, vq, ← Fin.sum_univ_eq_sum_range, gk]; push_cast [apply_ite (Rat.cast : ℚ → ℝ)]; rfl))
    (le_of_eq (by simp only [rq, vq, ← Fin.sum_univ_eq_sum_range, gk]; push_cast [apply_ite (Rat.cast : ℚ → ℝ)]; rfl))
    (by have := rc k1; rw [ZMod.card]; push_cast at this ⊢; linarith) (by exact_mod_cast k2)
    (by have := rc k3; push_cast at this ⊢; exact this) fun k p q => z (k, fz p, fz q)
  have s1 : ∀ f : Point → ℝ, ∑ k, ∑ p, ∑ q, f (k, fz p, fz q) = ∑ P, f P := fun f => by
    simp only [Fintype.sum_prod_type]
    exact sum_congr rfl fun k _ => (sum_congr rfl fun p _ => fz_sum fun q => f (k, fz p, q)).trans
      (fz_sum fun p => ∑ q, f (k, p, q))
  have s2 : ∑ k : Fin 93, gk k * ∑ p, ∑ q, z (k, fz p, fz q) = gi ⬝ᵥ z := by
    simp only [mul_sum]; exact s1 fun P => gi P * z P
  have s3 : ∑ k, ∑ p, ∑ q, z (k, fz p, fz q) ^ 2 = z ⬝ᵥ z := by simp only [pow_two]; exact s1 fun P => z P * z P
  rw [s2, s3, ZMod.card, show ((89 : ℝ) * (139 : ℕ) ^ 2) = 1719569 by norm_num] at key
  have h := lines_sq point (fun l : Fin H => dir l) lines_inj Mixed av (u := 415589 / 5981 ^ 2) (by norm_num) (fun l => by
      rw [av_pow]; exact div_le_div_of_nonneg_right (by exact_mod_cast c_u _ (type_lt l)) (by norm_num)) z
    (I := {a // ¬ Mixed a} × ZMod 139 × ZMod 139) (fun e => (∑ k : Fin 93, (if e.1.1.val < 21 then (aw 0 k : ℝ) / 5981
      else (aw 2 k : ℝ) / 5981) * z (k, fz (e.2.1 + dz e.1.1 * cz k), fz (e.2.2 + dz e.1.1 * dz e.1.1 * cz k))) ^ 2)
    (fun _ => sq_nonneg _) (fun l hl => (⟨dir l, hl⟩, ob l, Sharp.oc l)) (fun l _ m _ h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      obtain ⟨h2, h3⟩ := Prod.mk.inj h2
      have hd : dir l = dir m := congrArg Subtype.val h1
      exact dir_inj (k := 0) (by rw [point_fz, point_fz, hd, h2, h3]) hd) fun l hl => by
      have ht : lineType l = if (dir l).val < 21 then 0 else 2 := by
        rw [Mixed, dir_val] at hl
        rw [dir_val, lineType, typeOf]
        split_ifs <;> first | rfl | omega
      simp only [point_fz, av, ht]
      split_ifs <;> rfl
  rw [show (univ.filter Mixed).card = 1 by decide +kernel] at h
  simp only [Fintype.sum_prod_type (α₁ := {a // ¬ Mixed a}), Fintype.sum_prod_type (α₁ := ZMod 139)] at h
  exact h.trans (add_le_add (le_of_eq (by rw [dotProduct]; push_cast; ring)) key)

theorem form_le (z : Point → ℝ) : qf (Jm lines av) z + cc * (z ⬝ᵥ z) - cc * (gi ⬝ᵥ z) ^ 2 ≤
    mu * (z ⬝ᵥ z - (gi ⬝ᵥ z) ^ 2 / 1719569) := by
  have h1 : qf (Jm lines av) z ≤ ∑ l, (∑ k, av l k * z (point l k)) ^ 2 := by
    rw [qf_lines]; exact sum_le_sum fun l _ => sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _)
  have h3 := lines_le z
  simp only [mq, cc] at h3 ⊢
  push_cast at h3 ⊢
  linarith

lemma aa_eq : qf (Jm lines av) gi + cc * 1719569 = aa := by
  have e : ∀ l : Fin H, (∑ k, av l k * gi (point l k)) ^ 2 - ∑ k, (av l k * gi (point l k)) ^ 2 =
      1 - (Quad.pw (lineType l) 2 : ℝ) / 5981 ^ 2 := fun l => by
    have e1 : ∀ k, av l k * gi (point l k) = av l k := fun k => by
      show (aw _ k : ℝ) / _ * gk k = _
      rw [div_mul_eq_mul_div, aw_gk, av]
    have e2 := aw_sum (type_lt l)
    simp only [div_mul_eq_mul_div, aw_gk] at e2
    simp only [e1]
    rw [av_pow l 2, show ∑ k, av l k = 1 from e2, one_pow]
  rw [qf_lines, sum_congr rfl fun l _ => e l, sum_sub_distrib, sum_tot fun τ => Quad.pw τ 2, sum_const, card_univ, Fintype.card_fin]
  simp only [aa, cc, nsmul_eq_mul]
  push_cast
  ring

lemma bb_le : (Jm lines av *ᵥ gi + (cc : ℝ) • gi) ⬝ᵥ (Jm lines av *ᵥ gi + (cc : ℝ) • gi) ≤ bb := by
  have c0 : (0 : ℝ) ≤ cc := by exact_mod_cast c_geo.2.1
  have g0 : ∀ P, 0 ≤ gi P := fun P => by unfold gi gk; split_ifs <;> norm_num
  have row : ∀ P : Point, (Jm lines av *ᵥ gi) P ≤ (Quad.star fun τ => aw τ P.1 * (5981 - aw τ P.1) : ℤ) / 5981 ^ 2 := fun P => by
    rw [Jm_mulVec, sum_comm, sum_eq_single P.1 (fun k _ hk => sum_eq_zero fun l _ => if_neg fun h => hk (congrArg Prod.fst h))
      (by simp), ← star_cast _ _ (by norm_num)]
    refine le_trans (le_of_eq (sum_congr rfl fun l _ => if_congr Iff.rfl ?_ rfl)) (through
      (fun τ => ((aw τ P.1 * (5981 - aw τ P.1) : ℤ) : ℝ) / 5981 ^ 2) (fun τ hτ => div_nonneg (by
        exact_mod_cast mul_nonneg (aw_nn _ _) (sub_nonneg.2 ((c_one τ hτ).2 _ P.1.2))) (by norm_num)) P.1 P)
    show av l P.1 * (∑ j : Fin 93, (aw _ j : ℝ) / _ * gk j - (aw _ P.1 : ℝ) / _ * gk P.1) = _
    rw [aw_sum (type_lt l), div_mul_eq_mul_div, aw_gk, av]
    push_cast; ring
  have h := rc c_bb
  rw [← Fin.sum_univ_eq_sum_range] at h
  simp only [gk] at h
  push_cast [apply_ite (Rat.cast : ℚ → ℝ)] at h
  refine le_trans ?_ ((sum_place fun k => (((Quad.star fun τ => aw τ k * (5981 - aw τ k) : ℤ) : ℝ) / 5981 ^ 2 + cc * gk k) ^ 2).le.trans h)
  refine sum_le_sum fun P _ => ?_
  rw [← pow_two]
  have r0 : 0 ≤ (Jm lines av *ᵥ gi) P := by
    unfold mulVec dotProduct
    exact sum_nonneg fun R _ => mul_nonneg (Jm_nonneg av_nn P R) (g0 R)
  exact pow_le_pow_left₀ (add_nonneg r0 (mul_nonneg c0 (g0 P))) (add_le_add (row P) le_rfl) 2

def qL (t : ℚ) (n : ℕ) : ℚ :=
  t * (cc * 1796853 - cc * 1719569) + t ^ 2 * (89981 / 1000 + cc ^ 2 * 1796853 - 2 * cc * aa + cc ^ 2 * 1719569 ^ 2) +
    (2 * t) ^ 3 * (1060 / 1000 + 3 * cc * (89981 / 1000) + cc ^ 3 * 1796853) / 6 + c4 (2 * t * mu) n * (2 * t) ^ 4 *
      (961 / 10000 + 4 * cc * (1060 / 1000) + 6 * cc ^ 2 * (89981 / 1000) + cc ^ 4 * 1796853 + 4 * cc ^ 2 * 1719569 * bb +
        2 * cc ^ 2 * aa ^ 2 - 4 * cc ^ 3 * 1719569 ^ 2 * aa + cc ^ 4 * 1719569 ^ 4)

theorem quadLay {t q : ℚ} (n : ℕ) (h0 : 0 ≤ t) (h1 : 2 * t * mu < 1) (hq : qL t n ≤ q) (α : ℝ) :
    avg (fun ζ : Point → Bool => Real.exp (t * (∑ l, (corr l (fun k => ζ (point l k)) ^ 2 - uu l) - cc * ov ζ ^ 2 + cc * 1719569) +
      α * ov ζ)) ≤ Real.exp (q + 1719569 * α ^ 2 / 2) := by
  have t1 := rcl h1
  have t2 := rc hq
  simp only [qL, c4] at t2
  push_cast at t1 t2
  have := quad_lay (α := α) (q := q) Jm_symm (Jm_diag geo) (Jm_nonneg av_nn) (g := gi)
    (fun P => by unfold gi gk; split_ifs <;> simp) (by exact_mod_cast c_geo.2.1) gi_gi (by norm_num) form_le
    (by exact_mod_cast c_geo.2.2.1) (by exact_mod_cast h0) le_rfl t1 n tr2 tr3 tr4 aa_eq bb_le (by
      rw [show (Fintype.card Point : ℝ) = 1796853 by simp only [Fintype.card_prod, Fintype.card_fin]; norm_num]
      exact t2)
  simp only [qf_Jm] at this
  simp only [corr_eq, uu_eq]
  exact this

end MoulinTracked.Proof.Lines35.Lay
