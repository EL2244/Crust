import MoulinTracked.Proof.Lines35.LibPaley
import MoulinTracked.Proof.Lines35.SpecNorm
open MoulinTracked.Proof.Paley

open MeasureTheory Finset Matrix
open scoped Classical

namespace MoulinTracked.Proof.Lines35

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35

theorem lineOf_kept (l : ℕ) (hl : l < H) :
    (lineOf l).1 < 35 ∧ (lineOf l).2.1 < 139 ∧ (lineOf l).2.2 < 139 ∧
      typeOf (lineOf l).1 (lineOf l).2.1 (lineOf l).2.2 ≠ 3 ∧
      number (lineOf l).1 (lineOf l).2.1 (lineOf l).2.2 = l := by
  have hl' : l < 675840 := hl
  have e : (139 : ℕ) ^ 2 = 19321 := by norm_num
  simp only [lineOf, typeOf, number, e]
  generalize hm : (if l < 22 * 19321 - 395 then l else l + 395) = m
  have h1 : (l < 424667 ∧ m = l) ∨ (424667 ≤ l ∧ m = l + 395) := by split_ifs at hm <;> omega
  have h2 : 139 * (m % 19321 / 139) + m % 19321 % 139 = m % 19321 := Nat.div_add_mod _ _
  rw [h2]
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩ <;> split_ifs <;> omega

lemma dirOf_eq (l : ℕ) : PRO.dirOf l = ((lineOf l).1, 139 * (lineOf l).2.1 + (lineOf l).2.2) := by
  have hd : PRO.type2 * PRO.plane - PRO.dropped = 424667 := by decide
  have hp : PRO.plane = 19321 := by decide
  have hdr : PRO.dropped = 395 := by decide
  unfold Prof.dirOf
  rw [hd, hp, hdr]
  simp only [lineOf]
  norm_num
  split_ifs <;> simp only [Prod.mk.injEq, true_and] <;> omega

lemma point_eq (l : Fin H) (k : Fin 93) : point l k = PRO.pt l k := by
  have h2 : (lineOf l).2.2 < 139 := (lineOf_kept l l.2).2.2.1
  have e := dirOf_eq l
  have hf : PRO.f = 139 := rfl
  refine Prod.ext rfl (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
  · show _ = ((PRO.dirOf l).2 / PRO.f + (PRO.dirOf l).1 * k) % PRO.f
    rw [e, hf]
    show ((lineOf l).2.1 + (lineOf l).1 * k) % 139 = _
    rw [show (139 * (lineOf l).2.1 + (lineOf l).2.2) / 139 = (lineOf l).2.1 by omega]
  · show _ = ((PRO.dirOf l).2 % PRO.f + (PRO.dirOf l).1 * (PRO.dirOf l).1 * k) % PRO.f
    rw [e, hf]
    show ((lineOf l).2.2 + (lineOf l).1 ^ 2 * k) % 139 = _
    rw [show (139 * (lineOf l).2.1 + (lineOf l).2.2) % 139 = (lineOf l).2.2 by omega, pow_two]

lemma type_eq (l : Fin H) : lineType l = PRO.kindN l := by
  unfold Prof.kindN
  rw [dirOf_eq]
  have hp : PRO.plane = 19321 := by decide
  have ht2 : PRO.type2 = 22 := by decide
  unfold Prof.kind lineType typeOf
  rw [hp, ht2, show PRO.type0 = 21 from rfl, show PRO.c0 = 1604 from rfl, show PRO.c1 = 0 from rfl,
    show PRO.c2 = 17322 from rfl]
  dsimp only
  split_ifs <;> omega

lemma weight_eq : ∀ t < 3, ∀ k < 93, (if k < 4 then 1 else weight t k) = weightOf t k := by decide +kernel

theorem lines_eq : lines = PRO.lines := by
  have h1 : point = PRO.pt := funext fun l => funext fun k => point_eq l k
  have h2 : (fun (l : Fin H) (k : Fin 93) => if k.val < 4 then (1 : ℤ) else weight (lineType l) k) =
      fun (l : Fin H) (k : Fin 93) => weightOf (PRO.kindN l) k := by
    funext l k
    rw [type_eq]
    exact weight_eq _ (Nat.lt_succ_of_le (PRO_kind l)) k k.2
  unfold lines Prof.lines
  rw [h1, h2]
  rfl

lemma ix_zero : paleyIx 675839 H rfl 0 = none := rfl

lemma ix_succ (i : Fin H) (hi : i.val ≠ 0) : paleyIx 675839 H rfl i = some ((i.val : ZMod 675839) - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j : Fin 675839, j.succ = i := Fin.exists_succ_eq.2 fun (h : i = 0) => hi (by rw [h]; rfl)
  have : paleyIx 675839 H rfl j.succ = some ((ZMod.finEquiv 675839) j) := by
    simp [paleyIx]
  rw [this]
  congr 1
  rw [Fin.val_succ]
  push_cast
  rw [add_sub_cancel_right]
  exact (ZMod.natCast_zmod_val (n := 675839) j).symm

theorem V_eq : V = UPRO := by
  funext i j
  have hc : (Fintype.card (Option (ZMod 675839)) : ℝ) - 1 + 1 ^ 2 = (H : ℕ) := by
    simp [ZMod.card]
  show _ = confMix 1 (paley (ZMod 675839)) (paleyIx 675839 H rfl i) (paleyIx 675839 H rfl j)
  simp only [confMix, hc, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, one_mul,
    EmbeddingLike.apply_eq_iff_eq, V]
  rw [div_eq_inv_mul]
  congr 1
  unfold U
  by_cases hij : i = j
  · subst hij
    by_cases h0 : i.val = 0
    · rw [show i = 0 from Fin.ext h0, ix_zero]; simp [paley]
    · rw [ix_succ i h0]; simp [paley]
  · by_cases h0 : i.val = 0
    · have hj : j.val ≠ 0 := fun e => hij (Fin.ext (h0.trans e.symm))
      rw [if_pos (Or.inr h0), if_neg hij, ix_succ j hj, show i = 0 from Fin.ext h0, ix_zero]
      simp [paley]
    · rw [if_neg (by tauto), if_neg hij, ix_succ i h0]
      by_cases hj : j.val = 0
      · rw [if_pos hj, show j = 0 from Fin.ext hj, ix_zero]; simp [paley]
      · rw [if_neg hj, ix_succ j hj]; simp [paley]

theorem V_flat : Flat V := V_eq ▸ UPRO_flat

lemma rho_sq : rho ^ 2 = 24 / 25 := Real.sq_sqrt (by norm_num)
lemma rho_pos : 0 < rho := Real.sqrt_pos.2 (by norm_num)
lemma rho_lt : rho < 1 := by have := rho_sq; have := rho_pos; nlinarith
lemma sc_pos : 0 < sc := by unfold sc ALPHA; positivity

lemma t_eq (A : Signs) (ξ : Secret) (l : Fin H) : lines.t A ξ l = 2 * phi ℝ A ξ l := by
  have e : ∀ k : Fin 93, (if k.val < 4 then (0 : ℝ) else
      ((if k.val < 4 then (1 : ℤ) else weight (lineType l) k : ℤ) : ℝ) * sgn (A l) k * sgn ξ.1 (point l k)) =
      if k.val < 4 then 0 else (weight (lineType l) k : ℝ) * sg ℝ (A l k) * sg ℝ (ξ.1 (point l k)) := fun k => by
    split_ifs <;> rfl
  have e2 : lines.t A ξ l = (40 * sg ℝ (ξ.2.1 l) + ∑ k : Fin 93,
      if k.val < 4 then sg ℝ (A l k) * sg ℝ (ξ.1 (point l k)) else 0) / 2 * (21 * sg ℝ (ξ.2.2.1 l) + ∑ k : Fin 93,
      if k.val < 4 then (0 : ℝ) else
      ((if k.val < 4 then (1 : ℤ) else weight (lineType l) k : ℤ) : ℝ) * sgn (A l) k * sgn ξ.1 (point l k)) := rfl
  rw [e2, sum_congr rfl fun k _ => e k]
  unfold phi F1 F2
  ring

lemma scale_eq : rho / (√H * √2575222) * 2 = sc := by
  have h1 : (0 : ℝ) < rho / (√H * √2575222) * 2 := by have := rho_pos; positivity
  refine (pow_left_inj₀ h1.le sc_pos.le two_ne_zero).1 ?_
  rw [mul_pow, div_pow, mul_pow, rho_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num), sc, inv_pow,
    Real.sq_sqrt (by unfold ALPHA; positivity)]
  norm_num [ALPHA, H]

theorem law_eq : law = lines.psrc V rho := by
  have : source = lines.src V rho := by
    funext A
    unfold source PLines.src
    congr 1
    funext ξ v
    simp only [x, Pi.smul_apply, smul_eq_mul, Moulin.Proof.Renyi.flip, Matrix.mulVec, dotProduct, V, t_eq, ← scale_eq, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    show _ = rho * (sgn ξ.2.2.2 v * ((U v l : ℝ) / √H * (2 * phi ℝ A ξ l / √2575222)))
    simp only [sgn, sg]
    ring
  unfold law PLines.psrc
  rw [this]

end MoulinTracked.Proof.Lines35
