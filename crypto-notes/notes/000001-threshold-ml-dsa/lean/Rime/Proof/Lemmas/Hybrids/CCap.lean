import Rime.Proof.Lemmas.Hybrids.CMRing
import Rime.Proof.Lemmas.Hybrids.CSoundDefs

open Finset Matrix

set_option maxRecDepth 8000

namespace Rime.Lemmas.Hybrids.C
open Common.Smoothing (nega rmul)
open Rime.Lemmas.SampleInBall (ball)

theorem thm3' (g : Fin 256 → ℝ) {c : Fin 256 → ℤ} (hc : c ∈ ball 49) :
    Q g (cR c) ≤ 49 * g 0 + √(energy c) * √(∑ m ∈ univ.erase 0, g m ^ 2) := by
  have e := Finset.add_sum_erase (s := (univ : Finset (Fin 256))) (a := (0 : Fin 256))
    (f := fun m => rmul (cR c) (conj (cR c)) m * g m) (Finset.mem_univ _)
  rw [corr_all, ← e, rho0, sum_sq_ball hc]
  refine add_le_add (by norm_num) ?_
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

lemma floor_shr (x : ℤ) (k : ℕ) : ((shr x k : ℤ) : ℝ) ≤ (x : ℝ) / 2 ^ k ∧ (x : ℝ) / 2 ^ k < shr x k + 1 := by
  have hd : (0 : ℤ) < 2 ^ k := by positivity
  have e := Int.mul_ediv_add_emod x (2 ^ k)
  have r0 := Int.emod_nonneg x hd.ne'
  have r1 := Int.emod_lt_of_pos x hd
  have hdR : (0 : ℝ) < 2 ^ k := by positivity
  have eR : (x : ℝ) = 2 ^ k * (shr x k : ℝ) + ((x % 2 ^ k : ℤ) : ℝ) := by
    unfold shr; exact_mod_cast e.symm
  have r0R : (0 : ℝ) ≤ ((x % 2 ^ k : ℤ) : ℝ) := by exact_mod_cast r0
  have r1R : ((x % 2 ^ k : ℤ) : ℝ) < 2 ^ k := by exact_mod_cast r1
  rw [eR, le_div_iff₀ hdR, div_lt_iff₀ hdR]
  constructor <;> nlinarith

lemma sum_unitR_sq (p : CheckP) (g : Array ℤ) (frac : ℕ) :
    ∑ m ∈ univ.erase (0 : Fin 256), unitR p g frac m ^ 2 =
      2 * ∑ j ∈ Ico 1 128, ((g.getD j 0 : ℝ) * p.invNominal / 2 ^ (frac + 32)) ^ 2 := by
  set u : ℕ → ℝ := fun j => (g.getD j 0 : ℝ) * p.invNominal / 2 ^ (frac + 32)
  set F : ℕ → ℝ := fun m => if m = 0 then 0 else if m ≤ 127 then u m ^ 2
        else if 129 ≤ m then u (256 - m) ^ 2 else 0 with hF
  have h1 : ∑ m ∈ univ.erase (0 : Fin 256), unitR p g frac m ^ 2 = ∑ m ∈ range 256, F m := by
    rw [← Fin.sum_univ_eq_sum_range F 256, ← Finset.sum_erase_add _ _ (mem_univ (0 : Fin 256))]
    have hF0 : F ((0 : Fin 256) : ℕ) = 0 := by simp only [hF, Fin.val_zero, if_true]
    rw [hF0, add_zero]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : m.1 ≠ 0 := fun h => (mem_erase.1 hm).1 (Fin.ext h)
    simp only [unitR, hm0, if_false, hF]
    split_ifs <;> (try (exfalso; omega)) <;> first | rfl | (rw [neg_sq]) | norm_num
  rw [h1]
  have h2 : ∀ m ∈ range 256, F m =
      (if 1 ≤ m ∧ m ≤ 127 then u m ^ 2 else 0) + (if 129 ≤ m ∧ m ≤ 255 then u (256 - m) ^ 2 else 0) := by
    intro m hm
    have := mem_range.1 hm
    simp only [hF]
    split_ifs <;> (try (exfalso; omega)) <;> (try simp)
  rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite]
  simp only [Finset.sum_const_zero, add_zero]
  have h3 : ∑ x ∈ (range 256).filter (fun m => 1 ≤ m ∧ m ≤ 127), u x ^ 2 = ∑ j ∈ Ico 1 128, u j ^ 2 := by
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext m; simp only [mem_filter, mem_range, mem_Ico]; omega
  have h4 : ∑ x ∈ (range 256).filter (fun m => 129 ≤ m ∧ m ≤ 255), u (256 - x) ^ 2 =
      ∑ j ∈ Ico 1 128, u j ^ 2 := by
    refine Finset.sum_nbij' (fun m => 256 - m) (fun j => 256 - j) ?_ ?_ ?_ ?_ ?_
    · intro m hm; simp only [mem_coe, mem_filter, mem_range, mem_Ico] at hm ⊢; omega
    · intro j hj; simp only [mem_coe, mem_filter, mem_range, mem_Ico] at hj ⊢; omega
    · intro m hm; simp only [mem_coe, mem_filter, mem_range] at hm; omega
    · intro j hj; simp only [mem_coe, mem_Ico] at hj; omega
    · intro m _; rfl
  rw [h3, h4]; ring

lemma capGetD_ofFn {n : ℕ} (f : Fin n → ℤ) {j : ℕ} (hj : j < n) : (Array.ofFn f).getD j 0 = f ⟨j, hj⟩ := by
  simp [Array.getD_eq_getD_getElem?, hj]

lemma abs_le_of_floor {y : ℝ} {U : ℝ} (h1 : U ≤ y) (h2 : y < U + 1) : |y| ≤ |U| + 1 := by
  rw [abs_le]; constructor <;> linarith [le_abs_self U, neg_abs_le U]

lemma sum_sq_floor (U : ℕ → ℤ) (u : ℕ → ℝ) (hcl : ∀ j ∈ Ico 1 128, |u j * 2 ^ 40| ≤ |(U j : ℝ)| + 1) :
    ∑ j ∈ Ico 1 128, u j ^ 2 ≤
      ((√(∑ j ∈ Ico 1 128, (U j : ℝ) ^ 2) + √127) / 2 ^ 40) ^ 2 := by
  set off := ∑ j ∈ Ico 1 128, (U j : ℝ) ^ 2
  set S := ∑ j ∈ Ico 1 128, |(U j : ℝ)|
  have hcs : S ≤ √off * √127 := by
    have := Real.sum_mul_le_sqrt_mul_sqrt (Ico 1 128) (fun j => |(U j : ℝ)|) (fun _ => (1 : ℝ))
    simp only [mul_one, sq_abs, one_pow, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at this
    norm_num at this
    exact this
  have hb : ∀ j ∈ Ico 1 128, u j ^ 2 ≤ ((U j : ℝ) ^ 2 + 2 * |(U j : ℝ)| + 1) / 2 ^ 80 := by
    intro j hj
    have h := hcl j hj
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 40)] at h
    have h' : |u j| ≤ (|(U j : ℝ)| + 1) / 2 ^ 40 := by rw [le_div_iff₀ (by positivity)]; exact h
    have hs : u j ^ 2 ≤ ((|(U j : ℝ)| + 1) / 2 ^ 40) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h' 2
    have e : ((|(U j : ℝ)| + 1) / 2 ^ 40) ^ 2 = ((U j : ℝ) ^ 2 + 2 * |(U j : ℝ)| + 1) / 2 ^ 80 := by
      rw [div_pow, add_sq, sq_abs]; norm_num
    linarith
  have hsum : ∑ j ∈ Ico 1 128, ((U j : ℝ) ^ 2 + 2 * |(U j : ℝ)| + 1) / 2 ^ 80 = (off + 2 * S + 127) / 2 ^ 80 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [off, S]
  have h0 : 0 ≤ off := by positivity
  have e2 : ((√off + √127) / 2 ^ 40) ^ 2 = (off + 2 * (√off * √127) + 127) / 2 ^ 80 := by
    rw [div_pow, add_sq, Real.sq_sqrt h0, Real.sq_sqrt (by norm_num)]; norm_num; ring
  calc ∑ j ∈ Ico 1 128, u j ^ 2 ≤ ∑ j ∈ Ico 1 128, ((U j : ℝ) ^ 2 + 2 * |(U j : ℝ)| + 1) / 2 ^ 80 :=
        Finset.sum_le_sum hb
    _ = (off + 2 * S + 127) / 2 ^ 80 := hsum
    _ ≤ _ := by rw [e2]; gcongr

set_option maxHeartbeats 1000000 in
theorem passes_cap_gen (p : CheckP) (g : Array ℤ) (frac : ℕ) (h8 : 8 ≤ frac) (hE0 : 0 ≤ p.energy)
    (hinv : 0 < p.invNominal) (hp : passes p g frac = true) (c : Fin 256 → ℤ) (hc : c ∈ ball 49)
    (hEc : energy c ≤ p.energy) :
    Q (unitR p g frac) (cR c) ≤ (p.cap + 1) / 2 ^ 30 + (49 + √(254 * p.energy)) / 2 ^ 40 := by
  set unit : Array ℤ := Array.ofFn (n := 128) fun j => shr (g.getD j 0 * p.invNominal) (frac - 8)
  set U : ℕ → ℤ := fun j => unit.getD j 0 with hU
  set u : ℕ → ℝ := fun j => (g.getD j 0 : ℝ) * p.invNominal / 2 ^ (frac + 32) with hu
  have hUj : ∀ j < 128, U j = shr (g.getD j 0 * p.invNominal) (frac - 8) := by
    intro j hj; simp only [hU, unit]; rw [capGetD_ofFn _ hj]
  have hpow : (2 : ℝ) ^ (frac + 32) = 2 ^ (frac - 8) * 2 ^ 40 := by
    rw [← pow_add]; congr 1; omega
  have hclose : ∀ j < 128, (U j : ℝ) ≤ u j * 2 ^ 40 ∧ u j * 2 ^ 40 < U j + 1 := by
    intro j hj
    have := floor_shr (g.getD j 0 * p.invNominal) (frac - 8)
    rw [← hUj j hj] at this
    have e : u j * 2 ^ 40 = ((g.getD j 0 * p.invNominal : ℤ) : ℝ) / 2 ^ (frac - 8) := by
      simp only [hu, hpow]; push_cast; field_simp
    rw [e]; exact this
  simp only [passes, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨-, hroom⟩, hoff⟩ := hp
  set mean := shr (49 * U 0) 10 + 1 with hmeanDef
  set room := p.cap - mean with hroomDef
  set off := ∑ j ∈ (univ : Finset (Fin 128)).erase 0, U j ^ 2 with hoffDef
  have hroomR : (room : ℝ) = p.cap - mean := by rw [hroomDef]; push_cast; ring
  clear_value unit
  refine (thm3' _ hc).trans ?_
  have hu0 : unitR p g frac 0 = u 0 := by simp [unitR, hu]
  rw [hu0, sum_unitR_sq]
  have hmean : 49 * u 0 < mean / 2 ^ 30 + 49 / 2 ^ 40 := by
    have h0 := (hclose 0 (by norm_num)).2
    have := floor_shr (49 * U 0) 10
    have hm : ((mean : ℤ) : ℝ) = (shr (49 * U 0) 10 : ℝ) + 1 := by simp [mean]
    push_cast at this
    have : 49 * (U 0 : ℝ) / 2 ^ 10 < mean := by rw [hm]; exact this.2
    have h40 : (2 : ℝ) ^ 40 = 2 ^ 10 * 2 ^ 30 := by norm_num
    rw [h40] at h0 ⊢
    have hp30 : (0 : ℝ) < 2 ^ 30 := by positivity
    have hp10 : (0 : ℝ) < 2 ^ 10 := by positivity
    rw [div_lt_iff₀ hp10] at this
    have : 49 * u 0 * (2 ^ 10 * 2 ^ 30) < 49 * (U 0 + 1) := by nlinarith
    rw [div_add_div _ _ hp30.ne' (by positivity), lt_div_iff₀ (by positivity)]
    nlinarith
  have hoffR : (off : ℝ) = ∑ j ∈ Ico 1 128, (U j : ℝ) ^ 2 := by
    simp only [off]; push_cast
    refine Finset.sum_nbij' (fun j => j.1) (fun j => if h : j < 128 then ⟨j, h⟩ else 0) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_coe, mem_erase, mem_univ, and_true, mem_Ico] at hj ⊢
      have := j.2; have : j.1 ≠ 0 := fun h => hj (Fin.ext h); omega
    · intro j hj; simp only [mem_coe, mem_Ico] at hj; simp only [mem_coe, mem_erase, mem_univ, and_true]
      rw [dif_pos (by omega)]; intro h; have := congrArg Fin.val h; simp at this; omega
    · intro j _; simp [j.2]
    · intro j hj; simp only [mem_coe, mem_Ico] at hj; simp [show j < 128 by omega]
    · intro j _; rfl
  have hA : ∑ j ∈ Ico 1 128, u j ^ 2 ≤ ((√(off : ℝ) + √127) / 2 ^ 40) ^ 2 := by
    rw [hoffR]
    refine sum_sq_floor U u fun j hj => ?_
    obtain ⟨h1, h2⟩ := hclose j (mem_Ico.1 hj).2
    exact abs_le_of_floor h1 h2
  have hr0 : (0 : ℝ) ≤ room := by exact_mod_cast hroom
  have hfilt : √(2 * p.energy * off : ℝ) < (room + 1) * 2 ^ 10 := by
    have h0 := (floor_shr (2 * p.energy * off) 20).2
    have h2' : shr (2 * p.energy * off) 20 + 1 ≤ room * room := hoff
    have h2 : ((shr (2 * p.energy * off) 20 : ℤ) : ℝ) + 1 ≤ (room : ℝ) * room := by exact_mod_cast h2'
    have h3 : ((2 * p.energy * off : ℤ) : ℝ) < ((room : ℝ) + 1) ^ 2 * 2 ^ 20 := by
      rw [div_lt_iff₀ (by positivity)] at h0
      nlinarith
    push_cast at h3
    have hpos : (0 : ℝ) < (room + 1) * 2 ^ 10 := mul_pos (by linarith) (by norm_num)
    rw [Real.sqrt_lt' hpos]
    nlinarith
  have hE : √(energy c) ≤ √(p.energy : ℝ) := Real.sqrt_le_sqrt hEc
  have hA2 : √(2 * ∑ j ∈ Ico 1 128, u j ^ 2) ≤ √2 * (√(off : ℝ) + √127) / 2 ^ 40 := by
    rw [Real.sqrt_mul (by norm_num), mul_div_assoc]
    gcongr
    rw [show (√(off : ℝ) + √127) / 2 ^ 40 = √(((√(off : ℝ) + √127) / 2 ^ 40) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt hA
  have hE0r : (0 : ℝ) ≤ p.energy := by exact_mod_cast hE0
  set T := √(p.energy : ℝ) * √2 * √127 with hTdef
  have hT : T = √(254 * p.energy) := by
    rw [hTdef, ← Real.sqrt_mul hE0r, ← Real.sqrt_mul (by positivity)]; ring_nf
  have hoff0 : (0 : ℝ) ≤ off := by rw [hoffR]; positivity
  have e1 : √(p.energy : ℝ) * √2 * √(off : ℝ) = √(2 * p.energy * off : ℝ) := by
    rw [← Real.sqrt_mul hE0r, ← Real.sqrt_mul (by positivity)]; ring_nf
  have hX : √(energy c) * √(2 * ∑ j ∈ Ico 1 128, u j ^ 2) ≤ (√(2 * p.energy * off : ℝ) + T) / 2 ^ 40 := by
    calc √(energy c) * √(2 * ∑ j ∈ Ico 1 128, u j ^ 2)
        ≤ √(p.energy : ℝ) * (√2 * (√(off : ℝ) + √127) / 2 ^ 40) :=
          mul_le_mul hE hA2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by rw [← e1, hTdef]; ring
  have hfin : (√(2 * p.energy * off : ℝ) + T) / 2 ^ 40 < ((room : ℝ) + 1) / 2 ^ 30 + T / 2 ^ 40 := by
    have h40 : (2 : ℝ) ^ 40 = 2 ^ 10 * 2 ^ 30 := by norm_num
    have : √(2 * p.energy * off : ℝ) / 2 ^ 40 < ((room : ℝ) + 1) / 2 ^ 30 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity), h40]; nlinarith
    rw [add_div]; linarith
  have hm : (mean : ℝ) = (mean : ℝ) := rfl
  rw [hroomR] at hfin
  rw [← hT]
  have e : (49 + T) / 2 ^ 40 = 49 / 2 ^ 40 + T / 2 ^ 40 := add_div _ _ _
  rw [e]
  linarith [hmean, hX, hfin]

end Rime.Lemmas.Hybrids.C
