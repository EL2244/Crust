import Nilas.Proof.URows
/-! # Theorem B of proofs/nilas.md at the rows, with numbers, for any identity scheme

The steps are those of `Nilas.Proof.URows`, where the identity keys are ML-DSA-65 on ideal draws. -/
set_option exponentiation.threshold 16000
noncomputable section
namespace Refine.Nilas.AnyKeys
open Common ShortLived ShortLived.Rows _root_.Nilas _root_.Nilas.U _root_.Nilas.Rows Finset Real

variable {w : Row} (hw : w ∈ rows) (T : ℕ) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (n R U : ℕ)
  (𝒜 : Adversary (rowParams w T) I)
variable (w) in
def lattice : ℝ :=
  ∑ u ∈ range U, max 0 (Many.mlweG Many.sigma0 (Many.toKeyT w.widths Many.sigma0 U u (toCoreU _ _ U n none u 𝒜))) +
    ∑ g ∈ (groups n).filter (·.2 ≤ R), World.rom.stmsis65 (Many.toSisMany w.widths U (toCoreU _ _ U n (some g) 0 𝒜).out)
omit [Inhabited I.Sig] in
theorem lattice_nonneg : 0 ≤ lattice w T I n R U 𝒜 :=
  add_nonneg (sum_nonneg fun _ _ => le_max_left _ _) (sum_nonneg fun _ _ => stmsis_nonneg _)
include hw in
omit [Inhabited I.Sig] in
/-- The lattice terms, with their factors and small terms as numbers. -/
theorem lattices_le (hU : U ≤ 2 ^ 40) {set e hash f : ℝ} (h1 : set ≤ e) (e0 : 0 ≤ e) (h2 : hash ≤ f) (f0 : 0 ≤ f) :
    lattices (rowParams w T) I U w.widths Many.sigma0 (1 / 2 ^ 77) n R 𝒜 set hash ≤
      (1 + 1 / 2 ^ 23) * AnyKeys.lattice w T I n R U 𝒜 + U * (2 * e) + R * n * (1.01 / 2 ^ 150) + n * (129 * (1 / 2 ^ 600 + f)) := by
  have hc : (signer (rowParams w T)).cap ≤ 4640 := cap_le w hw
  have c3 : (U : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hU
  have n0 : (0 : ℝ) ≤ R * n := by positivity
  have pl : Ladder.World.plantLoss World.rom ≤ 1 / 2 ^ 190 := Ladder.Main.plantedSize.2.1
  have pl0 : 0 ≤ Ladder.World.plantLoss World.rom := ENNReal.toReal_nonneg
  unfold lattices AnyKeys.lattice
  generalize hS : Many.stepFactor (signer (rowParams w T)) (1 / 2 ^ 77) = s
  generalize hP : Many.preFactor (signer (rowParams w T)) (1 / 2 ^ 77) = p
  have fac : ∀ k ≤ 2 ^ 40, 0 ≤ p ∧ 1 ≤ s ∧ s ^ k ≤ 1 + 1 / 2 ^ 23 ∧ s ^ k * p ≤ 1 + 1 / 2 ^ 23 := fun k hk =>
    hS ▸ hP ▸ Many.factors_of _ hc hk
  have one : ∀ (u : ℕ) (x : ℝ), s ^ (U - 1 - u) * (set + p * x) ≤ (1 + 1 / 2 ^ 23) * max 0 x + 2 * e := fun u x => by
    obtain ⟨f0, f1, f2, f3⟩ := fac (U - 1 - u) (by omega)
    have z : 0 ≤ s ^ (U - 1 - u) := pow_nonneg (by linarith) _
    have a := mul_le_mul_of_nonneg_left h1 z
    have a' := mul_le_mul_of_nonneg_right f2 e0
    have b := mul_le_mul_of_nonneg_left (le_max_right 0 x) (mul_nonneg z f0)
    have c := mul_le_mul_of_nonneg_right f3 (le_max_left 0 x)
    rw [mul_add, ← mul_assoc]
    linarith
  have s1 := sum_le (U := U) (fun u => max 0 (Many.mlweG Many.sigma0
    (Many.toKeyT w.widths Many.sigma0 U u (toCoreU _ _ U n none u 𝒜)))) (1 + 1 / 2 ^ 23) (2 * e) fun u => one u _
  have small : (U : ℝ) * Ladder.World.plantLoss World.rom ≤ 1 / 2 ^ 150 :=
    calc _ ≤ (2 ^ 40 * (1 / 2 ^ 190) : ℝ) := by gcongr
      _ = _ := by norm_num
  have tiny : (U : ℝ) ^ 2 / 2 ^ 15357 ≤ 1 / 2 ^ 600 := by
    have b : (U : ℝ) ^ 2 / 2 ^ 15357 ≤ (2 ^ 40) ^ 2 / 2 ^ 15357 := by gcongr
    refine b.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have m0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have s2 : ∑ g ∈ (groups n).filter (·.2 ≤ R), (World.rom.stmsis65 (Many.toSisMany w.widths U (toCoreU _ _ U n (some g) 0 𝒜).out) +
      U * Ladder.World.plantLoss World.rom) + 128 * n * (U ^ 2 / 2 ^ 15357 + hash) ≤
      ∑ g ∈ (groups n).filter (·.2 ≤ R), World.rom.stmsis65 (Many.toSisMany w.widths U (toCoreU _ _ U n (some g) 0 𝒜).out) +
        R * n * (1 / 2 ^ 150) + 128 * n * (1 / 2 ^ 600 + f) := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    exact add_le_add (add_le_add le_rfl (mul_le_mul (card_groups n R) small (by positivity) n0))
      (mul_le_mul_of_nonneg_left (add_le_add tiny h2) (by positivity))
  obtain ⟨-, f1, f2, -⟩ := fac U hU
  have y0 : 0 ≤ ∑ g ∈ (groups n).filter (·.2 ≤ R), World.rom.stmsis65 (Many.toSisMany w.widths U (toCoreU _ _ U n (some g) 0 𝒜).out) :=
    sum_nonneg fun _ _ => stmsis_nonneg _
  have s3 := (mul_le_mul_of_nonneg_left s2 (pow_nonneg (by linarith) U)).trans
    (mul_le_mul_of_nonneg_right f2 (add_nonneg (add_nonneg y0 (by positivity)) (by positivity)))
  have nf : 0 ≤ (n : ℝ) * (1 / 2 ^ 600 + f) := by positivity
  generalize (1 / 2 ^ 600 + f : ℝ) = z at *
  nlinarith

include hw in
theorem classical_le {q qS m qI : ℕ} (hN : calls (rowParams w T) n q qS m qI ≤ 2 ^ 128) (hU : U ≤ 2 ^ 40) :
    _root_.Nilas.U.classicalSide (rowParams w T) I U w.widths Many.sigma0 (1 / 2 ^ 77) (16 / 2 ^ 1000) n R q qS m qI 𝒜 ≤
      outside (rowParams w T) I n m 𝒜 + (1 + 1 / 2 ^ 23) * AnyKeys.lattice w T I n R U 𝒜 + 1 / 2 ^ 203 + R * n / 2 ^ 149 + n / 2 ^ 240 := by
  have hm : m ≤ calls (rowParams w T) n q qS m qI := by unfold calls; nlinarith [Nat.zero_le (T * qI), Nat.zero_le (m * qI)]
  simp only [_root_.Nilas.U.classicalSide]
  generalize calls (rowParams w T) n q qS m qI = N at *
  obtain ⟨h0, h1⟩ := Steps.handles_le hw T U
  have c0 : (rowParams w T).cap ≤ 4640 := cap_le w hw
  have c1 := cap_row hw T
  have c2 : (N : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hN
  have c4 : (U : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hU
  have c5 : handles (rowParams w T) U ≤ 2 ^ 40 * 4641 := by linarith
  have n0 : (0 : ℝ) ≤ R * n := by positivity
  have mc : ∀ k ≤ 2 ^ 128, (Many.calls (signer (rowParams w T)) U N k : ℝ) ≤ 2 ^ 132 := fun k hk => by
    have : U * (6 * (rowParams w T).cap + 2) ≤ 2 ^ 40 * (6 * 4640 + 2) := Nat.mul_le_mul hU (by omega)
    have : Many.calls (signer (rowParams w T)) U N k ≤ 2 ^ 132 := by
      show N + U * (6 * (rowParams w T).cap + 2) + 8 * k + 4 ≤ _
      omega
    exact_mod_cast this
  have m1 := mc 0 (by norm_num)
  have m2 := mc m (hm.trans hN)
  have e1 : (N * (2 * N + handles (rowParams w T) U) / 2 ^ 512 : ℝ) ≤ 2 ^ 128 * (2 * 2 ^ 128 + 2 ^ 40 * 4641) / 2 ^ 512 := by gcongr
  have e2 : (handles (rowParams w T) U * (N + handles (rowParams w T) U) / 2 ^ 384 : ℝ) ≤
      2 ^ 40 * 4641 * (2 ^ 128 + 2 ^ 40 * 4641) / 2 ^ 384 := by gcongr
  have e3 : ((rowParams w T).cap * (2 * Many.calls (signer (rowParams w T)) U N 0 + 4 * (rowParams w T).cap + 4) *
      (16 / 2 ^ 1000) : ℝ) ≤ 1 / 2 ^ 800 :=
    calc _ ≤ (4640 * (2 * 2 ^ 132 + 4 * 4640 + 4) * (16 / 2 ^ 1000) : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  have e4 : ((Many.calls (signer (rowParams w T)) U N m : ℝ) ^ 2 / 2 ^ 512) ≤ 1 / 2 ^ 248 :=
    calc _ ≤ ((2 ^ 132) ^ 2 / 2 ^ 512 : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  have s := AnyKeys.lattices_le hw T I n R U 𝒜 hU e3 (by positivity) e4 (by positivity)
  have e5 : (R * n : ℝ) * (1.01 / 2 ^ 150) ≤ R * n / 2 ^ 149 := by
    rw [div_eq_mul_one_div (R * n : ℝ)]; exact mul_le_mul_of_nonneg_left (by norm_num) n0
  have e6 : (n : ℝ) * (129 * (1 / 2 ^ 600 + 1 / 2 ^ 248)) ≤ n / 2 ^ 240 := by
    rw [div_eq_mul_one_div (n : ℝ)]; exact mul_le_mul_of_nonneg_left (by norm_num) (Nat.cast_nonneg _)
  linarith

include hw in
theorem quantum_le {q d h qS m qI C N : ℕ} (hC : h + own (rowParams w T) n qS m qI + 30000 * (U + 1) ≤ C) (hN : q + C ≤ N)
    (hd : d ≤ q) (hU : U ≤ 2 ^ 40) (hN' : N ≤ 2 ^ 256) :
    _root_.Nilas.U.rulesSide (rowParams w T) I U w.widths Many.sigma0 (1 / 2 ^ 77) (16 / 2 ^ 1000) n R qS m qI 𝒜 (Rules.quantum q d h) ≤
      outside (rowParams w T) I n m 𝒜 + 1.002 * AnyKeys.lattice w T I n R U 𝒜 + N ^ 3 / 2 ^ 505 + U * (d + 1) * N / 2 ^ 359 +
        R * n / 2 ^ 149 + n * ((d + C) * N ^ 2) / 2 ^ 496 := by
  simp only [_root_.Nilas.U.rulesSide]
  generalize own (rowParams w T) n qS m qI = o at *
  have hN0 : q + h + o ≤ N := by omega
  obtain ⟨h0, h1⟩ := Steps.handles_le hw T U
  generalize handles (rowParams w T) U = H at *
  have k0 : (rowParams w T).cap ≤ 4640 := cap_le w hw
  have uc : U * (rowParams w T).cap ≤ U * 4640 := Nat.mul_le_mul_left _ k0
  have c1 := cap_row hw T
  have c0 : (0 : ℝ) ≤ (rowParams w T).cap := Nat.cast_nonneg _
  have c2 : (q + h + o : ℝ) ≤ 2 ^ 256 := by exact_mod_cast hN0.trans hN'
  have c3 : (U : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hU
  have c4 : (40 : ℝ) ≤ N := by exact_mod_cast (show 40 ≤ N by omega)
  have c5 : (U : ℝ) ≤ N := by exact_mod_cast (show U ≤ N by omega)
  have c6 : (o : ℝ) ≤ N := by exact_mod_cast (show o ≤ N by omega)
  have u0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have n0 : (0 : ℝ) ≤ R * n := by positivity
  have n3 : (64000 : ℝ) ≤ N ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) c4 3)
  have dN : (0 : ℝ) ≤ U * d * N := by positivity
  have uN : (U * 40 : ℝ) ≤ U * N := by gcongr
  have g1 := factor_le (d := d) hN0
  have g2 := collide_le hN0 hd
  have g3 : (Rules.quantum q d h).hideX 1 o (H / 2 ^ 384) ^ 2 ≤ 4 * (d * N * (U * 4641 / 2 ^ 384)) :=
    (hideX_sq hN0 (by positivity)).trans (by gcongr)
  have g3' : 0 ≤ (Rules.quantum q d h).hideX 1 o (H / 2 ^ 384) := by simp only [Rules.quantum, Gains.quantum]; positivity
  have g4 : (Rules.quantum q d h).hideE 1 o (H / 2 ^ 384) ≤ N * (U * 4641 / 2 ^ 384) :=
    (hideE_le hN0 (by positivity)).trans (by gcongr)
  have g5 : (o * H / 2 ^ 512 : ℝ) ≤ N * (U * 4641) / 2 ^ 512 := by gcongr
  have g6 : ∀ X ≤ 2 ^ 60, ((Rules.quantum q d h).under (fun k => max k 2) o).set 1 X (rowParams w T).cap
      ((rowParams w T).cap * (16 / 2 ^ 1000)) ≤ 2 * (1 / 2 ^ 361) := fun X hX => by
    have : (X : ℝ) ≤ 2 ^ 60 := by exact_mod_cast hX
    refine set_le (d := d) (k := max 1 2) (s := 2 ^ 260) ?_ (by positivity) (by positivity) ?_ (by norm_num)
    · have : (0 : ℝ) ≤ o := Nat.cast_nonneg _
      rw [show max 1 2 = 2 from rfl]
      push_cast; linarith
    · calc _ ≤ (2 : ℝ) ^ 260 * (4640 * (16 / 2 ^ 1000)) := by gcongr
        _ ≤ _ := by norm_num
  have g7 : H ^ 2 / 2 ^ 385 ≤ U * 4641 * (N * 4641) / 2 ^ 385 := by
    rw [sq]; gcongr; linarith
  have g8 : ((rowParams w T).cap * (U * (rowParams w T).cap) * (16 / 2 ^ 1000) : ℝ) ≤ 1 / 2 ^ 800 :=
    calc _ ≤ (4640 * (2 ^ 40 * 4640) * (16 / 2 ^ 1000) : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  have hX : h + (5 * U * (rowParams w T).cap + 2 + 1 * o) ≤ C := by nlinarith
  have D0 : (0 : ℝ) ≤ (d + C) * N ^ 2 := by positivity
  have g9 : ((Rules.quantum q d h).under (fun k => max k 2) o).collide 1 (5 * U * (rowParams w T).cap + 2) (1 / 2 ^ 512) +
      max 0 (((Rules.quantum q d h).under (fun k => max k 2) o).search 1 (5 * U * (rowParams w T).cap + 2) (U / 2 ^ 512)) ≤
      381 * ((d + C) * N ^ 2) / 2 ^ 512 := by
    have a := collide_two hX hN hd
    have s := search_two (μ := U / 2 ^ 512) hX hN hd (by positivity) (by omega)
    have s' : (20 * ((d + C) * N * (U / 2 ^ 512)) : ℝ) ≤ 20 * ((d + C) * N * (N / 2 ^ 512)) := by gcongr
    have e : (20 * ((d + C) * N * (N / 2 ^ 512)) : ℝ) = 20 * ((d + C) * N ^ 2) / 2 ^ 512 := by ring
    have t : max 0 ((Rules.quantum q d h).search 2 (5 * U * (rowParams w T).cap + 2 + 1 * o) (U / 2 ^ 512)) ≤
        20 * ((d + C) * N ^ 2) / 2 ^ 512 := max_le (by positivity) (by linarith)
    exact (add_le_add a t).trans (le_of_eq (by ring))
  have p := AnyKeys.lattice_nonneg T I n R U 𝒜
  have nD : (n : ℝ) ≤ n * ((d + C) * N ^ 2) := le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast (show 1 ≤ d + C by omega)) (one_le_pow₀ (by linarith)))
  have m0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  refine (add_le_add le_rfl (root_le (y := (1 + 1 / 2 ^ 23) * AnyKeys.lattice w T I n R U 𝒜 +
    U * (2 * (1 / 2 ^ 800 + 2 * (1 / 2 ^ 361))) + R * n * (1.01 / 2 ^ 150) + n * (129 * (1 / 2 ^ 600 + 381 * ((d + C) * N ^ 2) / 2 ^ 512)) +
    N * (U * 4641 / 2 ^ 384) + 27 * N ^ 3 / 2 ^ 512 + N * (U * 4641) / 2 ^ 512) ?_ (by positivity) g3')).trans ?_
  · exact add_le_add (add_le_add (add_le_add (AnyKeys.lattices_le hw T I n R U 𝒜 hU (add_le_add g8 (g6 _ (by
        have := Nat.mul_le_mul hU (show 6 * (rowParams w T).cap + 2 ≤ 27842 by omega)
        have := Nat.mul_le_mul hU k0
        first | omega | (rw [Nat.mul_assoc]; omega))))
      (by positivity) g9 (by positivity)) g4) g1) g5
  have e1 : (n * (129 * (1 / 2 ^ 600 + 381 * ((d + C) * N ^ 2) / 2 ^ 512)) : ℝ) =
      129 / 2 ^ 600 * n + 49149 / 2 ^ 512 * (n * ((d + C) * N ^ 2)) := by ring
  rw [e1]
  linarith
end Refine.Nilas.AnyKeys
