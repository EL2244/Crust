import Gyre.Band.Reshare.Witness
import Gyre.Reshare.Witness.Winnable
/-! # Witness: a move from 17 of 25 to 17 of 25, and the size of the terms there -/
noncomputable section
namespace Gyre.Reshare.Witness
open Common Classical Finset
open Gyre.Engine (Setup Party gyre)
open Gyre.Band.Engine (band)

/-- Fifty parties in two committees of 25, each with threshold 17, bound 8 and eight corrupt members, and dealings of up to `2^18` rows. -/
abbrev fifty : Setup := ⟨50, 25, 8, 2 ^ 18, 51, {j : Fin 50 | j.val % 25 < 8}, fun r _ => r.getD 0⟩
def old : Committee fifty := ⟨{j : Fin 50 | j.val < 25}, fun j => ((j.val + 1 : ℕ) : Fq), 17, 8⟩
def new : Committee fifty := ⟨{j : Fin 50 | 25 ≤ j.val}, fun j => ((j.val + 1 : ℕ) : Fq), 17, 8⟩
theorem points (s : Finset (Party fifty)) : Set.InjOn (fun j : Party fifty => ((j.val + 1 : ℕ) : Fq)) s ∧
    ∀ j ∈ s, ((j.val + 1 : ℕ) : Fq) ≠ 0 := by
  refine ⟨fun i _ j _ h => Fin.ext ?_, fun j _ => cast_ne (by omega) (by have : j.val < 50 := j.isLt; omega)⟩
  have hi : i.val < 50 := i.isLt
  have hj : j.val < 50 := j.isLt
  have := cast_inj (by omega) (by omega) h
  omega
theorem old_ok : old.Ok := ⟨show #({j : Fin 50 | j.val < 25} : Finset (Fin 50)) ≤ 25 by decide, show 2 * 8 + 1 ≤ 17 by decide,
  show 17 ≤ #({j : Fin 50 | j.val < 25} : Finset (Fin 50)) by decide, le_rfl, points _⟩
theorem new_ok : new.Ok := ⟨show #({j : Fin 50 | 25 ≤ j.val} : Finset (Fin 50)) ≤ 25 by decide, show 2 * 8 + 1 ≤ 17 by decide,
  show 17 ≤ #({j : Fin 50 | 25 ≤ j.val} : Finset (Fin 50)) by decide, le_rfl, points _⟩
theorem old_fit : old.Fit := show #(({j : Fin 50 | j.val % 25 < 8} : Finset (Fin 50)) ∩ univ.filter (·.val < 25)) ≤ 8 by decide
theorem new_fit : new.Fit := show #(({j : Fin 50 | j.val % 25 < 8} : Finset (Fin 50)) ∩ univ.filter (25 ≤ ·.val)) ≤ 8 by decide
theorem honest_old : #(honest old) = 17 := show #(({j : Fin 50 | j.val < 25} : Finset (Fin 50)) \ univ.filter (·.val % 25 < 8)) = 17 by decide
theorem honest_new : #(honest new) = 17 := show #(({j : Fin 50 | 25 ≤ j.val} : Finset (Fin 50)) \ univ.filter (·.val % 25 < 8)) = 17 by decide
theorem roomy_old {r v : ℕ} (h : r ≤ 2 ^ 18) (hv : v ≤ r * 9) : Roomy old r v :=
  ⟨old_ok, honest_old.ge, honest_old.le.trans (show 17 ≤ 17 + 8 by decide), fun _ _ => by
    rw [honest_old]; exact hv.trans_eq (congrArg (· * 9) (min_eq_right h).symm)⟩
theorem roomy_new {r v : ℕ} (h : r ≤ 2 ^ 18) (hv : v ≤ r * 9) : Roomy new r v :=
  ⟨new_ok, honest_new.ge, honest_new.le.trans (show 17 ≤ 17 + 8 by decide), fun _ _ => by
    rw [honest_new]; exact hv.trans_eq (congrArg (· * 9) (min_eq_right h).symm)⟩
/-- The premises of the witnesses that reshare and sign hold at these committees, for both settings of the masks. -/
theorem roomy_fifty : Roomy old 1610 14488 ∧ Roomy old 1138 (1280 * new.f) ∧ Roomy new 15558 140021 ∧ Roomy new 17634 158703 ∧
    old.Fit ∧ new.Fit ∧ 2 * #(honest old) + #(honest new) ≤ fifty.procs :=
  ⟨roomy_old (by norm_num) (by norm_num), roomy_old (by norm_num) (show 1280 * 8 ≤ 1138 * 9 by norm_num),
    roomy_new (by norm_num) (by norm_num), roomy_new (by norm_num) (by norm_num), old_fit, new_fit,
    by rw [honest_old, honest_new]⟩
/-- Both games can be won at this size, by a forger that plays one key generation and names a signature. -/
theorem winnable_fifty (H E) (m : Bytes) :
    (∃ (𝒜 : Adversary fifty) (NG N : ℕ), 0 < (World.plain H E).Pr (game gyre H E NG N 𝒜)) ∧
    ∃ (𝒜 : Adversary fifty) (NG N : ℕ), 0 < (World.plain H E).Pr (game band H E NG N 𝒜) :=
  let ⟨_, _, NG, N, _, h⟩ := winnable Engine.gyreGood H E old 1610 roomy_fifty.1 old_fit (by rw [honest_old]; decide) m
  let ⟨_, _, NG', N', _, h'⟩ := winnable Band.Engine.good H E old 1610 roomy_fifty.1 old_fit (by rw [honest_old]; decide) m
  ⟨⟨_, NG, N, h⟩, _, NG', N', h'⟩

set_option exponentiation.threshold 600 in
/-- With committees of up to 25 members and bounds up to 8, luck is under `2^-328`, `2^-325` and `2^-322` at `2^18`, `2^21` and `2^24` rows. -/
theorem luck_at25 (p : Setup) (hT : p.T = 25) (hf : p.f = 8) : (p.rows ≤ 2 ^ 18 → luck p ≤ 1 / 2 ^ 328) ∧
    (p.rows ≤ 2 ^ 21 → luck p ≤ 1 / 2 ^ 325) ∧ (p.rows ≤ 2 ^ 24 → luck p ≤ 1 / 2 ^ 322) := by
  have c : Nat.choose 25 (min (8 + 2) (25 / 2)) = 3268760 := by decide +kernel
  refine ⟨fun hr => ?_, fun hr => ?_, fun hr => ?_⟩ <;> replace hr := (Nat.cast_le (α := ℝ)).2 hr <;> unfold luck <;>
    rw [hT, hf, c, div_le_div_iff₀ (by unfold q; positivity) (by positivity)] <;> unfold q <;> push_cast at hr ⊢ <;> nlinarith
set_option exponentiation.threshold 600 in
/-- The same at 17 of 25 with one committee, for `2^21` rows. -/
theorem engine_at25 (p : Setup) (hN : p.N = 25) (hT : p.T = 17) (hf : p.f = 8) (hr : p.rows ≤ 2 ^ 21) : Engine.luck p ≤ 1 / 2 ^ 325 := by
  have r : (p.rows : ℝ) ≤ 2 ^ 21 := by exact_mod_cast hr
  have c : Nat.choose (min (17 + 8) 25) (8 + 2) = 3268760 := by decide +kernel
  unfold Engine.luck
  rw [hN, hT, hf, c, div_le_div_iff₀ (by unfold q; positivity) (by positivity)]
  unfold q
  push_cast
  nlinarith
/-- The rows of a batch of `B ≤ 64` attempts, as the code forms them for `d = m - f`, where `m` parties are listed. They stay within `2^24`, and within
`2^21` at 17 of 25, where `9 ≤ d`. They stay within `2^18` for 16 attempts with short masks, and pass it for 32 attempts with wide masks at `d = 17`. -/
theorem rows_at25 : (∀ Γ ∈ [gyre, band], ∀ B ≤ 64, ∀ d, (1 ≤ d → (2944 + B * Γ.len) ⌈/⌉ d ≤ 2 ^ 24) ∧ (9 ≤ d → (2944 + B * Γ.len) ⌈/⌉ d ≤ 2 ^ 21)) ∧
    (2944 + 16 * gyre.len) ⌈/⌉ 9 ≤ 2 ^ 18 ∧ 2 ^ 18 < (2944 + 32 * band.len) ⌈/⌉ 17 := by
  refine ⟨fun Γ hΓ B hB d => ?_, by decide +kernel, by decide +kernel⟩
  have l : Γ.len ≤ 155759 := by
    rcases List.mem_pair.1 hΓ with rfl | rfl
    exacts [show 137077 ≤ 155759 by decide, le_rfl]
  have := Nat.mul_le_mul hB l
  constructor <;> intro h <;> rw [ceilDiv_le_iff_le_smul (by omega), smul_eq_mul] <;> omega
set_option exponentiation.threshold 600 in
/-- The numbers in `Gyre.Reshare.atRandom` and `Gyre.Band.Reshare.atRandom` at this size, for `2^24` rows, `2^67` attempts (more than `2^64` signatures take),
`2^128` calls of the hash, `2^100` steps and `2^10` key generations: under `2^-191` with short masks and under `2^-121` with band opening. -/
theorem numbers_at25 (p : Setup) (hT : p.T = 25) (hf : p.f = 8) (hr : p.rows ≤ 2 ^ 24) (NG N qG a : ℕ) (hG : NG ≤ 2 ^ 10)
    (hN : N ≤ 2 ^ 67) (hq : qG ≤ 2 ^ 128) (ha : a ≤ 2 ^ 100) :
    NG * (1 / 2 ^ 202 + N / 2 ^ 394 + N / 2 ^ 299 : ℝ) + (qG + p.T * a) * luck p ≤ 1 / 2 ^ 191 ∧
    NG * (1 / 2 ^ 202 + N / 2 ^ 199 + N / 2 ^ 299 : ℝ) + (qG + p.T * a) * luck p ≤ 1 / 2 ^ 121 := by
  have l := (luck_at25 p hT hf).2.2 hr
  have l0 : 0 ≤ luck p := by unfold luck; positivity
  have g : (NG : ℝ) ≤ 2 ^ 10 := by exact_mod_cast hG
  have n : (N : ℝ) ≤ 2 ^ 67 := by exact_mod_cast hN
  have q' : (qG : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hq
  have a' : (a : ℝ) ≤ 2 ^ 100 := by exact_mod_cast ha
  rw [hT]
  constructor
  · refine le_trans (b := 2 ^ 10 * (1 / 2 ^ 202 + 2 ^ 67 / 2 ^ 394 + 2 ^ 67 / 2 ^ 299) + (2 ^ 128 + ((25 : ℕ) : ℝ) * 2 ^ 100) * (1 / 2 ^ 322))
      (by gcongr) (by norm_num)
  · refine le_trans (b := 2 ^ 10 * (1 / 2 ^ 202 + 2 ^ 67 / 2 ^ 199 + 2 ^ 67 / 2 ^ 299) + (2 ^ 128 + ((25 : ℕ) : ℝ) * 2 ^ 100) * (1 / 2 ^ 322))
      (by gcongr) (by norm_num)
end Gyre.Reshare.Witness
