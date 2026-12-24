import Common.Smoothing.Main
import RimeCapped.Witness.SmallGrid
import PackedResponses.Main
/-! # The premises are met at rows of full size

The two certified rows of the ramp, at 7 of 10 and 9 of 13 with one signer set as the universe, meet the conditions on moduli, lanes and the least size of the universe, and the premise of
Lemma 1. At 7 of 10 the grid of step 11,904 has a bound N with γ₀ above 0.06, and a run reaches a release. -/
set_option synthInstance.maxSize 2048
noncomputable section
namespace PackedResponses.Witness
open Classical Finset Function Real Common
open scoped ENNReal

abbrev row7 : Row (Fin 7) :=
  ⟨3, 4, 33091, 35, 2 ^ 10 * 12, by norm_num, by norm_num, fun i => (i.val + 1 : ℕ), fun s => (s.val + 8 : ℕ)⟩
abbrev row9 : Row (Fin 9) :=
  ⟨4, 5, 30403, 37, 2 ^ 10 * 60, by norm_num, by norm_num, fun i => (i.val + 1 : ℕ), fun s => (s.val + 10 : ℕ)⟩
theorem row7_fits : row7.Fits := ⟨by norm_num, by norm_num, by norm_num, by
  show Injective (Sum.elim (fun i : Fin 7 => ((i.val + 1 : ℕ) : ZMod 33091)) fun s : Fin 4 => ((s.val + 8 : ℕ) : ZMod 33091))
  decide +kernel, by norm_num, by simp⟩
theorem row9_fits : row9.Fits := ⟨by norm_num, by norm_num, by norm_num, by
  show Injective (Sum.elim (fun i : Fin 9 => ((i.val + 1 : ℕ) : ZMod 30403)) fun s : Fin 5 => ((s.val + 10 : ℕ) : ZMod 30403))
  decide +kernel, by norm_num, by simp⟩
/-- All ten holders as the universe, with T_O = 10. -/
abbrev row10 : Row (Fin 10) :=
  ⟨3, 7, 33091, 35, 2 ^ 10 * 12, by norm_num, by norm_num, fun i => (i.val + 1 : ℕ), fun s => (s.val + 11 : ℕ)⟩
theorem row10_fits : row10.Fits := ⟨by norm_num, by norm_num, by norm_num, by
  show Injective (Sum.elim (fun i : Fin 10 => ((i.val + 1 : ℕ) : ZMod 33091)) fun s : Fin 7 => ((s.val + 11 : ℕ) : ZMod 33091))
  decide +kernel, by norm_num, by simp⟩
theorem plain_fits {p : ℕ} {V : ℝ} (h : 1183 ^ 2 ≤ V) (h' : (1.37 * p) ^ 2 ≤ 32 * V) :
    Draw.Fits ⟨diag √(32 * V) √V, 0, fun _ => 1⟩ p 1 :=
  ⟨Proof.wide_diag (le_sqrt_of_sq_le (by linarith)) (le_sqrt_of_sq_le h) (le_sqrt_of_sq_le h'), fun _ => le_rfl, by simp⟩
/-- **The certified rows fit,** with one signer set as the universe, the variances 32 V and V and no grid. -/
theorem rowsFit : row7.Fits ∧ row9.Fits ∧ Draw.Fits ⟨diag √(32 * 66500000) √66500000, 0, fun _ => 1⟩ row7.p₁ 1 ∧
    Draw.Fits ⟨diag √(32 * 55500000) √55500000, 0, fun _ => 1⟩ row9.p₁ 1 :=
  ⟨row7_fits, row9_fits, plain_fits (by norm_num) (by norm_num), plain_fits (by norm_num) (by norm_num)⟩

/-- **A bound N** for each centre and each second part of at least s steps, so also for the simulated trial. -/
theorem normaliserBound {d : ℕ} {s V : ℝ} (hd : d ∣ 8380416) (hs : 0 < s) (h : (s * d) ^ 2 ≤ V) (V0 : 0 < V) (u : ℝ) (a : Fq) :
    normaliser d √V u a ≤ .ofReal ((1 + Gauss.delta s) / d) := by
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (RimeCapped.normaliser_le hd hs h (a.val + u)))
  have e (x : ℝ) : Smoothing.density √V x = RimeCapped.dens V x := by
    rw [Smoothing.density, RimeCapped.dens, sq_sqrt V0.le, mul_comm (2 * π), sqrt_mul V0.le]
  have sm : Summable fun g : ℤ => RimeCapped.dens V (g - (a.val + u)) := by
    have := (Gauss.summable_rho (sqrt_pos.2 V0) (a.val + u)).div_const √(2 * π * V)
    simp only [Gauss.rho, sq_sqrt V0.le] at this
    exact this
  have nn (x : ℝ) : 0 ≤ RimeCapped.dens V x := div_nonneg (exp_pos _).le (sqrt_nonneg _)
  rw [RimeCapped.normaliser, ENNReal.ofReal_tsum_of_nonneg (fun g => by split_ifs; exacts [nn _, le_rfl])
    (sm.of_nonneg_of_le (fun g => by split_ifs; exacts [nn _, le_rfl]) fun g => by split_ifs; exacts [le_rfl, nn _]),
    ← (Equiv.addLeft (a.val : ℤ)).tsum_eq]
  refine tsum_congr fun x => ?_
  rw [apply_ite ENNReal.ofReal, ENNReal.ofReal_zero, e]
  simp only [Equiv.coe_addLeft, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, add_sub_add_left_eq_sub]
  rfl
/-- **The grid at 7 of 10 fits.** For L = 44 and some matrix, the packed draw on the grid meets the premise of Joined at 0.06 / e_s. -/
theorem gridRowFits : ∃ A, Draw.Fits ⟨diag √(32 * 66500000) √66500000, 0,
    fun y => keep 11904 √66500000 ((1 + 1 / 2 ^ 12) / 11904) A 0 0 y.1⟩ row7.p₁ (0.06 / es) := by
  obtain ⟨A, hA⟩ : ∃ A, Smoothing.Even (1 / 2 ^ 240) 11000 950 A := by
    by_contra c
    have := Smoothing.figures.1 (11000, 950) (by simp)
    rw [Smoothing.Mostly, mean_congr _ (g' := fun _ => 1) fun A _ => ind_pos fun h => c ⟨A, h⟩, mean_const] at this
    exact absurd this (by simpa using one_lt_pow₀ ENNReal.one_lt_two (by norm_num))
  have h1 := Gauss.pi_sq_gt; have h2 := log_two_lt_d9
  have δ := Gauss.delta_le_rpow (s := 0.685) (k := (12 : ℕ)) (by norm_num) (by nlinarith) (by push_cast; nlinarith)
  rw [rpow_neg (by norm_num), rpow_natCast, ← one_div] at δ
  have e0 : 0 ≤ es := by unfold es; norm_num
  have s₁ : 45335 ≤ √(32 * 66500000) := le_sqrt_of_sq_le (by norm_num)
  have s₂ : 1183 ≤ √66500000 := le_sqrt_of_sq_le (by norm_num)
  have := (gridFits √(32 * 66500000) _ (by linarith) s₂).2 33091 44 11904 ((1 + 1 / 2 ^ 12) / 11904) A (le_trans (by norm_num) s₁) rfl (by norm_num)
    (fun a => (normaliserBound (by norm_num) (by norm_num) (show ((0.685 : ℝ) * (11904 : ℕ)) ^ 2 ≤ _ by norm_num) (by norm_num) 0 a).trans
      (ENNReal.ofReal_le_ofReal (by push_cast; gcongr)))
    fun w u a b t => (hA w u (fun i => by linarith [a i]) (fun i => by linarith [b i]) t).trans (by norm_num)
  refine ⟨A, this.1, this.2.1, le_trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ e0)) this.2.2⟩
  refine le_trans (by norm_num) ((Proof.pow_down (x := 1 / 4000) 1536 (by norm_num)).trans (pow_le_pow_left₀ (by norm_num) ?_ _))
  norm_num [q]

/-- **A row on all ten holders fits,** which is a key with one universe. -/
theorem allHolders : row10.Fits ∧ Draw.Fits ⟨diag √(32 * 66500000) √66500000, 0, fun _ => 1⟩ row10.p₁ 1 := ⟨row10_fits, rowsFit.2.2.1⟩

/-- One label, on which all seven signers work. -/
abbrev lab7 : Labels row7 :=
  { Cls := Unit, Lab := Unit, Mask := Unit, workers := fun W => W = univ, W := fun _ => univ, O := fun _ => univ,
    cls := fun _ _ => (), c := fun _ => Pi.single 0 1, mask := fun _ => (), many := by rintro _ rfl; simp }
abbrev set7 : Setting lab7 :=
  ⟨{0, 1, 2}, ⟨{0, 1, 2}, by decide⟩, subset_rfl, 0, {(3, ()), (4, ()), (5, ()), (6, ())}, by decide, 0⟩
/-- The four honest workers respond in turn. -/
def allRespond : Adversary lab7 (List Bool) := do
  let a ← call (.respond () 3); let b ← call (.respond () 4); let c ← call (.respond () 5); let d ← call (.respond () 6)
  pure [a.isSome, b.isSome, c.isSome, d.isSome]
/-- **A run reaches a release.** With three corrupt signers of seven, the premise on shares can be met for each hidden vector, the
condition of the real game has a positive chance, the four honest workers all answer, and the last answer is the release. -/
theorem release (s : Vec 5 ℤ) (y) : let K : Secrets lab7 := ⟨s, fun _ i => if i = 3 then row7.D • s else 0, y⟩
    set7.Shares K ∧ (∃ ω, ∀ t ∈ set7.St, res _ (K.y t) = (set7.mix ω).classOf t.1 t.2) ∧
    set7.ideal K allRespond = pure ([true, true, true, true], [((), 6), ((), 5), ((), 4), ((), 3)]) ∧
    set7.Others [((), 5), ((), 4), ((), 3)] () 6 ∧ ¬ set7.Others [((), 4), ((), 3)] () 5 := by
  intro K
  have p : set7.Passes [] (.respond () 3) ∧ set7.Passes [((), 3)] (.respond () 4) ∧ set7.Passes [((), 4), ((), 3)] (.respond () 5) ∧
      set7.Passes [((), 5), ((), 4), ((), 3)] (.respond () 6) := by
    simp only [Setting.Passes, Labels.Ok]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
  refine ⟨by rintro _ rfl; rw [sum_ite_eq']; simp [K], Proof.onClass_exists K row7_fits, ?_, by unfold Setting.Others; decide,
    by unfold Setting.Others; decide⟩
  refine (Proof.ideal_eq _ _).trans ((congrArg _ (funext fun φ => ?_)).trans (PMF.bind_const _ _))
  simp only [Proof.play_eq, allRespond, lawWith_seq, lawWith_call, lawWith_pure, Proof.host, Proof.pure_eq, PMF.pure_bind, Proof.nx,
    Proof.wrap, Setting.next, if_pos p.1, if_pos p.2.1, if_pos p.2.2.1, if_pos p.2.2.2, Option.isSome_some]
end PackedResponses.Witness
