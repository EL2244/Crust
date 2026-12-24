import Flurry.Statement.GridGame
import Flurry.Proof.GridTop
import Flurry.Proof.Clock
import Flurry.Proof.FiguresQuantum
import Flurry.Proof.Figures
import Flurry.Proof.QuantumTop
import Flurry.Proof.SetupCount
import Flurry.Proof.StrongTop
/-! # The solver on the grid, in the game -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function ShortLived ShortLived.Draw

theorem Rows.narrow {l : List ℕ} (h : norm2 l ≤ 6553600) : spread l ≤ 2 ^ 15 := by
  rw [spread_eq]
  have : √(norm2 l) ≤ 2560 := Real.sqrt_le_iff.2 ⟨by norm_num, by exact_mod_cast h⟩
  linarith
theorem Rows.table_narrow : ∀ e ∈ Rows.table, norm2 e.y1 ≤ 6553600 ∧ norm2 e.y2 ≤ 6553600 := by decide +kernel
theorem keyOnGrid : KeyOnGrid :=
  ⟨fun G a1 a2 W F U Γ ok E 𝒜 _ _ v τ h => Bridged.onGrid.2 _ F W U Γ ok _ v fun A t =>
      ToPool.ask_calls (A := A) (t := t) 𝒜 v fun rho A => (h rho A).2.2,
    fun _ _ _ _ _ _ _ => ⟨fun D => ⟨Rows.narrow (Rows.table_narrow _ (Rows.entry_mem D)).1,
      Rows.narrow (Rows.table_narrow _ (Rows.entry_mem D)).2⟩, Rows.narrow (by decide), Rows.narrow (by decide)⟩⟩
theorem Rows.spare {l : List ℕ} {B u v : ℕ} (hl : 100 ≤ norm2 l) (hv : 0 < v)
    (h : 25 * (v * 2 ^ 26) * B + 100 * (u * 2 ^ 26 - v) < (u * 2 ^ 26 - v) * 4096 * norm2 l) (huv : v ≤ u * 2 ^ 26) :
    (B : ℝ) / (spread l ^ 2 - 4) + 1 / 2 ^ 26 ≤ u / v := by
  have := Rows.div_lt hl (by positivity) h
  have v0 : (0 : ℝ) < v := by exact_mod_cast hv
  rw [Nat.cast_sub huv, show (((u * 2 ^ 26 : ℕ) : ℝ) - v) / ((v * 2 ^ 26 : ℕ) : ℝ) = u / v - 1 / 2 ^ 26 by
    push_cast; field_simp; ring] at this
  linarith
theorem Rows.table_spare : ∀ e ∈ Rows.table, e.small ≤ e.large ∧
    25 * (5120000 * 2 ^ 26) * e.large + 100 * (7567 * 2 ^ 26 - 5120000) < (7567 * 2 ^ 26 - 5120000) * 4096 * norm2 e.y1 ∧
    25 * (73728 * 2 ^ 26) * e.large + 100 * (2003 * 2 ^ 26 - 73728) < (2003 * 2 ^ 26 - 73728) * 4096 * norm2 e.y2 ∧
    25 * (1843200 * 2 ^ 26) * e.small + 100 * (31643 * 2 ^ 26 - 1843200) < (31643 * 2 ^ 26 - 1843200) * 4096 * norm2 e.y2 := by
  decide +kernel
theorem rowsMargin : RowsMargin := by
  refine ⟨fun large N T U C D => ?_, fun Γ st => Bridged.onGrid.1.2 _ _ _ st ?_⟩
  · obtain ⟨-, -, -, -, w1, w2, -⟩ := Rows.table_ok _ (Rows.entry_mem D)
    obtain ⟨le, t1, t2, t3⟩ := Rows.table_spare _ (Rows.entry_mem D)
    show ((if large then (Rows.entry D).large else (Rows.entry D).small : ℕ) : ℝ) / (spread (Rows.entry D).y1 ^ 2 - 4) + 1 / 2 ^ 26 ≤
        1 / 25 ^ 2 - 1 / spread [1, 7] ^ 2 ∧
      ((if large then (Rows.entry D).large else (Rows.entry D).small : ℕ) : ℝ) / (spread (Rows.entry D).y2 ^ 2 - 4) + 1 / 2 ^ 26 ≤
        1 / (if large then 6 else 7.5) ^ 2 - 1 / spread [1, 3] ^ 2
    rw [Rows.sq_piece.1, Rows.sq_piece.2]
    cases large
    · exact ⟨(Rows.spare (u := 7567) (v := 5120000) w1 (by norm_num) (by simp only [Bool.false_eq_true, if_false]; omega)
        (by norm_num)).trans_eq (by norm_num), (Rows.spare w2 (by norm_num) t3 (by norm_num)).trans_eq (by norm_num)⟩
    · exact ⟨(Rows.spare w1 (by norm_num) t1 (by norm_num)).trans_eq (by norm_num),
        (Rows.spare w2 (by norm_num) t2 (by norm_num)).trans_eq (by norm_num)⟩
  · rw [show (1 / 2 ^ 26 : ℝ) = (1 / 2 ^ 13) ^ 2 by norm_num, Real.sqrt_sq (by positivity), pow_add, div_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos (two_pos (α := ℝ)) Γ.p]
set_option exponentiation.threshold 600 in
theorem cutting_le {p v : ℕ} (hp : 512 ≤ p) (hv : v ≤ 2 ^ 64) : cutting p v (2 ^ 15) ≤ 1 / 2 ^ 330 := by
  have v64 : (v : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hv
  calc _ ≤ (2 : ℝ) ^ 20 * (2 ^ 64 + 1) ^ 2 * (2 ^ 15) ^ 2 / 2 ^ 512 := by
        unfold cutting; gcongr; norm_num
    _ ≤ _ := by norm_num
set_option exponentiation.threshold 600 in
/-- On the rows, each key's term at `toKey` is at most that on the grid plus `2^-330`. -/
theorem key_le {N T U : ℕ} {C : Finset (Fin N)} {Γ : Grid} (ok : Γ.Ok) (hp : 512 ≤ Γ.p) (E) (𝒜 : Player (Rows.setting true N T U C) _)
    {qS qD v : ℕ} (h : Sends 𝒜 qS qD v) (hv : v ≤ 2 ^ 64) (τ : ℕ) :
    |World.rom.mlwe65 (toKey 25 6 E 𝒜 τ)| ≤ |World.rom.mlwe65 (toKeyGrid Γ 25 6 E 𝒜 τ)| + 1 / 2 ^ 330 := by
  have := (keyOnGrid.1 _ 25 6 _ (Rows.keeps true N T U C).1 (keyOnGrid.2 ..) Γ ok E 𝒜 qS qD v τ h).trans (cutting_le hp hv)
  linarith [abs_sub_abs_le_abs_sub (World.rom.mlwe65 (toKey 25 6 E 𝒜 τ)) (World.rom.mlwe65 (toKeyGrid Γ 25 6 E 𝒜 τ))]
set_option exponentiation.threshold 600 in
theorem Setup.lattice_le {N T U : ℕ} {C : Finset (Fin N)} {Γ : Grid} (ok : Γ.Ok) (hp : 512 ≤ Γ.p) {I K w qS qD v}
    {S : Setup.Strings (Rows.setting true N T U C) K} {𝒜 : Setup.Adversary _ I K w} (sis : Setup.SisSolver)
    (s : Sends (Setup.toIdeal S 𝒜) qS qD v) (hU : U + v ≤ 2 ^ 64) :
    Setup.lattice (toKey 25 6) sis S 𝒜 ≤ Setup.lattice (toKeyGrid Γ 25 6) sis S 𝒜 + 1 / 2 ^ 266 := by
  have k := sum_le_sum (s := range U) fun τ _ => add_le_add_left (key_le ok hp Strong.Past _ (Strong.sends_wrap s) (by omega) τ)
    (World.rom.stmsis65 (sis (Setup.toIdeal S 𝒜) τ))
  simp only [add_right_comm _ (1 / 2 ^ 330 : ℝ)] at k
  rw [sum_add_distrib (g := fun _ => (1 / 2 ^ 330 : ℝ)), sum_const, card_range, nsmul_eq_mul] at k
  have U64 : (U : ℝ) ≤ 2 ^ 64 := by exact_mod_cast (by omega : U ≤ 2 ^ 64)
  exact k.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_right U64 (by positivity)).trans_eq (by norm_num)))
theorem Setup.gridSolver : Setup.GridSolver := fun G I _ K S qI w N0 bd Γ a1 a2 τ =>
  Setup.solves_beside S N0 bd (J := Mat × Vec 6 Fq) (·.1) (fun j => leaking j.1 τ j.2) (wonAt Strong.Past τ) (fun _ _ => rfl)
    (fun m j => ⟨fun _ => .act fun K h => by dsimp only [leaking]; split_ifs; exacts [h, fun _ _ _ _ => h],
      fun _ => Setup.putOff_within _ _, fun _ _ _ => .act fun K h => by
        dsimp only [leaking]; split_ifs; exacts [⟨Bool.toNat_le _, fun _ => h⟩, fun _ _ => h]⟩)
    (fun j => Setup.still_leaking j.1 τ j.2) (fun _ => (G.machine a1 a2).start Γ) (fun i x => ((i.1.2, i.2 + image i.1.2 x.1), (), x.2))
    (fun _ => (G.machine a1 a2).walk Γ) fun _ _ => by unfold toKeyGrid Machine.onGrid toLeak; rfl
end Flurry
