import Refine.Serac.Statement.Tables
import MoulinCores.Proof.Coin.Tail
/-! # The tables draw the masses of the model -/
noncomputable section
namespace Refine.Serac.Proof
open Finset _root_.MoulinCores _root_.MoulinCores.CoinCheck _root_.MoulinCores.Circuits

/-- What the cells give to the value l. -/
def given {n t : ℕ} (T : Table n t) (l : Fin (n + 1)) : ℕ := (T.keep l).val + ∑ j with T.other j = l, (2 ^ t - (T.keep j).val)
theorem draws_of {n t : ℕ} (T : Table n t) (w : Fin (n + 1) → ℕ) (h : ∀ l, given T l = w l) (s : ∑ j, w j = (n + 1) * 2 ^ t) : T.Draws w :=
  PMF.ext fun l => by
    rw [aliasDraw_apply t _ _ (fun j => (T.keep j).2.le), byMass_eq w s (by positivity), ← h l]
    congr!

/-- The masses of digit i, on rationals. -/
def digitNear (k i : ℕ) : Fin 16 → ℕ := restAtZero 51 fun j => near (2 ^ 51 * lower (lo (rate k i)) (hi (rate k i)) j)
theorem digit_near {k : ℕ} (hk : Scale k) (i : Fin 10) : digitMasses k i = digitNear k i := by
  obtain ⟨h0, h1, l0, -, -, same, -⟩ := (scaleOk hk).1 i
  obtain ⟨hl, hh⟩ := ratio_mem hk i h0 h1
  rw [digitMasses_eq, digitNear]
  generalize ratio k ^ 16 ^ i.val = ρ at hl hh
  generalize lo (rate k i) = l at *
  generalize hi (rate k i) = h at *
  have l0' : (0 : ℝ) < l := by exact_mod_cast l0
  have r0 : 0 < ρ := l0'.trans_le hl
  have pos (x : ℝ) (hx : 0 < x) : 0 < ∑ i : Fin 16, x ^ i.val := sum_pos (fun _ _ => pow_pos hx _) univ_nonempty
  congr 1; funext j
  refine nearest_eq ?_ ?_ (same j)
  · simp only [lower]; push_cast
    have := pos ρ r0
    rw [mul_div_assoc]; gcongr
  · simp only [upper]; push_cast
    have := pos l l0'
    have := (l0'.trans_le (hl.trans hh)).le
    rw [mul_div_assoc]; gcongr
theorem top_near {k : ℕ} (hk : Scale k) : topMasses k 1 = near (2 ^ 47 * lo (rate k 9) ^ 16) := by
  obtain ⟨h0, h1, -⟩ := (scaleOk hk).1 9
  obtain ⟨l0, -, -, same, -⟩ := (scaleOk hk).2.1
  obtain ⟨hl, hh⟩ := ratio_mem hk 9 h0 h1
  have l0' : (0 : ℝ) < lo (rate k 9) := by exact_mod_cast l0
  have := l0'.trans_le hl
  rw [topMasses_eq, restAtZero, if_neg (by decide)]
  generalize ratio k ^ 16 ^ 9 = ρ at hl hh this ⊢
  exact nearest_eq (by push_cast; gcongr) (by push_cast; gcongr) same

/-- All tests on the tables of one scale. -/
def CellsOk (k : ℕ) : Prop := topCell k = near (2 ^ 47 * lo (rate k 9) ^ 16) ∧ ∀ g : Fin 10,
  (∀ l, given (tableOf 15 47 (digitCells k g)) l = digitNear k g l) ∧ (digitCells k g).length = 16 ∧ ∀ x ∈ digitCells k g, x.1 < 2 ^ 47 ∧ x.2 < 16
instance (k : ℕ) : Decidable (CellsOk k) := by unfold CellsOk; infer_instance
theorem cells320 : CellsOk 320 := by decide +kernel
theorem cells384 : CellsOk 384 := by decide +kernel
theorem cells480 : CellsOk 480 := by decide +kernel
theorem nonceOk : (∀ l, given (tableOf 31 60 nonceCells) l = Table.mag l) ∧ nonceCells.length = 32 ∧ ∀ x ∈ nonceCells, x.1 < 2 ^ 60 ∧ x.2 < 32 := by
  decide +kernel

theorem tablesDraw_holds : TablesDraw := by
  refine ⟨⟨draws_of _ _ (fun l => (nonceOk.1 l).trans (magnitudes_eq l).symm) sum_magnitudes, nonceOk.2⟩, fun k hk => ?_⟩
  have ok : CellsOk k := by
    rcases hk with rfl | rfl | rfl
    exacts [cells320, cells384, cells480]
  exact ⟨ok.1.trans (top_near hk).symm, fun g => ⟨draws_of _ _ (fun l => by rw [digit_near hk, (ok.2 g).1]) ((digit_sum hk g).trans (by norm_num)),
    (ok.2 g).2⟩⟩

end Refine.Serac.Proof
