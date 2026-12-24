import Graupel.Keygen.Program.Proof.Picks
import Graupel.Keygen.Program.Proof.Numbers
import Graupel.Keygen.Program.Proof.Transforms
/-! # The secrets are the keys and their products in the rings -/
noncomputable section
namespace Graupel.Keygen.Program
open Classical Finset Layout
open Moulin (Fp coords)
open Moulin.Proof (psi)
open MoulinUnaided.Box (root unity cubeRoot)
open Common Whole
variable {τ V : ℕ → Fp}

/-! ## The keys -/
theorem IsBit.read {x : Fp} (h : IsBit x) : x = (((decide (x = 1)).toNat : ℕ) : ℤ) := by
  rcases h with rfl | rfl <;> simp
theorem IsTrit.read {x : Fp} (h : IsTrit x) : x = (((Fin.ofNat 3 (x + 1).val).val : ℤ) - 1 : ℤ) := by
  rcases h with rfl | rfl | rfl <;> decide +kernel
namespace Picks
variable (p : Picks)
/-- The keys as rows of integers. -/
def half (f n k : ℕ) : ℤ := p.sign (f + k) + p.sign (f + n + k) - 1
def sk (i : ℕ) : ℤ := p.half 0 61440 i * p.thin i * p.thin (61440 + i) * p.thin (122880 + i)
def spread (j i : ℕ) : ℤ := if i % 256 < 16 then p.half 153600 4800 (960 * j + 16 * (i / 256) + i % 256) else 0
def signing (i : ℕ) : ℤ := p.trit i + 3 * p.trit (2816 + i)
theorem made_sk : p.made.sk = fun (a : Fin 4) (k : Fin 15360) => p.sk (15360 * a + k) := by
  funext a k; simp only [made, sk, half, Nat.zero_add]
theorem made_ok : p.made.ok = fun k : Fin 15360 => p.half 122880 15360 k := rfl
theorem made_g (j : Fin 5) {n : ℕ} (hn : 256 * (n / 240) + n % 240 < 4 * 256) :
    p.made.g j ⟨_, hn⟩ = p.half 153600 4800 (960 * j + n) := by
  simp only [made, half]
  rw [if_pos (by omega), show 960 * j + 240 * ((256 * (n / 240) + n % 240) / 256) + (256 * (n / 240) + n % 240) % 256 =
    960 * j + n by omega]
theorem made_spread (j : Fin 5) : lockInRows (p.made.g j) = fun i : Fin 15360 => p.spread j i := funext fun i => by
  simp only [lockInRows, spread, made_g, Nat.add_assoc, dite_eq_ite]
theorem made_s : p.made.s = (fun i => p.signing i.val, fun i => p.signing (1280 + i.val)) := by
  simp only [made, signing, ← Nat.add_assoc]
end Picks

section
variable (h : Opened τ V) (T : Tests V) {f n k : ℕ}
include h T
theorem Opened.half_eq (hk : f + n + k < 163200) : Program.half V f n k τ = (picks V τ).half f n k := by
  have one {a : ℕ} (ha : a < 163200) : Program.bit V (free a) τ = (picks V τ).sign a := by
    rw [(h.bit T.1 (.inr ⟨a, by omega, rfl⟩)).read, Picks.sign, picks]
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt ha]
  simp only [Program.half, Pi.sub_apply, Pi.add_apply, unit, cell, h.one, one hk, one (show f + k < 163200 by omega), Picks.half]
  push_cast; rfl
theorem Opened.thin_eq {s : ℕ} (hs : s < 3) (hk : k < 61440) :
    Program.sk V (s + 1) k τ = Program.sk V s k τ * (picks V τ).thin (61440 * s + k) := by
  have lt : 61440 * s + k < 184320 := by omega
  have one : Program.bit V (twin (159360 + (61440 * s + k)) 0) τ = (picks V τ).thin (61440 * s + k) := by
    rw [(h.bit T.1 (.inl ⟨_, by omega, by omega, rfl⟩)).read, Picks.thin, picks]
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt lt]
  rw [← one, ← Nat.add_assoc]
  simp only [Program.sk, Program.bit, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unit, cell, h.one, value,
    h.meets (meets_twin (t := 159360 + 61440 * s + k) (by omega)), h.masked ((by decide : ∀ s < 3, Line.thin s ∈ order) s hs) hk rfl]
  ring
theorem Opened.sk_eq (k : ℕ) (hk : k < 61440) : Program.sk V 3 k τ = (picks V τ).sk k := by
  rw [h.thin_eq T (by omega) hk, h.thin_eq T (by omega) hk, h.thin_eq T (by omega) hk, Program.sk, h.half_eq T (by omega), Picks.sk,
    Nat.mul_zero, Nat.zero_add]
  push_cast; rfl
theorem Opened.ok_eq (k : ℕ) (hk : k < 15360) : okey V k τ = (picks V τ).half 122880 15360 k := h.half_eq T (by omega)
theorem Opened.spread_eq {j : ℕ} (hj : j < 5) (k : ℕ) (hk : k < 15360) : spread V j k τ = (picks V τ).spread j k := by
  unfold spread Picks.spread
  split_ifs
  exacts [h.half_eq T (by omega), Int.cast_zero.symm]
theorem Opened.signing_eq (k : ℕ) (hk : k < 2816) : signing V k τ = (picks V τ).signing k := by
  have one {i : ℕ} (hi : i < 5632) : Program.trit V i τ = (picks V τ).trit i := by
    rw [(h.trit hi (T.cubes hi).2).read, Picks.trit, picks]
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hi]
  simp only [signing, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one (show k < 5632 by omega), one (show 2816 + k < 5632 by omega),
    Picks.signing]
  push_cast; rfl

/-! ## The products -/
theorem Opened.square_eq (a : Fin 4) (k : Fin 15360) :
    Program.skSquare V (15360 * a + k) τ = (picks V τ).made.value (.square a k) := by
  rw [h.skSquare, Products.main_square (h.sk_eq T), Made.value, Picks.made_sk]
theorem Opened.product_eq (j : Fin 5) (k : Fin 15360) : Program.lockOk V j k τ = (picks V τ).made.value (.product j k) := by
  rw [h.lockOk j.2, Products.small_product (h.spread_eq T j.2) (h.ok_eq T), Made.value, Picks.made_spread, Picks.made_ok]
theorem Opened.auto_eq (k : Fin 128) : Program.gram V k τ = (picks V τ).made.value (.auto k) := by
  rw [h.gram k.2, Made.value, Picks.made_s]
  exact Products.mirrored (h.signing_eq T) (k.castLE (by decide))
end

theorem Opened.secret (h : Opened τ V) (T : Tests V) (p : Place) : secret V p.no τ = (picks V τ).made.value p := by
  rcases p with ⟨a, k⟩ | ⟨a, k⟩ | k | ⟨j, n⟩ | ⟨j, k⟩ | i | i | k <;> rw [Place.no, Program.secret] <;> split_ifs <;>
    first | omega | skip
  · rw [h.sk_eq T _ (by omega), Made.value, Picks.made_sk]
  · rw [← h.square_eq T, Nat.add_assoc, Nat.add_sub_cancel_left]
  · rw [Nat.add_sub_cancel_left, h.ok_eq T _ k.2, Made.value, Picks.made_ok]
  · rw [Nat.add_assoc, Nat.add_sub_cancel_left, Made.value, Picks.made_g]
    exact h.half_eq T (by omega)
  · rw [← h.product_eq T, show (143040 + 15360 * j.val + k - 143040) / 15360 = j by omega,
      show (143040 + 15360 * j.val + k - 143040) % 15360 = k by omega]
  · rw [Nat.add_sub_cancel_left, h.signing_eq T _ (by omega), Made.value, Picks.made_s]
  · rw [show 221120 + i.val - 219840 = 1280 + i by omega, h.signing_eq T _ (by omega), Made.value, Picks.made_s]
  · rw [Nat.add_sub_cancel_left, h.auto_eq T]
theorem Opened.tested (h : Opened τ V) (T : Tests V) (x : Fin 2) : tested V x τ = (picks V τ).made.tested x := by
  obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
  · rw [Fin.val_zero, h.tested0, show 61440 = 15360 * 4 from rfl, Sizes.sum_runs, Made.tested, Matrix.cons_val_zero]
    simp only [← Fin.sum_univ_eq_sum_range, h.square_eq T, Int.cast_sum, Int.cast_pow]
  · rw [Fin.val_one, h.tested1, Made.tested, Matrix.cons_val_one, Matrix.cons_val_zero, sum_filter, Fin.sum_univ_succ,
      ← Fin.sum_univ_eq_sum_range fun i => Program.gram V (i + 1) τ ^ 2]
    simp [← h.auto_eq T]
theorem cell_lt (c : Whole.Cell) : c.no < 256974 := by
  rcases c with p | b | x <;> simp only [Cell.no]
  exacts [(place_lt p).trans (by norm_num), by omega, by have := bare_lt x; omega]
theorem Truly.value_eq (h : Truly τ V) (T : Tests V) (c : Whole.Cell) :
    τ (longMask c.no) + tie V c.no = (picks V τ).drawn.value c := by
  rcases c with p | b | x <;> rw [Cell.no, h.carried, Drawn.value]
  · rw [if_pos ((place_lt p).trans (by norm_num))]
    exact h.toOpened.secret T p
  · rw [if_pos (by omega), Program.secret]
    simp only [show ∀ n ≤ 222784, ¬ 222784 + b.val < n by omega, Nat.reduceLeDiff, le_refl, if_false, Nat.add_sub_cancel_left]
    rw [h.passes T.1 b.2 T.two, h.toOpened.tested T, Made.bit, (by decide : ∀ b : Fin 2, cap b = Whole.cap b)]
    rfl
  · rw [if_neg (by omega)]
    simp only [Picks.drawn, picks, Fin.val_ofNat, Nat.mod_eq_of_lt (bare_lt x)]
theorem Truly.whole (h : Truly τ V) (T : Tests V) : held (fun o => kept V o τ) = (picks V τ).drawn.whole := by
  refine Prod.ext (funext fun c => ?_) (Prod.ext (Prod.ext rfl (funext fun c => ?_)) (Prod.ext rfl
    (funext fun k => funext fun r => Prod.ext rfl (funext fun a => ?_))))
  · simp only [held, kept, Drawn.whole, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unit, cell, h.one, mul_one, Fin.val_ofNat,
      Nat.mod_eq_of_lt (cell_lt c), h.value_eq T]
  · simp only [held, kept, Drawn.whole, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cell, Fin.val_ofNat,
      Nat.mod_eq_of_lt (cell_lt c), ← h.value_eq T, h.mac (cell_lt c) (Fin.is_lt _)]
    refine .trans (congrArg _ (funext fun l => ?_)) (smul_coords ..).symm
    simp only [picks]
    ring
  · simp only [held, kept, Drawn.whole, Picks.drawn, picks, cell, smul_coords]
    exact congrArg _ (funext fun l => h.meets (meets_row (by unfold small; omega) l.2 a.2))
end Graupel.Keygen.Program
