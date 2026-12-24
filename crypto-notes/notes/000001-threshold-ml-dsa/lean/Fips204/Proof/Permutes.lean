import Fips204.Statement.Keccak
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Algebra.Ring.Periodic
import Fips204.Proof.Keccak
/-! # Keccak-f is one to one, so the output of a sponge repeats

Each of the five steps of a round is one to one. For theta, let P be the column parities of the difference of two states with one
image. Then P(x, z) + P(x - 1, z) + P(x + 1, z - 1) = 0. Three copies of this equation give the same with both shifts doubled, and
after six doublings the shift along the lane is gone. -/
namespace Fips204.Keccak
open Function

theorem cell_cells (f : ℕ → ℕ → Lane) (x y : ℕ) : cell (cells f) x y = f (x % 5) (y % 5) := by
  have h : x % 5 + 5 * (y % 5) < 25 := by omega
  rw [cell, lane, cells, Vector.getElem?_eq_getElem h, Vector.getElem_ofFn, Option.getD_some]
  congr 1 <;> simp only [] <;> omega
/-- The bit at (x, y, z). -/
def bit (A : State) (x y : ZMod 5) (z : ZMod 64) : Bool := (cell A x.val y.val).getLsbD z.val
theorem ext_bit {A B : State} (h : ∀ x y z, bit A x y z = bit B x y z) : A = B := by
  refine Vector.ext fun l hl => BitVec.eq_of_getLsbD_eq fun z hz => ?_
  have := h (l % 5 : ℕ) (l / 5 : ℕ) z
  simp only [bit, ZMod.val_natCast, cell, lane, Nat.mod_mod, Nat.mod_eq_of_lt hz] at this
  rwa [show l % 5 + 5 * (l / 5 % 5) = l by omega, Vector.getElem?_eq_getElem hl, Vector.getElem?_eq_getElem hl] at this
theorem bit_cells (f) (x y z) : bit (cells f) x y z = (f x.val y.val).getLsbD z.val := by
  rw [bit, cell_cells, Nat.mod_eq_of_lt x.val_lt, Nat.mod_eq_of_lt y.val_lt]
theorem bit_cast (A : State) (x y : ℕ) (z : ZMod 64) : (cell A x y).getLsbD z.val = bit A x y z := by
  simp only [bit, ZMod.val_natCast, cell, Nat.mod_mod]
theorem rotated (w : Lane) (r : ℕ) (z : ZMod 64) : (w.rotateLeft r).getLsbD z.val = w.getLsbD (z - r).val := by
  have e : z.val = ((z - r).val + r % 64) % 64 := by rw [← ZMod.val_natCast (n := 64) r, ← ZMod.val_add, sub_add_cancel]
  have := z.val_lt
  have := (z - r).val_lt
  rw [BitVec.getLsbD_rotateLeft]
  by_cases c : z.val < r % 64
  · rw [if_pos c]; congr 1; omega
  · rw [if_neg c, decide_eq_true (show z.val < 64 by omega), Bool.true_and]; congr 1; omega

theorem parities {P : ZMod 5 → ZMod 64 → Bool} (h : ∀ x z, (P x z ^^ (P (x - 1) z ^^ P (x + 1) (z - 1))) = false) (x z) : P x z = false := by
  have twice (s t) (h : ∀ x z, (P x z ^^ (P (x - s) z ^^ P (x + s) (z - t))) = false) (x z) :
      (P x z ^^ (P (x - (s + s)) z ^^ P (x + (s + s)) (z - (t + t)))) = false := by
    have a := h x z
    have b := h (x - s) z
    have c := h (x + s) (z - t)
    rw [sub_add_cancel, sub_sub] at b
    rw [add_sub_cancel_right, add_assoc, sub_sub] at c
    revert a b c
    generalize P x z = a, P (x - s) z = b, P (x + s) (z - t) = c, P (x - (s + s)) z = d, P x (z - t) = e, P (x + (s + s)) (z - (t + t)) = f
    revert a b c d e f; decide
  have last (x) : (P x z ^^ (P (x - 4) z ^^ P (x + 4) (z - 0))) = false :=
    twice 2 32 (twice 1 16 (twice 3 8 (twice 4 4 (twice 2 2 (twice 1 1 h))))) x z
  rw [sub_zero] at last
  exact (by decide : ∀ f : ZMod 5 → Bool, (∀ x, (f x ^^ (f (x - 4) ^^ f (x + 4))) = false) → ∀ x, f x = false) (P · z) last x
theorem theta_injective : Injective theta := fun A B e => by
  let p (A : State) (x z) := bit A x 0 z ^^ bit A x 1 z ^^ bit A x 2 z ^^ bit A x 3 z ^^ bit A x 4 z
  have par (A : State) (x : ℕ) (z : ZMod 64) : (parity A x).getLsbD z.val = p A x z := by
    simp only [parity, BitVec.getLsbD_xor, bit_cast]; rfl
  have b (A : State) (x y z) : bit (theta A) x y z = (bit A x y z ^^ (p A (x - 1) z ^^ p A (x + 1) (z - 1))) := by
    rw [theta, bit_cells, BitVec.getLsbD_xor, BitVec.getLsbD_xor, rotated, par, par]
    simp only [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one, (by decide : ∀ x : ZMod 5, x + (4 : ℕ) = x - 1)]; rfl
  have h (x y z) : (bit A x y z ^^ (p A (x - 1) z ^^ p A (x + 1) (z - 1))) = (bit B x y z ^^ (p B (x - 1) z ^^ p B (x + 1) (z - 1))) := by
    rw [← b, ← b, e]
  have move : ∀ a b u v : Bool, (a ^^ u) = (b ^^ v) → a = (b ^^ (u ^^ v)) := by decide
  have z := parities (P := fun x z => p A x z ^^ p B x z) fun x z => by
    have e : p A x z = _ := congr($(move _ _ _ _ (h x 0 z)) ^^ $(move _ _ _ _ (h x 1 z)) ^^ $(move _ _ _ _ (h x 2 z)) ^^
      $(move _ _ _ _ (h x 3 z)) ^^ $(move _ _ _ _ (h x 4 z)))
    rw [e, show p B x z = (bit B x 0 z ^^ bit B x 1 z ^^ bit B x 2 z ^^ bit B x 3 z ^^ bit B x 4 z) from rfl]
    exact (by decide : ∀ a b c d e f g i j : Bool, let u := f ^^ g ^^ (i ^^ j)
      (a ^^ u ^^ (b ^^ u) ^^ (c ^^ u) ^^ (d ^^ u) ^^ (e ^^ u) ^^ (a ^^ b ^^ c ^^ d ^^ e) ^^ (f ^^ i ^^ (g ^^ j))) = false) _ _ _ _ _ _ _ _ _
  have same (x z') : p A x z' = p B x z' := by simpa using z x z'
  exact ext_bit fun x y z => by simpa [same] using h x y z
theorem rho_injective : Injective rho := fun A B e => ext_bit fun x y z => by
  have := congrArg (bit · x y (z + offset x.val y.val)) e
  simp only [rho, bit_cells, rotated, add_sub_cancel_right] at this
  exact this
theorem pi_injective : Injective pi := fun A B e => ext_bit fun x y z => by
  have := congrArg (bit · y (2 * (x - y)) z) e
  simp only [pi, bit_cells, bit_cast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] at this
  rwa [(by decide : ∀ x y : ZMod 5, y + (3 : ℕ) * (2 * (x - y)) = x)] at this
theorem chi_injective : Injective chi := fun A B e => ext_bit fun x y z => by
  have h (x) : (bit A x y z ^^ (!bit A (x + 1) y z && bit A (x + 2) y z)) = (bit B x y z ^^ (!bit B (x + 1) y z && bit B (x + 2) y z)) := by
    have := congrArg (bit · x y z) e
    simp only [chi, bit_cells, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, z.val_lt, decide_true, Bool.true_and, bit_cast,
      Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one] at this
    exact this
  exact (by decide +kernel : ∀ f g : ZMod 5 → Bool,
    (∀ x, (f x ^^ (!f (x + 1) && f (x + 2))) = (g x ^^ (!g (x + 1) && g (x + 2)))) → ∀ x, f x = g x) (bit A · y z) (bit B · y z) h x
theorem iota_injective (c : Lane) : Injective (iota c) := Involutive.injective fun A => by
  simp [iota, BitVec.xor_assoc]

/-- Keccak-f is one to one. -/
theorem keccakF_injective : Injective keccakF := by
  have (l : List Lane) : Injective fun A => l.foldl round A := by
    induction l with
    | nil => exact injective_id
    | cons c l ih => exact ih.comp ((iota_injective c).comp (chi_injective.comp (pi_injective.comp (rho_injective.comp theta_injective))))
  (rewrite [keccakF_fun]; beta_reduce)
  exact this _

/-- The output of a sponge repeats. -/
theorem sponge_periodic (r d M) (hr : 0 < r) : ∃ P, 0 < P ∧ Periodic (sponge r d M) P := by
  have : Finite Lane := .of_injective (fun x : Lane => x.toFin) fun _ _ => BitVec.eq_of_toFin_eq
  have : Finite State := .of_injective (fun (v : State) (i : Fin 25) => v[i]) fun _ _ h => Vector.ext fun i hi => congrFun h ⟨i, hi⟩
  obtain ⟨n, hn, e⟩ := keccakF_injective.mem_periodicPts (absorb r (pad r d M))
  refine ⟨r * n, Nat.mul_pos hr hn, fun j => ?_⟩
  (rewrite [sponge_fun]; beta_reduce)
  rw [Nat.add_mul_div_left _ _ hr, Nat.add_mul_mod_self_left, iterate_add_apply, e.eq]
end Fips204.Keccak
