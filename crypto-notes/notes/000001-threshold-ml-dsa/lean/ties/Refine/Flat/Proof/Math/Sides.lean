import Refine.Flat.Proof.Held
import Refine.Flat.Proof.Math.Ext
/-! # The sums over keys, in the order in which the code adds them -/
noncomputable section
namespace Refine.Flat
open Finset Refine.Flat.Tape
open Aggregate.Flat (cat Ext eqR Digested p zeta)
variable {R : Type} [CommRing R]

theorem eqR_cat (a b : ℕ) (y z : ℕ → R) {g : ℕ} (hg : g < 2 ^ a) (u : ℕ) :
    eqR (a + b) (cat a y z) (2 ^ a * u + g) = eqR a y g * eqR b z u := by
  rw [eqR, prod_range_add, eqR, eqR]
  congr 1
  · refine prod_congr rfl fun k hk => ?_
    rw [Nat.testBit_two_pow_mul_add _ hg, if_pos (mem_range.1 hk), cat, if_pos (mem_range.1 hk)]
  · refine prod_congr rfl fun k _ => ?_
    rw [Nat.testBit_two_pow_mul_add _ hg, if_neg (show ¬ a + k < a by omega), cat, if_neg (show ¬ a + k < a by omega),
      Nat.add_sub_cancel_left]

theorem sum_blocks (a b : ℕ) (f : ℕ → R) : ∑ v ∈ range (a * b), f v = ∑ u ∈ range b, ∑ g ∈ range a, f (a * u + g) := by
  induction b with
  | zero => simp
  | succ b ih => rw [mul_add_one, sum_range_add, ih, sum_range_succ]

/-- The places of the sixteen jobs are all places, each once. -/
theorem sum_places (f : ℕ → R) :
    ∑ job ∈ range 16, ∑ x ∈ range 256, f (32 * job + x % 32 + 512 * (x / 32)) = ∑ t ∈ range 4096, f t := by
  rw [← sum_product']
  refine sum_nbij' (fun z => 32 * z.1 + z.2 % 32 + 512 * (z.2 / 32)) (fun t => (t % 512 / 32, t % 32 + 32 * (t / 512)))
    ?_ ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨j, x⟩ h; simp only [mem_product, mem_range] at h ⊢; omega
  · intro t h; simp only [mem_product, mem_range] at h ⊢; omega
  · rintro ⟨j, x⟩ h; simp only [mem_product, mem_range, Prod.mk.injEq] at h ⊢; omega
  · intro t h; simp only [mem_range] at h ⊢; omega

/-- The weight of coefficient t of a key, for the weights e of digits. -/
def shiftW (ρ : R) (e : ℕ → R) (t : ℕ) : R :=
  ∑ v ∈ range 4096, e v * if v + t < 4096 then ρ ^ (v + t) else -ρ ^ (v + t - 4096)
theorem shiftW_zero (ρ : R) (e : ℕ → R) : shiftW ρ e 0 = ∑ v ∈ range 4096, e v * ρ ^ v :=
  sum_congr rfl fun v hv => by rw [add_zero, if_pos (mem_range.1 hv)]
theorem shiftW_succ (ρ : R) (e : ℕ → R) {t : ℕ} (ht : t < 4096) :
    shiftW ρ e (t + 1) = ρ * shiftW ρ e t - (ρ ^ 4096 + 1) * e (4095 - t) := by
  have h : (ρ ^ 4096 + 1) * e (4095 - t) = ∑ v ∈ range 4096, if v = 4095 - t then (ρ ^ 4096 + 1) * e v else 0 := by
    rw [sum_ite_eq', if_pos (mem_range.2 (by omega))]
  rw [h, shiftW, shiftW, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  rcases lt_trichotomy (v + t) 4095 with c | c | c
  · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), ← add_assoc, pow_succ]; ring
  · rw [if_neg (by omega), if_pos (by omega), if_pos (by omega), c, show v + (t + 1) - 4096 = 0 by omega,
      show (4096 : ℕ) = 4095 + 1 from rfl, pow_succ]
    generalize ρ ^ 4095 = z; ring
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show v + (t + 1) - 4096 = v + t - 4096 + 1 by omega,
      pow_succ]; ring

variable {F G : Type} [CommRing F] [CommRing G] [Algebra (ZMod 8380417) F] [Algebra (ZMod p) G] (A : Ext F) (B : Ext G)
  (S : Digested) (x : Points F G)

/-- The side of the digest is the signers' part, taken place by place, and the part of the other slots. -/
theorem sideG_eq (hs : S.s ≤ 2 ^ S.n) : sideG B S x =
    ∑ t ∈ range 4096, shiftW x.rho' (eqR 12 (cat 4 x.yg x.yu)) t * ∑ j ∈ range S.s, eqR S.n x.ys j *
      (algebraMap _ G (S.mat 0 j t) + B.x * algebraMap _ G (S.mat 1 j t)) +
    ∑ j ∈ range (2 ^ S.n - S.s), ∑ u ∈ range 256, ∑ g ∈ range 16,
      eqR S.n x.ys (S.s + j) * eqR 8 x.yu u * eqR 4 x.yg g * S.factor B x.rho' (S.s + j) u g := by
  rw [sideG, ← Nat.add_sub_cancel' hs, sum_range_add, Nat.add_sub_cancel_left]
  refine congrArg₂ (· + ·) ?_ rfl
  simp only [mul_sum]
  rw [sum_comm (s := range 4096)]
  refine sum_congr rfl fun j hj => ?_
  simp only [Digested.factor, if_pos (mem_range.1 hj), shiftW, mul_sum, sum_mul]
  rw [sum_comm (s := range 4096) (t := range 4096), show range 4096 = range (16 * 256) from rfl, sum_blocks 16 256]
  refine sum_congr rfl fun u _ => sum_congr rfl fun g hg => sum_congr rfl fun t _ => ?_
  rw [show eqR 12 (cat 4 x.yg x.yu) (16 * u + g) = eqR 4 x.yg g * eqR 8 x.yu u from eqR_cat 4 8 _ _ (mem_range.1 hg) u]
  ring

/-- The weight of place i of a transform. -/
def omega (ρ xu : ℕ → F) (i : ℕ) : F := eqR 8 ρ i * ∏ b ∈ range 8, (1 - xu b + xu b * algebraMap _ F (zeta i ^ 2 ^ b))
/-- Entry i of row k and column m of signer j's key, as a number. Column 5 holds the transform of 2^13 t1. -/
def entry (j k m i : ℕ) : ℕ :=
  if h : k < 6 ∧ i < 256 then (if hm : m < 5 then S.A j ⟨k, h.1⟩ ⟨m, hm⟩ ⟨i, h.2⟩ else S.t j ⟨k, h.1⟩ ⟨i, h.2⟩).val else 0
theorem entry_lt (j k m i : ℕ) : entry S j k m i < 8380417 := by
  unfold entry; split
  · exact ZMod.val_lt _
  · decide
/-- The sum over column m of the keys. -/
def column (ρ xs xu : ℕ → F) (m : ℕ) : F :=
  ∑ i ∈ range 256, omega ρ xu i * ∑ j ∈ range S.s, ∑ k ∈ range 6, (entry S j k m i : F) * (eqR S.n xs j * A.x ^ k)

theorem cast_val (z : ZMod 8380417) : ((z.val : ℕ) : F) = algebraMap _ F z := by
  rw [← map_natCast (algebraMap (ZMod 8380417) F), ZMod.natCast_zmod_val]

theorem column_eq (ρ xs xu : ℕ → F) (m : ℕ) : column A S ρ xs xu m = ∑ j ∈ range S.s, eqR S.n xs j * ∑ k : Fin 6, A.x ^ k.val *
    ∑ i : Fin 256, omega ρ xu i * algebraMap _ F (if hm : m < 5 then S.A j k ⟨m, hm⟩ i else S.t j k i) := by
  simp only [column, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm, ← Fin.sum_univ_eq_sum_range (fun k => ∑ i ∈ range 256, _)]
  refine sum_congr rfl fun k _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun i => omega ρ xu i * _)]
  refine sum_congr rfl fun i _ => ?_
  rw [entry, dif_pos ⟨k.2, i.2⟩, cast_val]
  ring

theorem weight_low (ρ xs xu : ℕ → F) {m : ℕ} (h : m < 5) : S.weight A ρ xs xu m = column A S ρ xs xu m := by
  simp only [column_eq, Digested.weight, dif_pos h, omega]
theorem weight_five (ρ xs xu : ℕ → F) : S.weight A ρ xs xu 5 = -column A S ρ xs xu 5 := by
  simp only [column_eq, Digested.weight, lt_irrefl, dite_false, if_true, omega]
theorem weight_high (ρ xs xu : ℕ → F) {m : ℕ} (h : 6 ≤ m) : S.weight A ρ xs xu m =
    -(∑ i ∈ range 256, omega ρ xu i) * algebraMap (ZMod 8380417) F 32⁻¹ * A.x ^ (m - 6) := by
  simp only [Digested.weight, dif_neg (show ¬ m < 5 by omega), if_neg (show m ≠ 5 by omega), omega]

end Refine.Flat
