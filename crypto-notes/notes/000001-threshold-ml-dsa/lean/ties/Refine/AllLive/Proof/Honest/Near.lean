import Refine.AllLive.Proof.Steer.Model
import Common.Tools.Rounding
import Common.Tools.Ring
/-! # The cells of steering lie near the opened value plus the image of the offset, and the opened value near the exact sum -/
noncomputable section
namespace AllLive.Tie.Near
open Finset Common Rime Common.Negacyclic

/-- The product of a column with X^e, for e below 512. -/
def turned {S : Type} [Neg S] (a : Vec 6 S) (e : ℕ) : Vec 6 S := fun p =>
  let x := a (finProdFinEquiv (p.divNat, p.modNat - .ofNat 256 e))
  if (p.modNat.val < e % 256) != (256 ≤ e) then -x else x
theorem ringMul_mono (a : Fin 256 → Fq) (v : Vec 5 Fq) (j : Fin 5) (k : Fin 256) {e : ℕ} (he : e < 512)
    (hv : ∀ m : Fin 256, v (finProdFinEquiv (j, m)) = if e = m then 1 else if e = m + 256 then -1 else 0) :
    ringMul a v j k = if (k.val < e % 256) != (256 ≤ e) then -a (k - .ofNat 256 e) else a (k - .ofNat 256 e) := by
  rw [ringMul, sum_eq_single (Fin.ofNat 256 e) (fun m _ c => ?_) (by simp), hv]
  · simp only [Fin.le_def, Fin.val_ofNat]
    by_cases c : 256 ≤ e <;> by_cases c' : k.val < e % 256
    · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; simp [c, c']
    · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega)]; simp [c, c']
    · rw [if_neg (by omega), if_pos (by omega)]; simp [c, c']
    · rw [if_pos (by omega), if_pos (by omega)]; simp [c, c']
  · have := m.isLt
    have c : m.val ≠ e % 256 := fun h => c (Fin.ext h)
    rw [hv, if_neg (show ¬ e = m by omega), if_neg (show ¬ e = m + 256 by omega), mul_zero]
theorem app_shift (A : Mat) (κ : Fin 4096) (p) : A.app (shiftOf κ) p =
    turned (fun p => A p.divNat 0 p.modNat) (κ % 512) p + turned (fun p => A p.divNat 1 p.modNat) (κ / 512) p := by
  have := κ.isLt
  have z (j : Fin 5) (h0 : j ≠ 0) (h1 : j ≠ 1) : ringMul (A p.divNat j) (shiftOf κ) j p.modNat = 0 :=
    sum_eq_zero fun m _ => by simp only [shiftOf, divNat_pair, if_neg h0, if_neg h1, mul_zero]
  rw [Mat.app, Fin.sum_univ_five, z 2 (by decide) (by decide), z 3 (by decide) (by decide), z 4 (by decide) (by decide),
    ringMul_mono (e := κ % 512) _ _ _ _ (by omega) fun m => by simp only [shiftOf, divNat_pair, modNat_pair, if_true],
    ringMul_mono (e := κ / 512) _ _ _ _ (by omega) fun m => by
      simp only [shiftOf, divNat_pair, modNat_pair, if_true, if_neg (show (1 : Fin 5) ≠ 0 by decide)]]
  simp only [turned, divNat_pair, modNat_pair, add_zero]

/-- The phase P stands for the residue x, up to E in units of 1/(2^16 q) of the circle. -/
def Close (P : ZMod (2 ^ 16)) (x : Fq) (E : ℤ) : Prop :=
  ∃ n m : ℤ, (n : ZMod (2 ^ 16)) = P ∧ (m : Fq) = x ∧ -E ≤ n * 8380417 - m * 65536 ∧ n * 8380417 - m * 65536 ≤ E
theorem Close.neg {P x E} (h : Close P x E) : Close (-P) (-x) E := by
  obtain ⟨n, m, rfl, rfl, a, b⟩ := h
  exact ⟨-n, -m, Int.cast_neg _, Int.cast_neg _, by omega, by omega⟩
theorem Close.add {P x E P' x' E'} (h : Close P x E) (h' : Close P' x' E') : Close (P + P') (x + x') (E + E') := by
  obtain ⟨n, m, rfl, rfl, a, b⟩ := h
  obtain ⟨n', m', rfl, rfl, a', b'⟩ := h'
  exact ⟨n + n', m + m', Int.cast_add .., Int.cast_add .., by omega, by omega⟩
theorem close_phase (w : Vec 6 Fq) (p) : Close (phase w p) (w p) 4190208 :=
  ⟨(((w p).val * 2 ^ 16 + q / 2) / q : ℕ), (w p).val, Int.cast_natCast _, by simp, by unfold q; omega, by unfold q; omega⟩
theorem close_turn (a : Vec 6 Fq) (e p) : Close (turn (phase a) e p) (turned a e p) 4190208 := by
  unfold turn turned
  dsimp only
  split
  exacts [(close_phase ..).neg, close_phase ..]

theorem flip_mem (near off m p) : flip near off m p = 0 ∨ flip near off m p = 1 ∨ flip near off m p = -1 := by
  unfold Rime.flip; split_ifs <;> simp
/-- Each candidate of steering names the cell of w plus the image of the offset, and the distance from its centre. -/
theorem near (A : Mat) (hid : ℕ) (w : Vec 6 Fq) (j : Fin 8) (p) : let C := cells A hid w
    |C.o j p| ≤ 32768 ∧ ∃ δ : ℤ, |δ| ≤ 200 ∧
      (w + A.app (shiftOf C.shift)) p = 523776 * ((C.w1 j p).val : Fq) + ((C.o j p * 1023 / 64 + δ : ℤ) : Fq) := by
  intro C
  have e : C = _ := SteerModel.cells_eq A hid w _ _ (fun _ => rfl) fun _ => rfl
  generalize (phases A w).best hid = κ at e
  have c : Close ((phases A w).a κ p + (phases A w).b κ p) ((w + A.app (shiftOf κ)) p) (4190208 + 4190208 + 4190208) := by
    have e0 : ((phases A w).a0[·]) = phase fun p => A p.divNat 0 p.modNat := funext (SteerModel.ofFn_get _)
    have e1 : ((phases A w).a1[·]) = phase fun p => A p.divNat 1 p.modNat := funext (SteerModel.ofFn_get _)
    have e2 : (phases A w).w[p] = phase w p := SteerModel.ofFn_get _ p
    unfold Phases.a Phases.b
    rw [e0, e1, e2, Pi.add_apply, app_shift, add_comm (turned _ _ p), ← add_assoc]
    exact ((close_phase w p).add (close_turn ..)).add (close_turn ..)
  obtain ⟨n, m, hn, hm, lo, hi⟩ := c
  have hv : (SteerModel.cellV (phases A w) κ p : ℤ) = (n + 2048) % 65536 := by
    rw [SteerModel.cellV, ← hn, show (n : ZMod (2 ^ 16)) + 2048 = ((n + 2048 : ℤ) : ZMod (2 ^ 16)) by push_cast; rfl, ZMod.val_intCast]
    rfl
  rw [e]
  dsimp only
  have hf := flip_mem (nearest fun p => 8 * ((SteerModel.cellV (phases A w) κ p % 4096 : ℕ) - 2048))
    (fun p => 8 * ((SteerModel.cellV (phases A w) κ p % 4096 : ℕ) - 2048)) j p
  have hs : ∀ f, flip (nearest fun p => 8 * ((SteerModel.cellV (phases A w) κ p % 4096 : ℕ) - 2048))
      (fun p => 8 * ((SteerModel.cellV (phases A w) κ p % 4096 : ℕ) - 2048)) j p = f →
      |8 * (((SteerModel.cellV (phases A w) κ p % 4096 : ℕ) : ℤ) - 2048) - 32768 * f| ≤ 32768 := by
    rintro _ rfl
    unfold Rime.flip
    rw [abs_le]
    dsimp only
    split_ifs <;> omega
  generalize flip _ _ j p = f at hf hs
  generalize SteerModel.cellV (phases A w) κ p = v at hv hs
  refine ⟨hs f rfl, ?_⟩
  have hw : (((((v / 4096 : ℕ) : ℤ) : ZMod 16) + (f : ZMod 16)).val : ℤ) = ((v / 4096 : ℕ) + f) % 16 := by
    rw [← Int.cast_add, ZMod.val_intCast]; rfl
  generalize ((((v / 4096 : ℕ) : ℤ) : ZMod 16) + (f : ZMod 16)).val = W at hw
  let s : ℤ := (n + 2048) / 65536 + ((v / 4096 : ℕ) + f) / 16
  refine ⟨m - 8380417 * s - 523776 * W - (8 * (((v % 4096 : ℕ) : ℤ) - 2048) - 32768 * f) * 1023 / 64, ?_, ?_⟩
  · rw [abs_le]; simp only [s]; omega
  · have hq : ((8380417 : ℤ) : Fq) = 0 := by exact_mod_cast ZMod.natCast_self q
    rw [← hm, add_sub_cancel, Int.cast_sub, Int.cast_sub, Int.cast_mul, hq]
    push_cast; ring

/-- Open on the sum of the cells lies near the sum. -/
theorem rounds (r : AllLive.Row) (hb : r.bits = 10 ∨ r.bits = 11) (W : r.Party → Vec 6 Fq) :
    size (centred (∑ i, W i - r.opened (∑ i, r.cell (W i)))) ≤ r.N * (2 ^ (22 - r.bits) + 8) := by
  refine size_le_iff.2 fun p => ?_
  let c (i : r.Party) : ℕ := ((W i p).val + (W i p).val / 2 ^ 10) / 2 ^ (23 - r.bits)
  have e : ((∑ i, r.cell (W i)) p).val = (∑ i, c i) % 2 ^ r.bits := by
    rw [Finset.sum_apply, ← ZMod.val_natCast, Nat.cast_sum]; rfl
  have one (i) : 2 * c i * 8380417 ≤ 2 ^ (r.bits + 1) * (W i p).val ∧
      2 ^ (r.bits + 1) * (W i p).val ≤ 2 * c i * 8380417 + (2 * 8380417 + 2 ^ (r.bits + 1) * 8) := by
    have : (W i p).val < 8380417 := ZMod.val_lt _
    simp only [c]
    rcases hb with h | h <;> rw [h] <;> omega
  have lo := sum_le_sum fun i (_ : i ∈ univ) => (one i).1
  have hi := sum_le_sum fun i (_ : i ∈ univ) => (one i).2
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hi
  rw [← sum_mul, ← mul_sum, ← mul_sum] at lo hi
  have hq : ((8380417 : ℤ) : Fq) = 0 := by exact_mod_cast ZMod.natCast_self q
  refine size_le_of_int (e := (∑ i, (W i p).val : ℕ) - ((2 * ((∑ i, c i) % 2 ^ r.bits) + r.N) * q / 2 ^ (r.bits + 1) : ℕ) -
    8380417 * ((∑ i, c i) / 2 ^ r.bits : ℕ)) ?_ ?_
  · rw [Pi.sub_apply, AllLive.Row.opened, e, Finset.sum_apply, Int.cast_sub, Int.cast_mul, hq, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
      Nat.cast_sum]
    simp only [ZMod.natCast_zmod_val, zero_mul, sub_zero]
  · clear e
    generalize ∑ i, (W i p).val = a at lo hi ⊢
    generalize ∑ i, c i = b at lo hi ⊢
    unfold q
    rcases hb with h | h <;> rw [h] at lo hi ⊢ <;> omega
end AllLive.Tie.Near
