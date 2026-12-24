import Aggregate.Honest.Proof.Kernel.Rows
import Aggregate.Honest.Proof.Permutation
open Aggregate.Iop.Keccak

/-! # The tests on calls and on products of bits are sound -/

open Finset Aggregate.Iop Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Kernel Aggregate.Iop.Fields
open Aggregate.Honest.Permutation (bz bz_xor bz_and bz_not)

namespace Aggregate.Honest.Kernel

theorem bit_copies {m : ℕ} (hm : m < 2 ^ 64) {z : ℕ} (hz : z < 64) : ∀ {k u : ℕ}, u < k →
    (copies m k).testBit (64 * u + z) = m.testBit z
  | k + 1, 0, _ => by
    show (2 ^ 64 * copies m k + m).testBit _ = _
    rw [Nat.testBit_two_pow_mul_add _ hm, if_pos (by omega), mul_zero, zero_add]
  | k + 1, u + 1, h => by
    show (2 ^ 64 * copies m k + m).testBit _ = _
    rw [Nat.testBit_two_pow_mul_add _ hm, if_neg (by omega), show 64 * (u + 1) + z - 64 = 64 * u + z by omega,
      bit_copies hm hz (by omega)]

theorem bit_low {u r z : ℕ} (hu : u < 64) (hr : r < 64) (hz : z < 64) : (lowMask r).testBit (64 * u + z) = decide (z < r) := by
  have : 2 ^ r ≤ 2 ^ 64 := Nat.pow_le_pow_right two_pos hr.le
  have p : 0 < 2 ^ r := by positivity
  rw [show lowMask r = copies (2 ^ r - 1) 64 from rfl, bit_copies (by omega) hz hu, Nat.testBit_two_pow_sub_one]
theorem bit_all {u z : ℕ} (hu : u < 64) (hz : z < 64) : allMask.testBit (64 * u + z) = true := by
  rw [show allMask = copies (2 ^ 64 - 1) 64 from rfl, bit_copies (by norm_num) hz hu, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hz
theorem rot_eq (x r : ℕ) : rotK x r = (x <<< r &&& (allMask ^^^ lowMask r)) ^^^ (x >>> (64 - r) &&& lowMask r) := rfl
theorem bit_rot (x : ℕ) {u : ℕ} (hu : u < 64) (r z : Fin 64) :
    (rotK x r).testBit (64 * u + z) = x.testBit (64 * u + (z - r).val) := by
  have hr := r.2
  have hz := z.2
  have lo := bit_low hu hr hz
  have all := bit_all hu hz
  rw [rot_eq]
  generalize lowMask r = A at lo ⊢
  generalize allMask = B at all ⊢
  simp only [Nat.testBit_xor, Nat.testBit_and, lo, all, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Fin.sub_def]
  by_cases h : z.val < r.val
  · simp only [h, decide_true, Bool.xor_self, Bool.and_false, Bool.and_true, Bool.false_xor]
    congr 1; omega
  · simp only [h, decide_false, Bool.xor_false, Bool.and_false, Bool.and_true, show 64 * u + z.val ≥ r.val by omega,
      decide_true, Bool.true_and]
    congr 1; omega

theorem keepK_eq {α : Type} (z : α) (f : ℕ → ℕ) : ∀ n i (k : List ℕ → α), keepK z f n i k = k ((List.range' i n).map f)
  | 0, _, _ => rfl
  | n + 1, i, k => keepK_eq z f n (i + 1) fun l => k (f i :: l)
theorem nth_map (f : ℕ → ℕ) : ∀ n i j, j < n → nth ((List.range' i n).map f) j = f (i + j)
  | _ + 1, _, 0, _ => rfl
  | n + 1, i, j + 1, h => (nth_map f n (i + 1) j (by omega)).trans (by rw [Nat.add_right_comm, Nat.add_assoc])
theorem nth_kept (f : ℕ → ℕ) {n j : ℕ} (h : j < n) : nth ((List.range' 0 n).map f) j = f j := by
  rw [nth_map f n 0 j h, Nat.zero_add]

/-- State u among the 64 that the lanes hold. -/
noncomputable def state (a : List ℕ) (u : ℕ) : State (ZMod 2) := fun x y z => bz ((nth a (lane x y)).testBit (64 * u + z))

theorem tables : ∀ x y : Fin 5, lane x y < 25 ∧ nth sources (lane x y) = lane (x + 3 * y) x ∧
    nth offs (lane x y) = (RHO x y).val ∧ Nat.mod (lane x y) 5 = x ∧ next (lane x y) 1 = lane (x + 1) y ∧
    next (lane x y) 2 = lane (x + 2) y ∧ (lane x y = 0 ↔ x = 0 ∧ y = 0) ∧
    Nat.mod (Nat.add x 4) 5 = (x - 1).val ∧ Nat.mod (Nat.add x 1) 5 = (x + 1).val := by decide +kernel

theorem round_sound {rc : ℕ} (hrc : rc < 2 ^ 64) {a k} (h : roundK rc a k = true) : ∃ b, k b = true ∧ ∀ u < 64,
    state b u = Keccak.iota rc (chi (piStep (rhoStep (theta (state a u))))) := by
  simp only [roundK, keepK_eq] at h
  refine ⟨_, h, fun u hu => ?_⟩
  have par : ∀ (x : Fin 5) (z : Fin 64), bz ((parity a x).testBit (64 * u + z)) = ∑ y, state a u x y z := fun x z => by
    simp only [parity, Nat.xor_eq, Nat.testBit_xor, bz_xor, Fin.sum_univ_five, add_assoc]
    rfl
  have mv : ∀ (x y : Fin 5) (z : Fin 64), bz ((nth ((List.range' 0 25).map (moved a ((List.range' 0 5).map
      (mixed ((List.range' 0 5).map (parity a)))))) (lane x y)).testBit (64 * u + z)) =
      piStep (rhoStep (theta (state a u))) x y z := fun x y z => by
    obtain ⟨h1, h2, -⟩ := tables x y
    obtain ⟨-, -, g3, g4, -, -, -, g8, g9⟩ := tables (x + 3 * y) x
    rw [nth_kept _ h1]
    show bz ((rotK (Nat.xor (nth a (nth sources _)) (nth _ (Nat.mod (nth sources _) 5))) (nth offs (nth sources _))).testBit _) = _
    rw [h2, g3, g4, bit_rot _ hu, nth_kept _ (Fin.is_lt _), mixed, g8, g9, nth_kept _ (Fin.is_lt _), nth_kept _ (Fin.is_lt _)]
    simp only [Nat.xor_eq, Nat.testBit_xor, bz_xor, show ∀ v z, (rotK v 1).testBit (64 * u + (z : Fin 64)) = _ from
      fun v z => bit_rot v hu 1 z, par, piStep, rhoStep, theta, add_assoc]
    rfl
  funext x y z
  obtain ⟨h1, -, -, -, h5, h6, h7, -⟩ := tables x y
  rw [state, nth_kept _ h1]
  show bz ((Nat.xor (Nat.xor (nth _ _) (Nat.xor (Nat.land (nth _ (next _ 1)) (nth _ (next _ 2))) (nth _ (next _ 2))))
    (@Nat.rec (fun _ => ℕ) (copies rc 64) (fun _ _ => 0) (lane x y))).testBit _) = _
  simp only [h5, h6, Nat.xor_eq, Nat.land_eq, Nat.testBit_xor, Nat.testBit_and, bz_xor, bz_and, mv, Keccak.iota, chi, ← h7]
  congr 1
  · ring
  · cases lane x y
    · simp only [if_true]
      exact congrArg bz (bit_copies hrc z.2 hu)
    · simp [bz]

theorem rounds_sound {k} : ∀ {rcs : List ℕ} {a}, (∀ rc ∈ rcs, rc < 2 ^ 64) → roundsK k rcs a = true → ∃ b, k b = true ∧
    ∀ u < 64, state b u = rcs.foldl
      (fun A rc => Keccak.iota rc (chi (piStep (rhoStep (theta A))))) (state a u)
  | [], a, _, h => ⟨a, h, fun _ _ => rfl⟩
  | rc :: rcs, a, hr, h => by
    obtain ⟨b, hb, e⟩ := round_sound (hr rc (.head _)) h
    obtain ⟨c, hc, e'⟩ := rounds_sound (fun r h => hr r (.tail _ h)) hb
    exact ⟨c, hc, fun u hu => by rw [e' u hu, e u hu]; rfl⟩

variable {T : Tab} {ly : Layout}

theorem word_bit (hl : ly.lu = 6) {u c : ℕ} (hu : u < 64) (hc : c < 64) (b : ℕ) (z : Fin 64) :
    Keccak.word β ly (table T) (u + 2 ^ ly.lu * b) c z = bz ((laneK T b c).testBit (64 * u + z)) := by
  rw [Keccak.word, ← (word_eq hl _ hc).2, bit_word, hl]
  show _ = bz ((colK T (64 * b + c)).testBit _)
  have : (wordK T (u + 2 ^ 6 * b) c).testBit z = (colK T (64 * b + c)).testBit (64 * u + z) := by
    show (colK T (64 * ((u + 2 ^ 6 * b) / 64) + c) >>> (64 * ((u + 2 ^ 6 * b) % 64)) % 2 ^ 64).testBit z = _
    rw [Nat.testBit_mod_two_pow, decide_eq_true z.2, Bool.true_and, Nat.testBit_shiftRight,
      show (u + 2 ^ 6 * b) / 64 = b by omega, show (u + 2 ^ 6 * b) % 64 = u by omega]
  rw [this]
  rfl

theorem bank_sound (hl : ly.lu = 6) (hn : ly.nn = 0) {b u : ℕ} (hu : u < 64) (h : bankK T b = true) :
    UnitOk β ly (table T) b (u + 2 ^ ly.lu * b) := by
  rw [bankK, keepK_eq] at h
  obtain ⟨a, ha, ea⟩ := rounds_sound (by decide) h
  obtain ⟨h1, h2⟩ := and_rec.1 ha
  obtain ⟨o, ho, eo⟩ := rounds_sound (by decide) h2
  obtain ⟨h3, h4⟩ := and_rec.1 ho
  have mid : state a u = middle β ly (table T) (u + 2 ^ ly.lu * b) := by
    funext x y z
    have := (tables x y).1
    rw [middle, word_bit hl hu (by omega), state, Nat.eq_of_beq_eq_true (allK_spec h1 _ (Nat.zero_le _) (by omega))]
    rfl
  have out : run 1 (middle β ly (table T) (u + 2 ^ ly.lu * b)) 6 = state o u := by
    rw [← mid, eo u hu]; rfl
  unfold UnitOk
  simp only [half_zero, half_one]
  refine ⟨?_, fun x y => ⟨fun h7 => funext fun z => ?_, fun _ h17 => funext fun z => ?_⟩⟩
  · rw [← mid, ea u hu]
    refine congrArg (run 0 · 6) (Eq.symm (funext₃ fun x y z => ?_))
    have := (tables x y).1
    show bz ((nth _ (lane x y)).testBit _) = _
    rw [nth_kept _ this, sIn]
    simp only [rec_cond, Bool.cond_eq_ite, Nat.ble_eq, hn, zero_le, true_and]
    have w : ∀ c, c < 64 → _ := fun c hc => (word_bit (T := T) hl hu hc b z).symm
    split_ifs <;> first | omega | exact w _ (by omega) | exact w (lane x y - 1) (by omega) | simp [bz]
  · rw [out, word_bit hl hu (by omega), state, Nat.eq_of_beq_eq_true (allK_spec h3 _ (Nat.zero_le _) (by omega))]
    rfl
  · have := (tables x y).1
    rw [out, word_bit hl hu (by omega), state, Nat.eq_of_beq_eq_true (allK_spec h4 _ h17 (by omega))]
    rfl

theorem ands_sound (hl : ly.lu = 6) {b u : ℕ} (hu : u < 64) (h : andsK T b = true) :
    AndOk β ly (table T) (u + 2 ^ ly.lu * b) := fun y hy z => by
  have e : laneK T b (16 + y) = laneK T b y &&& laneK T b (8 + y) :=
    Nat.eq_of_beq_eq_true (allK_spec h y (Nat.zero_le _) (by omega))
  rw [word_bit hl hu (by omega), word_bit hl hu (by omega), word_bit hl hu (by omega), e, Nat.testBit_and, bz_and]

end Aggregate.Honest.Kernel
