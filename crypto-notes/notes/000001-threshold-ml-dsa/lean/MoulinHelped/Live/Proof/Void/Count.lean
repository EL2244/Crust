import MoulinHelped.Live.Proof.Void.True
import MoulinHelped.Proof.Findings.DrawsCoin
import MoulinHelped.Proof.Findings.FamilyShift
open MoulinMajority
open Moulin
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Find
open scoped ENNReal
variable {G : Setup}

theorem signBit_neg {x : Fp} (h : x ≠ 0) : signBit (-x) = !signBit x := by
  have hr : sqrtLow (x ^ 2) * sqrtLow (x ^ 2) = x * x := by rw [sq]; exact (Up.root_spec x).2
  have two : (2 : Fp) ≠ 0 := by decide
  have up : (2 : Fp)⁻¹ * (1 + 1) = 1 := by rw [one_add_one_eq_two]; exact inv_mul_cancel₀ two
  unfold signBit
  rw [neg_sq]
  rcases mul_self_eq_mul_self_iff.1 hr with e | e <;> rw [e]
  · simp [inv_mul_cancel₀ h, up]
  · simp [inv_mul_cancel₀ h, up]
def half (b : Bool) : Finset Fp := {x | x ≠ 0 ∧ signBit x = b}
theorem half_card (b : Bool) : 2 * #(half b) ≤ Moulin.P := by
  have le : #(half b) ≤ #(half !b) := card_le_card_of_injOn (-·) (fun x hx => by
    obtain ⟨h0, hb⟩ := (mem_filter.1 hx).2
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, neg_ne_zero.2 h0, by rw [signBit_neg h0, hb]⟩)) neg_injective.injOn
  have d : Disjoint (half b) (half !b) := disjoint_left.2 fun x h h' => by
    have := (mem_filter.1 h).2.2.symm.trans (mem_filter.1 h').2.2
    cases b <;> cases this
  have := card_le_univ (half b ∪ half !b)
  rw [card_union_of_disjoint d, ZMod.card] at this
  omega
theorem signs_card {n : ℕ} (A : Finset ℕ) (s : Finset (Fin n → Fp))
    (h : ∀ y ∈ s, ∃ N ∈ A, ∀ l : Fin n, y l ≠ 0 ∧ signBit (y l) = N.testBit l) : 2 ^ n * #s ≤ #A * Moulin.P ^ n := by
  have sub : s ⊆ A.biUnion fun N => Fintype.piFinset fun l : Fin n => half (N.testBit l) := fun y hy =>
    let ⟨N, hN, e⟩ := h y hy
    mem_biUnion.2 ⟨N, hN, Fintype.mem_piFinset.2 fun l => mem_filter.2 ⟨mem_univ _, e l⟩⟩
  have one (N : ℕ) : 2 ^ n * #(Fintype.piFinset fun l : Fin n => half (N.testBit l)) ≤ Moulin.P ^ n := by
    rw [Fintype.card_piFinset]
    calc 2 ^ n * ∏ l : Fin n, #(half (N.testBit l)) = ∏ l : Fin n, 2 * #(half (N.testBit l)) := by
          rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      _ ≤ ∏ _l : Fin n, Moulin.P := prod_le_prod' fun l _ => half_card _
      _ = Moulin.P ^ n := by rw [prod_const, card_univ, Fintype.card_fin]
  refine (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [mul_sum]
  exact sum_le_card_nsmul _ _ _ fun N _ => one N
def oversAt (n : ℕ) : Finset (Fin n → Fp) := {y | Over44 fun l => if h : l < n then y ⟨l, h⟩ else 0}
theorem mem_oversAt {n : ℕ} {y} : y ∈ oversAt n ↔ Over44 fun l => if h : l < n then y ⟨l, h⟩ else 0 := by simp only [oversAt, mem_filter, mem_univ, true_and]
@[irreducible] def overs : Finset (Fin 44 → Fp) := oversAt 44
theorem mem_overs {y} : y ∈ overs ↔ Over44 fun l => if h : l < 44 then y ⟨l, h⟩ else 0 := by unfold overs; exact mem_oversAt
theorem overs_le (a b : ℕ) (ha : a = Moulin.P) (hb : b = 2 ^ 44) : 2 ^ 44 * #overs ≤ (b - a) * Moulin.P ^ 44 := by
  rw [← Nat.card_Ico a b]
  refine signs_card _ _ fun y hy => ?_
  obtain ⟨h0, hP⟩ := mem_overs.1 hy
  refine ⟨_, mem_Ico.2 ⟨ha.trans_le hP, (bitsum_lt 44 _).trans_eq hb.symm⟩, fun l => ⟨?_, ?_⟩⟩
  · have := h0 l l.2
    simpa only [dif_pos l.2] using this
  · have := testBit_of_bitsum 44 (fun l => signBit (if h : l < 44 then y ⟨l, h⟩ else 0)) _ rfl l l.2
    simpa only [dif_pos l.2] using this
theorem overs_card : 2 ^ 44 * #overs ≤ (2 ^ 44 - Moulin.P) * Moulin.P ^ 44 := overs_le _ _ rfl rfl
def gateShift (K : ℕ) {N : ℕ} (x : Fin N → Fin 44 → Fp) : Vals := fun n =>
  (∑ k : Fin N, ∑ l : Fin 44, if n = gateAt K k + l then x k l else 0, 0)
theorem gateShift_at (K : ℕ) {N : ℕ} (x : Fin N → Fin 44 → Fp) (k : Fin N) (l : Fin 44) : (gateShift K x (gateAt K k + l)).1 = x k l := by
  have same (k' : Fin N) (l' : Fin 44) (e : gateAt K k + l = gateAt K k' + l') : k' = k ∧ l' = l := by
    unfold gateAt at e
    obtain rfl : k' = k := Fin.ext (by omega)
    exact ⟨rfl, Fin.ext (by omega)⟩
  simp only [gateShift]
  rw [sum_eq_single k (fun k' _ n => sum_eq_zero fun l' _ => if_neg fun e => n (same k' l' e).1) (by simp),
    sum_eq_single l (fun l' _ n => if_neg fun e => n (same k l' e).2) (by simp), if_pos rfl]
theorem pow_eight {x y a M c N : ℕ} (h : x * a ≤ y * M) (n : c * y ^ N ≤ x ^ N) (hx : 0 < x) : c * a ^ N ≤ M ^ N := by
  have h := Nat.pow_le_pow_left h N
  rw [mul_pow, mul_pow] at h
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos hx N)
  calc x ^ N * (c * a ^ N) = c * (x ^ N * a ^ N) := by ring
    _ ≤ c * (y ^ N * M ^ N) := Nat.mul_le_mul_left _ h
    _ = c * y ^ N * M ^ N := (mul_assoc ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ n
theorem void_number {N e : ℕ} (h : 2 ^ e * (2 ^ 44 - Moulin.P) ^ N ≤ (2 ^ 44) ^ N) :
    ((#overs ^ N : ℕ) : ℝ≥0∞) / Fintype.card (Fin N → Fin 44 → Fp) ≤ .ofReal (1 / 2 ^ e) := by
  have c : Fintype.card (Fin N → Fin 44 → Fp) = (Moulin.P ^ 44) ^ N := by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have le : 2 ^ e * #overs ^ N ≤ (Moulin.P ^ 44) ^ N := pow_eight overs_card h (by norm_num)
  rw [c, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]
  generalize (Moulin.P ^ 44) ^ N = M at le
  generalize #overs ^ N = a at le
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_div, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp)), mul_comm]
  exact_mod_cast le
/-- The chance that all attempts of a batch of K attempts are void. -/
def voidAt (K : ℕ) : ℝ≥0∞ := .ofReal (1 / 2 ^ if 8 ≤ K then 62 else 31)
set_option exponentiation.threshold 800 in
theorem void_gates (K : ℕ) : ((#overs ^ gates K : ℕ) : ℝ≥0∞) / Fintype.card (Fin (gates K) → Fin 44 → Fp) ≤ voidAt K := by
  refine void_number ?_
  unfold gates
  split_ifs <;> norm_num
theorem voidAt_le (K : ℕ) : voidAt K ≤ .ofReal (1 / 2 ^ 31) :=
  ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by split_ifs <;> omega)))
theorem void_fixed (sb : ShiftBound) {g : Oracles} (B : Cheaters G) (S : List (Party G)) (i : Party G) (key : KeyInfo) (K : Size) (m : CoordRuns G)
    (b : B.σ) {z : St (later G g)} (hG : G.Ok) (hz : Reaches g (.empty, GameState.init.2, false) z) (ht : (batchTask S key K).Ok)
    (planned : Planned) (shifts : Shifts) (hk : (batchTask S key K).slots = 0) :
    fixedMean g B S i key K m b z (VoidOf K.attempts) ≤ voidAt K.attempts := by
  set t := batchTask S key K with htd
  obtain ⟨shift, spec⟩ := plain_shift shifts hG (planned G hG) ht rfl hk
  have h4 : 4 ≤ K.attempts := ht.2.2.2.1
  have hc : 62716 * K.attempts ≤ (t.plan.count t false).1 := by
    show t.plan.signs ≤ (t.plan.signs + t.plan.masks + 32 + 16 * t.plan.k1 + 16 * t.plan.k2, 16).1
    omega
  refine (sb G g B S i key K m b z (Fin (gates K.attempts) → Fin 44 → Fp) (fun x => shift (gateShift K.attempts x)) _ (#overs ^ gates K.attempts) hG hz ht
    (fun x => (spec _).1) fun C hC T => ?_).trans (void_gates _)
  refine (count_of_imp _ (fun (k : Fin (gates K.attempts)) (l : Fin 44) => totalsOf t (C.holds T) false (gateAt K.attempts k + l))
    (Fintype.piFinset fun _ => overs) fun x hx => Fintype.mem_piFinset.2 fun k => mem_overs.2 ?_).trans_eq
    (by rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin])
  have e (l : ℕ) (hl : l < 44) : totalsOf t (C.holds (T + shift (gateShift K.attempts x))) false (gateAt K.attempts k + l) =
      totalsOf t (C.holds T) false (gateAt K.attempts k + l) + x k ⟨l, hl⟩ := by
    have lt : gateAt K.attempts k + l < (t.plan.count t false).1 := by
      have : k.val < 2 * K.attempts := k.2.trans_le (by unfold gates; split_ifs <;> omega)
      unfold gateAt; omega
    rw [(spec _).2 C hC T, cut, if_pos lt]
    exact congrArg _ (gateShift_at K.attempts x k ⟨l, hl⟩)
  obtain ⟨h0, hP⟩ := hx k k.2
  refine ⟨fun l hl => ?_, hP.trans_eq (sum_congr rfl fun l hl => ?_)⟩
  · simpa only [dif_pos hl, Pi.add_apply, ← e l hl] using h0 l hl
  · simp only [dif_pos (mem_range.1 hl), Pi.add_apply, ← e l (mem_range.1 hl)]
    rfl
end MoulinHelped.Live
