import Refine.Serac.Statement.Cells
import Refine.Serac.Proof.Noise
/-! # The claims on normal forms and the verdict -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.profile (Profile Kind)
open Common (Bytes)
open _root_.MoulinCores (Scale firstCell Kit)

/-- a lies inside j, and equals it from bit i on. -/
def Inside (i a j : ℕ) : Bool := a &&& j == a && a / 2 ^ i == j / 2 ^ i
/-- The sum of the table over such a. -/
def partial' (t i j : ℕ) : ZMod 2 := ∑ a ∈ Finset.range 64, if t.testBit a && Inside i a j then 1 else 0
def val2 (b : Bool) : ZMod 2 := if b then 1 else 0
theorem val2_inj {a b : Bool} (h : val2 a = val2 b) : a = b := by revert a b; decide
theorem val2_xor (a b : Bool) : val2 (a ^^ b) = val2 a + val2 b := by revert a b; decide
theorem inside_zero : ∀ j < 64, ∀ a < 64, Inside 0 a j = (a == j) := by decide +kernel
theorem inside_succ : ∀ i < 6, ∀ j < 64, ∀ a < 64,
    Inside (i + 1) a j = if j.testBit i then (Inside i a j ^^ Inside i a (j ^^^ 2 ^ i)) else Inside i a j := by decide +kernel
theorem inside_last : ∀ n ≤ 6, ∀ j < 2 ^ n, ∀ a < 64, Inside n a j = (decide (a < 2 ^ n) && a &&& j == a) := by decide +kernel
theorem flip_lt : ∀ n ≤ 6, ∀ i < n, ∀ j < 2 ^ n, j ^^^ 2 ^ i < 2 ^ n ∧ (j.testBit i → ¬ (j ^^^ 2 ^ i).testBit i) := by decide +kernel
theorem between : ∀ j < 64, ∀ b < 64, ((Finset.range 64).filter fun a => b &&& a = b ∧ a &&& j = a).card % 2 = if b = j then 1 else 0 := by
  decide +kernel
theorem partial_zero (t : ℕ) {j : ℕ} (hj : j < 64) : partial' t 0 j = val2 (t.testBit j) := by
  rw [partial', Finset.sum_eq_single j (fun a ha e => by simp [inside_zero j hj a (Finset.mem_range.1 ha), e]) (by simp; omega)]
  simp [inside_zero j hj j hj, val2]
theorem partial_succ (t : ℕ) {i j : ℕ} (hi : i < 6) (hj : j < 64) :
    partial' t (i + 1) j = if j.testBit i then partial' t i j + partial' t i (j ^^^ 2 ^ i) else partial' t i j := by
  unfold partial'
  split
  · next c =>
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [inside_succ i hi j hj a (Finset.mem_range.1 ha), if_pos c]
    cases t.testBit a <;> cases Inside i a j <;> cases Inside i a (j ^^^ 2 ^ i) <;> decide
  · next c => exact Finset.sum_congr rfl fun a ha => by rw [inside_succ i hi j hj a (Finset.mem_range.1 ha), if_neg c]
theorem two_pow_le {n : ℕ} (hn : n ≤ 6) : 2 ^ n ≤ 64 := Nat.pow_le_pow_right (by omega) hn
theorem partial_last (t : ℕ) {n j : ℕ} (hn : n ≤ 6) (hj : j < 2 ^ n) : partial' t n j = val2 (decide (Sums n t j)) := by
  have e : partial' t n j = (((Finset.range (2 ^ n)).filter fun a => t.testBit a ∧ a &&& j = a).card : ℕ) := by
    rw [partial', Finset.sum_boole]
    congr 2; ext a
    have := two_pow_le hn
    simp only [Finset.mem_filter, Finset.mem_range]
    by_cases ha : a < 64
    · simp [inside_last n hn j hj a ha, ha]; tauto
    · constructor <;> intro h <;> omega
  rw [e, val2]
  split
  · next h => exact ZMod.natCast_eq_one_iff_odd.2 (show Sums n t j from of_decide_eq_true h)
  · next h => exact ZMod.natCast_eq_zero_iff_even.2 (Nat.not_odd_iff_even.1 fun c => h (decide_eq_true (show Sums n t j from c)))
theorem normal_bit {n : ℕ} (t : ℕ) {a : ℕ} (ha : a < 64) : (normal n t).testBit a = if a < 2 ^ n then decide (Sums n t a) else t.testBit a := by
  rw [normal, Nat.testBit_ofBits, dif_pos ha]
theorem sums_normal {n : ℕ} (hn : n ≤ 6) (table : ℕ) {j : ℕ} (hj : j < 2 ^ n) : Sums n (normal n table) j ↔ table.testBit j := by
  have l := two_pow_le hn
  have sub {a b : ℕ} (h : a &&& b = a) : a ≤ b := h ▸ Nat.and_le_right
  have last {a b : ℕ} (ha : a < 64) (hb : b < 2 ^ n) : Inside n a b = decide (a &&& b = a) := by
    rw [inside_last n hn b hb a ha]
    by_cases c : a &&& b = a
    · have := sub c; simp [c]; omega
    · simp [c]
  rw [← decide_eq_true_iff (p := Sums ..), Bool.coe_iff_coe]
  refine val2_inj ?_
  rw [← partial_last _ hn hj, ← partial_zero _ (show j < 64 by omega), partial', partial']
  have e (a) (ha : a ∈ Finset.range 64) : (if (normal n table).testBit a && Inside n a j then 1 else 0 : ZMod 2) =
      ∑ b ∈ Finset.range 64, if table.testBit b then (if b &&& a = b ∧ a &&& j = a then 1 else 0) else 0 := by
    have ha := Finset.mem_range.1 ha
    rw [last ha hj]
    by_cases c : a &&& j = a
    · have := sub c
      rw [normal_bit _ ha, if_pos (show a < 2 ^ n by omega), decide_eq_true c, Bool.and_true]
      refine (partial_last table hn (show a < 2 ^ n by omega)).symm.trans (Finset.sum_congr rfl fun b hb => ?_)
      rw [last (Finset.mem_range.1 hb) (by omega)]
      cases table.testBit b <;> simp [c]
    · simp [c]
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb := Finset.mem_range.1 hb
  rw [inside_zero j (by omega) b hb]
  cases table.testBit b
  · simp
  · simp only [if_true, Finset.sum_boole, Bool.true_and, beq_iff_eq]
    rw [← ZMod.natCast_mod, between j (by omega) b hb]
    split <;> simp

theorem level_spec (W : Words64) (t : ℕ) (n : ℕ) (m i : Usize) (out : U64) (hn : n ≤ 6) (hm : m.val = 2 ^ n) (hi : i.val < n)
    (h : ∀ j < 2 ^ n, val2 (out.val.testBit j) = partial' t i.val j) :
    tables.normal_loop0_loop0 ⟨0#usize, m⟩ out i ⦃ r => (∀ j < 2 ^ n, val2 (r.val.testBit j) = partial' t (i.val + 1) j) ∧
      ∀ j, 2 ^ n ≤ j → r.val.testBit j = out.val.testBit j ⦄ := by
  unfold tables.normal_loop0_loop0
  have l := two_pow_le hn
  have bits : UScalarTy.Usize.numBits = 64 := W
  refine index_loop _ (fun k (r : U64) => (∀ j < k, val2 (r.val.testBit j) = partial' t (i.val + 1) j) ∧
    ∀ j, k ≤ j ∨ ¬ j.testBit i.val → r.val.testBit j = out.val.testBit j) _ _ _ _ (by simp) ⟨by simp, fun _ _ => rfl⟩ ?_ ?_
  · intro j it it' r hj e ⟨I1, I2⟩
    rw [hm] at hj
    simp only [tables.normal_loop0_loop0.body, e, bind_tc_ok, Std.lift]
    step as ⟨a, ha⟩
    have bit : (a &&& 1#usize = 1#usize) ↔ j.val.testBit i.val := by
      rw [show (a &&& 1#usize = 1#usize) ↔ (a &&& 1#usize).val = 1 by scalar_tac, UScalar.val_and, ha]
      simp [Nat.testBit, Nat.and_comm]
    split
    · next c =>
      have c := bit.1 c
      obtain ⟨f1, f2⟩ := flip_lt n hn i.val hi j.val hj
      step as ⟨b, hb⟩
      have hb : b.val = 2 ^ i.val := by
        have : 2 ^ i.val ≤ 64 := two_pow_le (by omega)
        rw [hb, Nat.shiftLeft_eq, Usize.size, Usize.numBits, bits]; omega
      have hx : (j ^^^ b).val = j.val ^^^ 2 ^ i.val := by rw [UScalar.val_xor, hb]
      generalize j ^^^ b = x at hx
      step as ⟨y, hy⟩
      step as ⟨z, hz⟩
      have new (k : ℕ) : (r ^^^ z).val.testBit k = (r.val.testBit k ^^ (decide (k = j.val) && r.val.testBit x.val)) := by
        rw [UScalar.val_xor, Nat.testBit_xor, hz, UScalar.val_and, hy, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits],
          Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight]
        congr 1
        by_cases q : k = j.val
        · subst q; simp; omega
        · by_cases q' : j.val ≤ k
          · have : (1 : ℕ).testBit (k - j.val) = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
            simp [q, this]
          · simp [q, q']
      refine ⟨_, rfl, fun k hk => ?_, fun k hk => ?_⟩
      · by_cases q : k = j.val
        · rw [new, q, decide_eq_true rfl, Bool.true_and, val2_xor, I2 _ (.inl le_rfl), hx, I2 _ (.inr (f2 c)), h _ hj, h _ f1,
            partial_succ t (by omega) (by omega), if_pos c]
        · rw [new, decide_eq_false q, Bool.false_and, Bool.xor_false, I1 k (by omega)]
      · have q : k ≠ j.val := by rintro rfl; exact hk.elim (by omega) (· c)
        rw [new, decide_eq_false q, Bool.false_and, Bool.xor_false, I2 k (hk.imp_left (by omega))]
    · next c =>
      have c := mt bit.2 c
      refine (spec_ok _).2 ⟨_, rfl, fun k hk => ?_, fun k hk => I2 k (hk.imp_left (by omega))⟩
      by_cases q : k = j.val
      · rw [q, I2 _ (.inl le_rfl), h _ hj, partial_succ t (by omega) (by omega), if_neg c]
      · exact I1 k (by omega)
  · intro it it' r e ⟨I1, I2⟩
    simp only [tables.normal_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hm ▸ I1, fun j hj => I2 j (.inl (hm ▸ hj))⟩
@[step] theorem normal_spec (W : Words64) (table : U64) (n : Usize) (hn : n.val ≤ 6) :
    tables.normal table n ⦃ r => r.val = normal n.val table.val ⦄ := by
  unfold tables.normal tables.normal_loop0
  have l := two_pow_le hn
  have bits : UScalarTy.Usize.numBits = 64 := W
  refine index_loop _ (fun i (r : U64) => (∀ j < 2 ^ n.val, val2 (r.val.testBit j) = partial' table.val i j) ∧
    ∀ j, 2 ^ n.val ≤ j → r.val.testBit j = table.val.testBit j) _ _ _ _ (by simp)
    ⟨fun j hj => (partial_zero _ (by omega)).symm, fun _ _ => rfl⟩ ?_ ?_
  · intro i it it' r hi e ⟨I1, I2⟩
    simp only [tables.normal_loop0.body, e, bind_tc_ok]
    step as ⟨m, hm⟩
    have hm : m.val = 2 ^ n.val := by rw [hm, Nat.shiftLeft_eq, Usize.size, Usize.numBits, bits]; omega
    exact spec_bind (level_spec W table.val n.val m i r hn hm hi I1) fun r' h => (spec_ok _).2 ⟨_, rfl, h.1, fun j hj => (h.2 j hj).trans (I2 j hj)⟩
  · intro it it' r e ⟨I1, I2⟩
    simp only [tables.normal_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, Nat.eq_of_testBit_eq fun a => ?_⟩
    by_cases ha : a < 64
    · rw [normal_bit _ ha]
      split
      · exact val2_inj ((I1 a ‹_›).trans (partial_last _ hn ‹_›))
      · exact I2 a (by omega)
    · rw [normal, Nat.testBit_ofBits, dif_neg ha]
      exact Nat.testBit_lt_two_pow (r.hBounds.trans_le (Nat.pow_le_pow_right (by omega) (by simpa using ha)))
@[step] theorem tableRow_spec (k : Usize) (h : Scale k.val) : tables.row k ⦃ r => [320, 384, 480][r.val]? = some k.val ⦄ := by
  unfold tables.row
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  · have := Bool.toNat_le (decide (k > 320#usize)); have := Bool.toNat_le (decide (k > 384#usize)); scalar_tac
  · rcases h with h | h | h <;> simp [hc, ha, hb, h]
theorem cellOf_eq (d : ℕ) : cellOf d = (204800 * 64 * d + 2288745 * wideP + 204800 * wideP - 1) / (204800 * wideP) % 64 := by
  have : ⌈(64 * d / wideP + 2288745 / 204800 : ℚ)⌉ = ((204800 * 64 * d + 2288745 * wideP + 204800 * wideP - 1) / (204800 * wideP) : ℕ) := by
    have e : wideP = 362484545617921 := by decide +kernel
    rw [Int.ceil_eq_iff, e]
    generalize hn : (204800 * 64 * d + 2288745 * 362484545617921 + 204800 * 362484545617921 - 1) / (204800 * 362484545617921) = n
    have h1 : 204800 * 362484545617921 * n < 204800 * 64 * d + 2288745 * 362484545617921 + 204800 * 362484545617921 := by omega
    have h2 : 204800 * 64 * d + 2288745 * 362484545617921 ≤ 204800 * 362484545617921 * n := by omega
    have h1 := (Nat.cast_lt (α := ℚ)).2 h1
    have h2 := (Nat.cast_le (α := ℚ)).2 h2
    push_cast at h1 h2 ⊢
    constructor <;> linarith
  rw [cellOf, this]; omega
theorem cellOf_lt (d : ℕ) : cellOf d < 64 := by rw [cellOf_eq]; omega
theorem primeP_spec : seed_engine.prime.P ⦃ r => r.val = wideP ⦄ := by
  unfold seed_engine.prime.P
  step*
  all_goals simp_all [wideP, q, U64.size, U64.numBits]
@[step] theorem first_cell_spec (W : Words64) (d : U64) : kits.first_cell d ⦃ r => r.val = cellOf d.val ⦄ := by
  unfold kits.first_cell
  have e : wideP = 362484545617921 := by decide +kernel
  have : d.val < 2 ^ 64 := d.hBounds
  refine spec_bind primeP_spec fun a ha => ?_
  step as ⟨a1, h1⟩
  have h1 : a1.val = wideP := by rw [h1, ← ha]; scalar_tac
  step as ⟨u, hu⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  have h3 : i3.val = d.val := by rw [h3]; scalar_tac
  step as ⟨i4, h4⟩
  refine spec_bind primeP_spec fun b hb => ?_
  step as ⟨i6, h6⟩
  have h6 : i6.val = wideP := by rw [h6, ← hb]; scalar_tac
  step as ⟨i7, h7⟩
  step as ⟨i8, h8⟩
  step as ⟨i9, h9⟩
  step as ⟨i10, h10⟩
  rw [UScalar.cast_val_eq, show UScalarTy.Usize.numBits = 64 from W, cellOf_eq, h10, h9, h8, h4, h7, hu, h2, h3, h6, h1]
  omega
theorem rotated : ∀ c < 64, ((BitVec.ofNat 64 (2 ^ 33 - 1)).rotateLeft c).toNat = Nat.ofBits fun j : Fin 64 => decide ((j.val + 64 - c) % 64 ≤ 32) := by
  decide +kernel
@[step] theorem verdict_spec (W : Words64) (d : U64) : kits.verdict d ⦃ r => r.val = verdict d.val ⦄ := by
  unfold kits.verdict
  step as ⟨a, ha⟩
  have ha : a.val = 2 ^ 33 := by rw [ha]; simp [U64.size, U64.numBits]
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  have l := cellOf_lt d.val
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (normal_spec W _ _ (by simp)) fun r hr => ?_
  have e : b.bv = BitVec.ofNat 64 (2 ^ 33 - 1) := BitVec.eq_of_toNat_eq (by rw [show b.bv.toNat = b.val from rfl, hb, ha]; rfl)
  have e' : (UScalar.cast .U32 c).val = cellOf d.val := by rw [← hc]; scalar_tac
  rw [hr, verdict, ← rotated _ l, ← e, ← e']
  rfl

theorem cells_holds : Cells := fun W => ⟨normal_spec W, tableRow_spec, fun d => ⟨first_cell_spec W d, verdict_spec W d⟩⟩
theorem verdicts_holds : Verdicts := by
  refine ⟨fun n hn t j hj => sums_normal hn t hj, fun k D hk => ?_⟩
  have e : (cellOf D.val : ℤ) = firstCell k D % 64 := by
    have l : MoulinCores.level k / MoulinCores.circle k = 22887.45 / 131072 := by
      rcases hk with rfl | rfl | rfl <;> norm_num [MoulinCores.level, MoulinCores.circle, MoulinCores.stepSize]
    rw [cellOf, firstCell, l, Int.toNat_of_nonneg (by omega), ← Rat.ceil_cast (α := ℝ)]
    congr 2
    generalize D.val = d
    rw [show MoulinCores.prime = wideP from rfl]
    push_cast
    ring
  refine ⟨e, fun κ => ?_⟩
  have c : κ.cell < 64 := by rw [Kit.cell]; omega
  have := cellOf_lt D.val
  rw [verdict, sums_normal le_rfl _ c, Nat.testBit_ofBits, dif_pos c, decide_eq_true_iff, Kit.Passes]
  dsimp only
  omega

end Refine.Serac.Proof
