import NistP.Small.Aeneas.F521.Linear
/-! # From numbers to limbs and back -/
namespace NistP.Small.Aeneas.F521
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.Limbs fastp.p521.ElementP5219
set_option exponentiation.threshold 600

theorem num_testBit : ∀ (l : List U64) (v : ℕ), (num l).testBit v = (l[v / 64]!).val.testBit (v % 64)
  | [], v => by simp [num, wl, number]
  | a :: l, v => by
    rw [show num (a :: l) = 2 ^ 64 * num l + a.val from add_comm .., Nat.testBit_two_pow_mul_add _ (show a.val < 2 ^ 64 from a.bv.isLt)]
    split
    · rw [Nat.div_eq_of_lt ‹_›, Nat.mod_eq_of_lt ‹_›]; rfl
    · rw [num_testBit l, show v / 64 = (v - 64) / 64 + 1 by omega, show (v - 64) % 64 = v % 64 by omega]; rfl

theorem high_bit (x : U64) {j} (h : 64 ≤ j) : x.val.testBit j = false :=
  Nat.testBit_lt_two_pow ((show x.val < 2 ^ 64 from x.bv.isLt).trans_le (Nat.pow_le_pow_right two_pos h))

theorem index_bang (v : Nine) (i : Usize) (h : i.val < 9) : v.index_usize i ⦃ x => x = v.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos]
attribute [local step] index_bang

theorem set_bang (v : Nine) (k : Usize) (x : U64) (h : k.val < 9) (j : ℕ) : (v.set k x).val[j]! = if j = k.val then x else v.val[j]! := by
  have : k.val < v.val.length := by scalar_tac
  simp only [Std.Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set, this, if_true, eq_comm (a := j)]
  split <;> rfl

theorem size64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]

theorem set_limbs (w : Nine) : p521.P521.Insts.FastpWordsElement9.set w ⦃ r => ∀ j < 9, z r.val j = (num w.val / 2 ^ (58 * j) % 2 ^ 58 : ℕ) ⦄ := by
  apply spec_mono (array64 _ _ _ (fun j v => v = (num w.val / 2 ^ (58 * j) % 2 ^ 58 : ℕ)) fun i hi => ?_) fun _ h => h
  · simp only [set.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call]
    replace hi : i.val < 9 := hi
    step as ⟨a, ha⟩; step as ⟨k, hk⟩; step as ⟨x, hx⟩; step as ⟨s, hs⟩; step as ⟨lo, hlo⟩; step as ⟨k1, hk1⟩; step as ⟨k2, hk2⟩; step as ⟨y, hy⟩
    step as ⟨y1, hy1⟩; step as ⟨s1, hs1⟩; step as ⟨s2, hs2, _⟩; step as ⟨hi', hhi⟩; step as ⟨o, ho⟩; step as ⟨m, hm⟩
    rw [Nat.cast_inj, UScalar.val_and, hm, Nat.and_two_pow_sub_one_eq_mod, ho, UScalar.val_or, hlo, hhi, hy1, size64]
    refine Nat.eq_of_testBit_eq fun j => ?_
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.testBit_div_two_pow, num_testBit]
    have ey : y = w.val[k.val + 1]! := by rw [hy, hk2, hk1, hk]
    by_cases q : j < 58; swap
    · simp [q]
    by_cases c : s.val + j < 64
    · rw [show (j + 58 * i.val) / 64 = k.val by omega, show (j + 58 * i.val) % 64 = s.val + j by omega, ← hx]
      simp [q]; omega
    · rw [show (j + 58 * i.val) / 64 = k.val + 1 by omega, show (j + 58 * i.val) % 64 = j - s2.val - 1 by omega, ← ey, high_bit x (by omega)]
      simp [q, show j < 64 by omega, show s2.val ≤ j by omega, show j - s2.val < 64 by omega, show 1 ≤ j - s2.val by omega]

/-- The number in the first k limbs. -/
def part (l : List U64) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 ^ (58 * k) * (l[k]!).val + part l k

theorem set_spec (w : Nine) (h : num w.val < params521.p) : p521.P521.Insts.FastpWordsElement9.set w ⦃ r => format521.rep 0 (wl r.val) (num w.val) ⦄ := spec_mono (set_limbs w) fun r hr => by
  have p := p_eq
  generalize num w.val = n at *
  refine rep_iff.2 ⟨fun i hi => ?_, ?_⟩
  · rw [hr i hi]; interval_cases i <;> simp only [most, wd, if_true] <;> omega
  · rw [val9_congr hr, ← Int.cast_natCast n]; congr 1; rw [val9_eq]; omega

theorem set_any (w : Nine) : p521.P521.Insts.FastpWordsElement9.set w ⦃ r => ∃ v, format521.rep 7 (wl r.val) v ⦄ := spec_mono (set_limbs w) fun r hr =>
  ⟨_, rep_iff.2 ⟨fun i hi => by rw [hr i hi]; simp only [most, show ¬ 7 = 0 by decide, if_false]; split <;> omega, rfl⟩⟩

theorem get_spec (a : Nine) (u) (ha : format521.rep 7 (wl a.val) u) : p521.P521.Insts.FastpWordsElement9.get a ⦃ w => num w.val = u.val ⦄ := by
  unfold p521.P521.Insts.FastpWordsElement9.get p521.P521.Insts.FastpWordsElement9.get_loop
  apply spec_bind (canonical_below a u ha)
  rintro x ⟨hx, lt⟩
  rw [rep_iff] at hx
  obtain ⟨hx, rfl⟩ := hx
  have limb (j) (hj : j < 9) : UScalar.val (x.val[j]!) < 2 ^ 58 := by have := hx j hj; have := (most_seven hj).2.1; simp only [most, if_true, z] at *; omega
  have whole : (part x.val 9 : ℤ) = val9 (z x.val) := by simp only [val9_eq, part, z]; push_cast; ring
  apply loop.spec_decr_nat (fun s => 9 - s.1.start.val)
    (fun s => s.1.end = 9#usize ∧ s.1.start.val ≤ 9 ∧ part x.val s.1.start.val < 2 ^ (58 * s.1.start.val) ∧ num s.2.val = part x.val s.1.start.val)
  · rintro ⟨r, w⟩ ⟨he, hs, hp, hw⟩
    simp only at he hs hp hw
    unfold p521.P521.Insts.FastpWordsElement9.get_loop.body
    step as ⟨o, r', h1, h2⟩
    split at h1
    · obtain ⟨rfl, h1⟩ := h1
      have h9 : r.start.val < 9 := by scalar_tac
      have hl := limb _ h9
      simp only
      step as ⟨y, hy⟩; step as ⟨b, hb⟩; step as ⟨s, hs⟩; step as ⟨lo, hlo⟩; step as ⟨k, hk⟩; step as ⟨w0, hw0⟩; step as ⟨n0, hn0⟩; step as ⟨v, hv⟩
      step as ⟨y1, hy1⟩; step as ⟨s1, hs1⟩; step as ⟨s2, hs2, _⟩; step as ⟨hi, hhi⟩; step as ⟨k1, hk1⟩; step as ⟨k2, hk2⟩; step as ⟨w1, hw1⟩; step as ⟨n1, hn1⟩; step as ⟨t, ht⟩
      have ey : x.val[r.start.val]! = y := hy.symm
      rw [ey] at hl
      refine ⟨h2.trans he, by omega, ?_, ?_, by omega⟩
      · rw [h1, part, ey, Nat.mul_succ, pow_add]; nlinarith
      · refine Nat.eq_of_testBit_eq fun j => ?_
        have old := hw ▸ num_testBit w.val j
        have top (c : 58 * r.start.val ≤ j) : (part x.val r.start.val).testBit j = false := Nat.testBit_lt_two_pow (hp.trans_le (Nat.pow_le_pow_right two_pos c))
        have far {i} (c : 58 ≤ i) : y.val.testBit i = false := Nat.testBit_lt_two_pow (hl.trans_le (Nat.pow_le_pow_right two_pos c))
        have e0 : w0 = w.val[k.val]! := hw0
        have e1 : w1 = w.val[k.val + 1]! := by rw [hw1, hv, show k2.val = k.val + 1 by omega, set_bang _ _ _ (by omega), if_neg (by omega)]
        have et : t.val[j / 64]! = if j / 64 = k.val + 1 then n1 else if j / 64 = k.val then n0 else w.val[j / 64]! := by
          rw [ht, hv, set_bang _ _ _ (by omega), set_bang _ _ _ (by omega), show k2.val = k.val + 1 by omega]
        rw [h1, part, ey, Nat.testBit_two_pow_mul_add _ hp, num_testBit, et]
        split_ifs with c1 c2 c3 c4 c5
        · omega
        · rw [hn1, UScalar.val_or, Nat.testBit_or, e1, ← c1, ← old, top (by omega), hhi, hy1, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Bool.false_or]; congr 1; omega
        · rw [hn0, UScalar.val_or, Nat.testBit_or, e0, ← c3, ← old, hlo, size64, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]; simp [show ¬ s.val ≤ j % 64 by omega]
        · rw [hn0, UScalar.val_or, Nat.testBit_or, e0, ← c3, ← old, top (by omega), hlo, size64, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
          simp [show s.val ≤ j % 64 by omega, show j % 64 < 64 by omega, show j % 64 - s.val = j - 58 * r.start.val by omega]
        · exact old.symm
        · rw [← old, top (by omega), far (by omega)]
    · obtain ⟨rfl, h1⟩ := h1
      have e : r.start.val = 9 := by scalar_tac
      rw [e] at hw
      refine (spec_ok _).2 (show num w.val = _ from ?_)
      rw [hw, ← whole, Int.cast_natCast, ZMod.val_cast_of_lt (by omega)]
  · exact ⟨rfl, by simp, by simp [part], by simp [part, num, wl, number, List.replicate]⟩

end NistP.Small.Aeneas.F521
