import Refine.Yedoma.Statement.Deal
import Refine.Yedoma.Proof.Basics
import Refine.SeedEngine.Proof.Wire.Copy
/-! # Two squares of 32 by 32 bits, turned -/
namespace Refine.Yedoma.Deal
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma

abbrev Square := Array U64 32#usize
/-- Bit j of word i. -/
def at' (x : Square) (p : ℕ × ℕ) : Bool := (x.val[p.1]!).val.testBit p.2
/-- The place from which a step at distance s takes bit j of word i. -/
def source (s : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 % (2 * s) < s then (if p.2 % (2 * s) < s then p else (p.1 + s, p.2 - s)) else if p.2 % (2 * s) < s then (p.1 - s, p.2 + s) else p
def Steps (s : ℕ) : Prop := s = 1 ∨ s = 2 ∨ s = 4 ∨ s = 8 ∨ s = 16
def Masks (m : U64) (s : ℕ) : Prop := ∀ j < 64, m.val.testBit j = decide (j % (2 * s) < s)

theorem word_bits {u v m t a : U64} {s : ℕ} (hs : Steps s) (hm : Masks m s) {w : U64} (hw : w.val = u.val >>> s)
    (ht : t = (w ^^^ v) &&& m) (ha : a.val = t.val <<< s % U64.size) (j : ℕ) (hj : j < 64) :
    (u ^^^ a).val.testBit j = (if j % (2 * s) < s then u.val.testBit j else v.val.testBit (j - s)) ∧
    (v ^^^ t).val.testBit j = if j % (2 * s) < s then u.val.testBit (j + s) else v.val.testBit j := by
  have tb : ∀ k < 64, t.val.testBit k = ((u.val.testBit (s + k) ^^ v.val.testBit k) && decide (k % (2 * s) < s)) := fun k hk => by
    rw [ht, UScalar.val_and, UScalar.val_xor, Nat.testBit_and, Nat.testBit_xor, hw, Nat.testBit_shiftRight, hm k hk]
  rw [UScalar.val_xor, UScalar.val_xor, Nat.testBit_xor, Nat.testBit_xor, SeedEngine.Proof.Copy.shl_bit ha j hj, tb j hj]
  constructor
  · by_cases h : s ≤ j
    · rw [tb (j - s) (by omega), show s + (j - s) = j by omega]
      by_cases h' : j % (2 * s) < s
      · have : ¬ (j - s) % (2 * s) < s := by rcases hs with rfl | rfl | rfl | rfl | rfl <;> omega
        simp [h', this]
      · have : (j - s) % (2 * s) < s := by rcases hs with rfl | rfl | rfl | rfl | rfl <;> omega
        simp [h, h', this]
    · have : j % (2 * s) < s := by rcases hs with rfl | rfl | rfl | rfl | rfl <;> omega
      simp [h, this]
  · by_cases h' : j % (2 * s) < s <;> cases v.val.testBit j <;> simp [h', add_comm]

/-- The words before a, and those from a to k and from a + s to k + s, have taken their bits. -/
def Swapped (x : Square) (s a k : ℕ) (y : Square) : Prop := ∀ i < 32, ∀ j < 64,
  at' y (i, j) = if i < k ∨ a + s ≤ i ∧ i < k + s then at' x (source s (i, j)) else at' x (i, j)

theorem inner_spec (x y : Square) (step a b : Usize) (m : U64) (hs : Steps step.val) (hm : Masks m step.val)
    (ha : a.val % (2 * step.val) = 0) (ha' : a.val + 2 * step.val ≤ 32) (hb : b.val = a.val + step.val) (h : Swapped x step.val a.val a.val y) :
    deal.swap_loop0_loop0 ⟨a, b⟩ y step m ⦃ r => Swapped x step.val (a.val + 2 * step.val) (a.val + 2 * step.val) r ⦄ := by
  unfold deal.swap_loop0_loop0
  refine index_loop _ (fun k z => a.val ≤ k ∧ Swapped x step.val a.val k z) _ a b y (by omega) ⟨le_rfl, h⟩ ?_ ?_
  · rintro i it it' z h2 e ⟨h1, hz⟩
    simp only [deal.swap_loop0_loop0.body, e, bind_tc_ok]
    have h32 : i.val + step.val < 32 := by omega
    have : step.val < 64 := by omega
    step as ⟨u, hu⟩
    step as ⟨w, hw⟩
    step as ⟨k, hk⟩
    step as ⟨v, hv⟩
    step as ⟨p, hp⟩
    step as ⟨t, ht⟩
    step as ⟨c, hc⟩
    step as ⟨u', hu'⟩
    step as ⟨n, hn⟩
    step as ⟨z1, hz1⟩
    step as ⟨k', hk'⟩
    step as ⟨v', hv'⟩
    step as ⟨n', hn'⟩
    step as ⟨z2, hz2⟩
    refine ⟨z2, rfl, by omega, fun r hr j hj => ?_⟩
    have len : z.val.length = 32 := by simp
    have eu : u = z.val[i.val]! := by rw [hu]; simp_lists
    have ev : v = z.val[i.val + step.val]! := by rw [hv, ← hk]; simp_lists
    have eu' : u' = u := by rw [hu, hu']
    have pos : 0 < step.val := by rcases hs with h | h | h | h | h <;> omega
    have ev' : v' = v := by
      rw [hv', ev, hz1]; simp only [hk', Array.set_val_eq]; simp_lists
    have key := word_bits (u := u) (v := v) (t := t) (a := c) hs hm hw (UScalar.eq_of_val_eq (by rw [ht, UScalar.eq_of_val_eq hp])) hc
    have en : n = u ^^^ c := UScalar.eq_of_val_eq (by rw [hn, eu'])
    have en' : n' = v ^^^ t := UScalar.eq_of_val_eq (by rw [hn', ev'])
    have bu : ∀ l < 64, u.val.testBit l = at' x (i.val, l) := fun l hl => by
      have := hz i.val (by omega) l hl
      rw [if_neg (by omega)] at this; rw [eu]; exact this
    have bv : ∀ l < 64, v.val.testBit l = at' x (i.val + step.val, l) := fun l hl => by
      have := hz (i.val + step.val) h32 l hl
      rw [if_neg (by omega)] at this; rw [ev]; exact this
    have m1 : i.val % (2 * step.val) < step.val ∧ ¬ (i.val + step.val) % (2 * step.val) < step.val ∧
        (j % (2 * step.val) < step.val → j + step.val < 64) := by
      rcases hs with h | h | h | h | h <;> rw [h] at ha hb ⊢ <;> omega
    by_cases r1 : r = i.val + step.val
    · have : z2.val[r]! = n' := by rw [hz2, r1]; simp only [hk', Array.set_val_eq]; simp_lists
      rw [if_pos (by omega), at', this, en', (key j hj).2, source, r1, if_neg m1.2.1]
      split
      · next c => rw [bu _ (m1.2.2 c)]; simp
      · exact bv j hj
    by_cases r2 : r = i.val
    · have : z2.val[r]! = n := by rw [hz2, hz1, r2]; simp only [hk', Array.set_val_eq]; simp_lists
      rw [if_pos (by omega), at', this, en, (key j hj).1, source, r2, if_pos m1.1]
      split
      · exact bu j hj
      · exact bv _ (by omega)
    have : z2.val[r]! = z.val[r]! := by rw [hz2, hz1]; simp only [hk', Array.set_val_eq]; simp_lists
    have old := hz r hr j hj
    rw [at', this]
    refine old.trans (if_congr (by omega) rfl rfl)
  · rintro it it' z e ⟨-, hz⟩
    simp only [deal.swap_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨z, rfl, fun i hi j hj => (hz i hi j hj).trans (if_congr (by omega) rfl rfl)⟩

theorem swap_spec (x : Square) (step : Usize) (m : U64) (hs : Steps step.val) (hm : Masks m step.val) :
    deal.swap x step m ⦃ r => ∀ i < 32, ∀ j < 64, at' r (i, j) = at' x (source step.val (i, j)) ⦄ := by
  unfold deal.swap deal.swap_loop0
  have pos : 0 < step.val ∧ step.val ≤ 16 := by rcases hs with h | h | h | h | h <;> omega
  step as ⟨n, hn⟩
  have whole : 2 * step.val * n.val = 32 := by rcases hs with h | h | h | h | h <;> simp [hn, h]
  refine index_loop _ (fun k z => Swapped x step.val (2 * step.val * k) (2 * step.val * k) z) _ 0#usize n x (by simp)
    (fun i hi j hj => by rw [if_neg (by simp)]) ?_ ?_
  · intro i it it' z h2 e hz
    simp only [deal.swap_loop0.body, e, bind_tc_ok]
    have hb : 2 * step.val * i.val + 2 * step.val ≤ 32 := by rw [← whole, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h2
    have big := usize_big
    step as ⟨a, ha⟩
    step with Usize.mul_spec (x := a) (y := i) (by rw [ha]; omega) as ⟨b, hb'⟩
    step as ⟨c, hc⟩
    step with Usize.mul_spec (x := c) (y := i) (by rw [hc]; omega) as ⟨d, hd⟩
    step with Usize.add_spec (x := d) (y := step) (by rw [hd, hc]; omega) as ⟨f, hf⟩
    have eb : b.val = 2 * step.val * i.val := by rw [hb', ha]
    step with inner_spec x z step b f m hs hm (by rw [eb]; simp) (by omega) (by rw [hf, hd, hc, eb]) (by rw [eb]; exact hz) as ⟨r, hr⟩
    exact ⟨r, rfl, by rw [Nat.mul_succ, ← eb]; exact hr⟩
  · intro it it' z e hz
    simp only [deal.swap_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨z, rfl, fun i hi j hj => (hz i hi j hj).trans (if_pos (by omega))⟩

theorem source_lt : ∀ s ∈ [1, 2, 4, 8, 16], ∀ i < 32, ∀ j < 64, (source s (i, j)).1 < 32 ∧ (source s (i, j)).2 < 64 := by decide +kernel
theorem sources : ∀ i < 32, ∀ j < 64, source 16 (source 8 (source 4 (source 2 (source 1 (i, j))))) = (j % 32, i + j / 32 * 32) := by
  decide +kernel

/-- Bit j of each half of word i comes from bit i of the same half of word j. -/
theorem transpose_spec (x : Square) : deal.turn x ⦃ r => ∀ i < 32, ∀ j < 64, at' r (i, j) = at' x (j % 32, i + j / 32 * 32) ⦄ := by
  unfold deal.turn
  step with swap_spec x 16#usize 281470681808895#u64 (by simp [Steps]) (by unfold Masks; decide +kernel) as ⟨a, ha⟩
  step with swap_spec a 8#usize 71777214294589695#u64 (by simp [Steps]) (by unfold Masks; decide +kernel) as ⟨b, hb⟩
  step with swap_spec b 4#usize 1085102592571150095#u64 (by simp [Steps]) (by unfold Masks; decide +kernel) as ⟨c, hc⟩
  step with swap_spec c 2#usize 3689348814741910323#u64 (by simp [Steps]) (by unfold Masks; decide +kernel) as ⟨d, hd⟩
  refine spec_mono (swap_spec d 1#usize 6148914691236517205#u64 (by simp [Steps]) (by unfold Masks; decide +kernel)) fun r hr i hi j hj => ?_
  have l1 := source_lt 1 (by simp) i hi j hj
  have l2 := source_lt 2 (by simp) _ l1.1 _ l1.2
  have l4 := source_lt 4 (by simp) _ l2.1 _ l2.2
  have l8 := source_lt 8 (by simp) _ l4.1 _ l4.2
  rw [hr i hi j hj, ← sources i hi j hj]
  exact (hd _ l1.1 _ l1.2).trans ((hc _ l2.1 _ l2.2).trans ((hb _ l4.1 _ l4.2).trans (ha _ l8.1 _ l8.2)))

end Refine.Yedoma.Deal
