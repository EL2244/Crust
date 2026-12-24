import Refine.SeedEngine.Proof.Dot.PickTurn
/-! # One byte for each lane -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Dots
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof Finset
open seed_engine.program hiding Ring Unit
open Terms

theorem number_bit (l : List U8) (i : ℕ) : (number (bytes l)).testBit i = (l[i / 8]!).val.testBit (i % 8) := by
  induction l generalizing i with
  | nil => simp [number]
  | cons x l ih =>
    have hx : x.val < 2 ^ 8 := x.hBounds
    rw [bytes_cons, number_cons, byte_val, show x.val + 256 * number (bytes l) = 2 ^ 8 * number (bytes l) + x.val by omega,
      Nat.testBit_two_pow_mul_add _ hx]
    split
    · rw [Nat.div_eq_of_lt ‹_›, Nat.mod_eq_of_lt ‹_›]; simp
    · rw [ih, show i / 8 = (i - 8) / 8 + 1 by omega, show (i - 8) % 8 = i % 8 by omega]; simp
theorem le_bit (x : U64) {j c : ℕ} (hj : j < 8) (hc : c < 8) :
    ((core.num.U64.to_le_bytes x).val[j]!).val.testBit c = x.val.testBit (8 * j + c) := by
  have := number_bit (core.num.U64.to_le_bytes x).val (8 * j + c)
  rw [u64_to_le, testBit_le (by omega), show (8 * j + c) / 8 = j by omega, show (8 * j + c) % 8 = c by omega] at this
  exact this.symm
theorem word_bit (b : Slice U8) (k : Usize) (h : 8 * k.val + 8 ≤ b.val.length) :
    lanes.word b k ⦃ r => ∀ i < 64, r.val.testBit i = (b.val[8 * k.val + i / 8]!).val.testBit (i % 8) ⦄ := by
  refine spec_mono (word_bv b k h) fun r hr i hi => ?_
  have e := congrArg BitVec.toNat hr
  rw [BitVec.toNat_ofNat] at e
  rw [show r.val = r.bv.toNat from rfl, e, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, ← bytes_drop, ← bytes_take, number_bit]
  congr 2
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_take, show i / 8 < 8 by omega]

theorem gather_spec (planes : Slice U64) (m words w : Usize) (h8 : m.val ≤ 8) (hp : planes.val.length = m.val * words.val)
    (hw : w.val < words.val) : pick.spread_loop0_loop0 ⟨0#usize, m⟩ planes words (Array.repeat 8#usize 0#u64) w ⦃ r =>
      ∀ c < 8, ∀ i < 64, tb r c i = (c < m.val && bit planes.val (64 * (c * words.val) + (64 * w.val + i))) ⦄ := by
  unfold pick.spread_loop0_loop0
  have big : m.val * words.val ≤ Usize.max := hp ▸ planes.property
  refine spec_mono (fill_loop _ (fun c v => v = planes.val[c * words.val + w.val]!) _ _ _ (by simp) h8 ?_ ?_) ?_
  · rintro c it it' x - hc e - -
    have := plane_le (w := words.val) hc
    simp only [pick.spread_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    step as ⟨u, hu⟩
    step as ⟨a, ha⟩
    rw [ha, hu, getElem!_pos planes.val _ (by omega)]; simp [h1, hi]
  · rintro it it' x e
    simp [pick.spread_loop0_loop0.body, e]
  · rintro r ⟨p, q⟩ c hc i hi
    unfold tb
    by_cases a : c < m.val
    · rw [p c (by simp) a, bit_eq, show (64 * (c * words.val) + (64 * w.val + i)) / 64 = c * words.val + w.val by omega,
        show (64 * (c * words.val) + (64 * w.val + i)) % 64 = i by omega]; simp [a]
    · rw [q c (.inr (by omega)), Array.repeat_val, getElem!_pos _ _ (by simpa using hc), List.getElem_replicate]; simp [a]

theorem bytes_spec (v : Array U64 8#usize) (out : Slice U8) (h : out.val.length = 64) :
    pick.spread_loop0_loop1 ⟨0#usize, 8#usize⟩ v out ⦃ r => r.val.length = 64 ∧
      ∀ l < 64, ∀ c < 8, (r.val[l]!).val.testBit c = tb v (l / 8) (8 * c + l % 8) ⦄ := by
  unfold pick.spread_loop0_loop1
  refine index_loop _ (fun k (r : Slice U8) => r.val.length = 64 ∧
    ∀ l < 8 * k, ∀ c < 8, (r.val[l]!).val.testBit c = tb v (l / 8) (8 * c + l % 8)) _ _ _ out (by simp) ⟨h, by simp⟩ ?_ ?_
  · rintro k it it' s hk e ⟨l, p⟩
    have hk : k.val < 8 := hk
    have lv : v.val.length = 8 := by simp
    simp only [pick.spread_loop0_loop1.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨into, back, g3, g4, g5⟩
    step as ⟨u, hu⟩
    refine spec_bind (turn_spec u) fun t ht => ?_
    simp only [lift, bind_tc_ok]
    have li : into.val.length = 8 := by have : into.val.length = _ := g4; omega
    step as ⟨s2, hs2⟩
    have l2 : s2.val = (core.num.U64.to_le_bytes t).val := by rw [hs2]; simp
    have hs : (back s2).val = s.val.setSlice! i.val s2.val := by rw [g5]; simp
    have l8 : s2.val.length = 8 := by rw [l2]; simp
    refine ⟨_, rfl, by rw [hs, List.length_setSlice!, l], fun n hn c hc => ?_⟩
    rw [hs]
    by_cases a : n < i.val
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ a]; exact p n (by omega) c hc
    · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), l2, le_bit t (by omega) hc, ht _ (by omega), tb, hu,
        getElem!_pos v.val _ (by omega)]
      congr 1
      · congr 2; omega
      · omega
  · rintro it it' s e h
    simp only [pick.spread_loop0_loop1.body, e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, h⟩

theorem spread_spec (planes : Slice U64) (m : Usize) (out : Slice U8) (a : Usize) (w : ℕ) (h1 : 1 ≤ m.val) (h8 : m.val ≤ 8)
    (hp : planes.val.length = m.val * w) (room : a.val + 64 * w ≤ out.val.length) :
    pick.spread planes m out a ⦃ r => r.val.length = out.val.length ∧
      (∀ l < 64 * w, ∀ c < 8, (r.val[a.val + l]!).val.testBit c = (c < m.val && bit planes.val (64 * (c * w) + l))) ∧
      ∀ p, p < a.val ∨ a.val + 64 * w ≤ p → r.val[p]! = out.val[p]! ⦄ := by
  have big := out.property
  unfold pick.spread pick.spread_loop0
  step as ⟨words, hw⟩
  have hw : words.val = w := by rw [hw]; simp [hp, Nat.mul_div_cancel_left _ h1]
  subst hw
  refine spec_bind (index_loop _ (fun k (s : Slice U8 × Array U64 8#usize) => s.1.val.length = out.val.length ∧
      (∀ l < 64 * k, ∀ c < 8, (s.1.val[a.val + l]!).val.testBit c = (c < m.val && bit planes.val (64 * (c * words.val) + l))) ∧
      ∀ p, p < a.val ∨ a.val + 64 * words.val ≤ p → s.1.val[p]! = out.val[p]!) (fun s => s.1.val.length = out.val.length ∧
      (∀ l < 64 * words.val, ∀ c < 8, (s.1.val[a.val + l]!).val.testBit c = (c < m.val && bit planes.val (64 * (c * words.val) + l))) ∧
      ∀ p, p < a.val ∨ a.val + 64 * words.val ≤ p → s.1.val[p]! = out.val[p]!) _ _ _ (by simp) ⟨rfl, by simp, by simp⟩ ?_ ?_) ?_
  · rintro k it it' ⟨s, v⟩ hk e ⟨l, p, q⟩
    dsimp only at l p q
    simp only [pick.spread_loop0.body, e, bind_tc_ok]
    refine spec_bind (gather_spec planes m words k h8 hp hk) fun v2 h2 => ?_
    refine spec_bind (turn_bytes_spec v2) fun v3 h3 => ?_
    step as ⟨i, hi⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨into, back, g3, g4, g5⟩
    have li : into.val.length = 64 := by have : into.val.length = _ := g4; omega
    refine spec_bind (bytes_spec v3 into li) fun r ⟨l64, hr⟩ => ?_
    have hs : (back r).val = s.val.setSlice! i1.val r.val := by rw [g5]; simp
    refine spec_ok _ |>.2 ⟨_, rfl, by rw [hs, List.length_setSlice!, l], fun n hn c hc => ?_, fun n hn => ?_⟩
    · dsimp only
      rw [hs]
      by_cases b : a.val + n < i1.val
      · rw [List.getElem!_setSlice!_prefix _ _ _ _ b]; exact p n (by omega) c hc
      · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), hr _ (by omega) c hc, h3 _ (by omega) _ (by omega),
          show (8 * c + (a.val + n - i1.val) % 8) / 8 = c by omega, h2 c hc _ (by omega)]
        congr 3; omega
    · dsimp only
      rw [hs, ← q n hn]
      rcases hn with b | b
      · exact List.getElem!_setSlice!_prefix _ _ _ _ (by omega)
      · exact List.getElem!_setSlice!_suffix _ _ _ _ (by omega)
  · rintro it it' ⟨s, v⟩ e h
    simp only [pick.spread_loop0.body, e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, h⟩
  · rintro ⟨s, v⟩ h
    step
    exact h

end Refine.SeedEngine.Batch.Proof.Dots
