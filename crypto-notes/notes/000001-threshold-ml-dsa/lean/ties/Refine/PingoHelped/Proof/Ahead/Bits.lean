import Refine.PingoHelped.Proof.Ahead.Pads
/-! # Helpers ahead: weights in halves, and the sums of series bits -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead ControlFlow
variable {Γ : Family}

open Sd Finset
namespace Vl

theorem lanes_spec (s : seeds.Seeds) (hs : Wf s) (a : Usize) (ha : a.val < s.sets.length) : binary.lanes s a ⦃ r => ∀ l < 4,
    (r.val[l]!).val < s.sets.length ∧ (a.val + l < s.sets.length → (r.val[l]!).val = a.val + l) ⦄ := by
  unfold binary.lanes binary.lanes_loop
  have := hs.count; have := @usize_big
  have e4 : stream.LANES.val = 4 := by simp [stream.LANES]
  refine index_loop _ (fun k (r : Std.Array Usize 4#usize) => ∀ l < 4, (r.val[l]!).val < s.sets.length ∧
    (l < k → a.val + l < s.sets.length → (r.val[l]!).val = a.val + l)) _ _ _ _ (by simp) (fun l hl => ⟨by rw [rep_four _ _ hl]; exact ha, by simp⟩) ?_ ?_
  · intro l it it' r hl e h
    rw [e4] at hl
    simp only [binary.lanes_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    split
    · rename_i c
      have c : i.val < s.sets.length := by simpa using c
      step as ⟨j, hj⟩
      step as ⟨r', hr⟩
      refine ⟨_, rfl, fun m hm => ?_⟩
      rw [hr, set_four _ _ _ hl]
      split_ifs with q
      · subst q; exact ⟨by omega, fun _ _ => hj⟩
      · exact ⟨(h m hm).1, fun _ => (h m hm).2 (by omega)⟩
    · rename_i c
      have c : ¬ i.val < s.sets.length := by simpa using c
      exact (spec_ok _).2 ⟨_, rfl, fun m hm => ⟨(h m hm).1, fun k k' => (h m hm).2 (by omega) k'⟩⟩
  · intro it it' r e h
    simp only [binary.lanes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun l hl => ⟨(h l hl).1, (h l hl).2 (by omega)⟩⟩
theorem turn_spec (s : seeds.Seeds) (hs : Wf s) (i : Std.Array Usize 4#usize) (hi : ∀ l < 4, (i.val[l]!).val < s.sets.length) {on l x} (h : Starts on l x) (four) :
    binary.turn s i on four ⦃ y => Ahead y (fun k => flowOf s l x (i.val[k]!).val) 0 ⦄ := by
  have vec {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.length) :
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok v.val[i.val]! := by
    have : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ x => x = v.val[i.val]! ⦄ := by
      step as ⟨x, hx⟩; rw [hx, getElem!_pos]
    obtain ⟨x, e, rfl⟩ := spec_imp_exists this
    exact e
  have arr (k : Usize) (hk : k.val < 4) : Array.index_usize i k = ok i.val[k.val]! := by
    have : Array.index_usize i k ⦃ x => x = i.val[k.val]! ⦄ := by step as ⟨x, hx⟩; rw [hx, getElem!_pos]
    obtain ⟨x, e, rfl⟩ := spec_imp_exists this
    exact e
  have a (k) (hk : k < 4) := vec s.seeds _ (hs.seeds ▸ hi k hk)
  have b (k) (hk : k < 4) := vec s.groups _ (hs.groups ▸ hi k hk)
  unfold binary.turn
  simp only [arr 0#usize (by simp), arr 1#usize (by simp), arr 2#usize (by simp), arr 3#usize (by simp), bind_tc_ok,
    a (0#usize).val (by simp), a (1#usize).val (by simp), a (2#usize).val (by simp), a (3#usize).val (by simp),
    b (0#usize).val (by simp), b (1#usize).val (by simp), b (2#usize).val (by simp), b (3#usize).val (by simp)]
  refine spec_mono (Bd.start_spec four on _ _) fun y hy => h.ahead (seed := fun k => bytes (s.seeds.val[(i.val[k]!).val]!).val)
    (group := fun k => (s.groups.val[(i.val[k]!).val]!).val) (fun _ _ => by simp) fun k hk => ?_
  rw [hy k hk]
  interval_cases k <;> rfl

theorem bit_val (x y : U64) (l : ℕ) (h : y.val = x.val >>> l) : (y &&& 1#u64).val = (x.val.testBit l).toNat := Eng.and_one_shift y _ rfl _ _ h
theorem count_bits_spec (x : U64) (a : Std.Array U16 13#usize) : values.count_bits x a ⦃ r => ∀ l < 13,
    (r.val[l]!).val = ((a.val[l]!).val + (x.val.testBit l).toNat) % 2 ^ 16 ⦄ := by
  unfold values.count_bits values.count_bits_loop
  have e13 : params.SCORE_BITS.val = 13 := by simp [params.SCORE_BITS]
  refine spec_mono (fill_loop _ (fun l v => v.val = ((a.val[l]!).val + (x.val.testBit l).toNat) % 2 ^ 16) _ _ a (by simp) (by simp [e13]) ?_ ?_)
    fun r h l hl => h.1 l (by simp) (by omega)
  · intro l it it' r _ hl e _ h
    rw [e13] at hl
    simp only [values.count_bits_loop.body, e, lift, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨y, hy⟩
    step as ⟨r', hr⟩
    refine ⟨_, ?_, by rw [hr]⟩
    have := bit_val x y l.val hy
    have k : (x.val.testBit l.val).toNat < 2 := by cases x.val.testBit l.val <;> simp
    rw [core.num.U16.wrapping_add_val_eq, UScalar.cast_val_eq, this, Nat.mod_eq_of_lt (show _ < 2 ^ UScalarTy.U16.numBits by simp; omega), hu,
      ← getElem!_pos r.val _ (by simpa using hl), h l.val (.inr le_rfl)]
    simp [U16.size, U16.numBits]
  · intro it it' r e
    simp [values.count_bits_loop.body, e]
abbrev Halves := Std.Array U64 8#usize
def at' (v : List Halves) (x h : ℕ) : ℕ := ((v[x]!).val[h]!).val
theorem add_bits_spec (x : U64) (phi : Halves) (s : Slice Halves) (hs : s.val.length = 13) : values.add_bits x phi s ⦃ r => r.val.length = 13 ∧
    ∀ l < 13, ∀ h < 8, at' r.val l h = (at' s.val l h + (x.val.testBit l).toNat * (phi.val[h]!).val) % 2 ^ 64 ⦄ := by
  unfold values.add_bits values.add_bits_loop0
  have e13 : params.SCORE_BITS.val = 13 := by simp [params.SCORE_BITS]
  let t (l h : ℕ) := (at' s.val l h + (x.val.testBit l).toNat * (phi.val[h]!).val) % 2 ^ 64
  refine index_loop _ (fun k (r : Slice Halves) => r.val.length = 13 ∧ ∀ l < 13, ∀ h < 8, at' r.val l h = if l < k then t l h else at' s.val l h)
    _ _ _ _ (by simp) ⟨hs, by simp⟩ ?_ ?_
  · intro l it it' r hl e ⟨h1, h2⟩
    rw [e13] at hl
    simp only [values.add_bits_loop0.body, e, lift, bind_tc_ok]
    step as ⟨y, hy⟩
    step as ⟨b, hb⟩
    step as ⟨m, hm⟩
    have mask (w : U64) : (m &&& w).val = (x.val.testBit l.val).toNat * w.val := by
      rw [UScalar.val_and, hm, hb, bit_val x y l.val hy]
      cases x.val.testBit l.val
      · simp
      · simp
    refine spec_bind (Pₘ := fun q : Slice Halves => q.val.length = 13 ∧ ∀ k < 13, ∀ h < 8, at' q.val k h = if k = l.val then t k h else at' r.val k h) ?_
      fun q hq => (spec_ok _).2 ⟨_, rfl, hq.1, fun k hk h hh => by rw [hq.2 k hk h hh, h2 k hk h hh]; split_ifs <;> first | rfl | omega⟩
    unfold values.add_bits_loop0_loop0
    refine index_loop _ (fun n (q : Slice Halves) => q.val.length = 13 ∧ ∀ k < 13, ∀ h < 8, at' q.val k h = if k = l.val ∧ h < n then t k h else at' r.val k h)
      _ _ _ _ (by simp) ⟨h1, by simp⟩ ?_ ?_
    · intro n it it' q hn e ⟨g1, g2⟩
      have hn : n.val < 8 := by simpa using hn
      simp only [values.add_bits_loop0_loop0.body, e, lift, bind_tc_ok]
      step as ⟨a, ha⟩
      step as ⟨u, hu⟩
      step as ⟨w, hw⟩
      step as ⟨a1, back, ha1, hb⟩
      step as ⟨a2, ha2⟩
      refine ⟨_, rfl, by simp [hb, g1], fun k hk h hh => ?_⟩
      have old : at' q.val l.val n.val = at' s.val l.val n.val := by rw [g2 _ hl _ hn, if_neg (by omega), h2 _ hl _ hn, if_neg (by omega)]
      have now : u.val = at' q.val l.val n.val := by rw [at', getElem!_pos q.val _ (by omega), ← ha, getElem!_pos a.val _ (by simpa using hn), hu]
      rw [hb, at', Slice.set_val_eq, Nm.bang_set _ _ _ _ (by omega)]
      by_cases c : k = l.val
      · subst c
        rw [if_pos rfl, ha2, Array.set_val_eq, Nm.bang_set _ _ _ _ (by simpa using hn)]
        by_cases d : h = n.val
        · subst d
          rw [if_pos rfl, if_pos ⟨rfl, by omega⟩, core.num.U64.wrapping_add_val_eq, mask, now, old, hw, ← getElem!_pos phi.val _ (by simpa using hn)]
          simp [t, U64.size, U64.numBits]
        · rw [if_neg (by omega), ha1, ← getElem!_pos q.val _ (by omega)]
          exact (g2 _ hk h hh).trans (if_congr (by omega) rfl rfl)
      · rw [if_neg (by omega)]
        exact (g2 k hk h hh).trans (if_congr (by omega) rfl rfl)
    · intro it it' q e ⟨g1, g2⟩
      simp only [values.add_bits_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, g1, fun k hk h hh => (g2 k hk h hh).trans (if_congr (by simp; omega) rfl rfl)⟩
  · intro it it' r e ⟨h1, h2⟩
    simp only [values.add_bits_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun l hl h hh => by rw [h2 l hl h hh, if_pos (by omega)]⟩

/-- The sums of halves and the own counts, modulo their words. -/
def Sums (y : zeroize.Zeroizing (alloc.vec.Vec Halves) × Std.Array U16 13#usize) (n : ℕ) (G : ℕ → ℕ → ℕ) (C : ℕ → ℕ) : Prop :=
  y.1.val.val.length = 13 * n ∧ (∀ x < 13 * n, ∀ h < 8, at' y.1.val.val x h = G x h % 2 ^ 64) ∧ ∀ l < 13, (y.2.val[l]!).val = C l % 2 ^ 16
theorem Sums.congr {y n G C G' C'} (h : Sums y n G C) (e : ∀ x < 13 * n, ∀ k, G x k = G' x k) (e' : ∀ l, C l = C' l) : Sums y n G' C' :=
  ⟨h.1, fun x hx k hk => e x hx k ▸ h.2.1 x hx k hk, fun l hl => e' l ▸ h.2.2 l hl⟩
variable (s : seeds.Seeds) (phi : alloc.vec.Vec Halves) (f : ℕ → Flow) (points : Bool) (j n : ℕ)
/-- What the set number i adds. -/
def term (i x h : ℕ) : ℕ := if points = true ∧ i < s.sets.length ∧ ¬ (setOf s i).testBit (x / 13) then
  (bitsOf (f i) (16 * (x / 13) + x % 13)).toNat * at' phi.val i h else 0
def one (i l : ℕ) : ℕ := if j < n ∧ i < s.sets.length ∧ ¬ (setOf s i).testBit j then (bitsOf (f i) (16 * j + l)).toNat else 0
theorem slot_loop (hp : phi.val.length = s.sets.length) (me cnt step l : Usize) (hn : cnt.val ≤ 17) (ht : step.val < 2 ^ 16) (hl : l.val < 4)
    (idx : Std.Array Usize 4#usize) (hi : 4 * step.val + l.val < s.sets.length → (idx.val[l.val]!).val = 4 * step.val + l.val)
    (block : Slice Lanes) (hb : Bits block.val (fun k => bitsOf (f (idx.val[k]!).val)) 17) (y a) {G C} (h : Sums (y, a) cnt.val G C) :
    values.Held.bits_loop0_loop0_loop0 ⟨0#usize, cnt⟩ phi me points s.sets y a step idx block l ⦃ r => Sums r cnt.val
      (fun x k => G x k + term s phi f points (4 * step.val + l.val) x k) fun b => C b + one s f me.val cnt.val (4 * step.val + l.val) b ⦄ := by
  unfold values.Held.bits_loop0_loop0_loop0
  have := @usize_big; have lb := hb.1
  generalize ei : 4 * step.val + l.val = i at hi
  refine index_loop _ (fun m r => Sums r cnt.val (fun x k => G x k + if x / 13 < m then term s phi f points i x k else 0)
    fun b => C b + if me.val < m then one s f me.val cnt.val i b else 0) _ _ _ _ (by simp) (h.congr (by simp) (by simp)) ?_ ?_
  · rintro q it it' ⟨y, a⟩ hq e g
    simp only [values.Held.bits_loop0_loop0_loop0.body, e, lift, bind_tc_ok]
    simp only [show stream.LANES = 4#usize by simp [stream.LANES], show params.SCORE_BITS = 13#usize by simp [params.SCORE_BITS]]
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    have v3 : i3.val = i := by omega
    have skip (no : ¬ (i < s.sets.length ∧ ¬ (setOf s i).testBit q.val)) : Sums (y, a) cnt.val
        (fun x k => G x k + if x / 13 < q.val + 1 then term s phi f points i x k else 0)
        fun b => C b + if me.val < q.val + 1 then one s f me.val cnt.val i b else 0 := by
      refine g.congr (fun x _ k => ?_) fun b => ?_
      · by_cases c : x / 13 = q.val
        · rw [if_neg (by omega), if_pos (by omega), term, if_neg fun k => no (c ▸ k.2)]
        · exact congrArg _ (if_congr (by omega) rfl rfl)
      · by_cases c : me.val = q.val
        · rw [if_neg (by omega), if_pos (by omega), one, if_neg fun k => no (c ▸ k.2)]
        · exact congrArg _ (if_congr (by omega) rfl rfl)
    split
    swap
    · rename_i c
      exact (spec_ok _).2 ⟨_, rfl, skip fun k => c (by simpa [v3] using k.1)⟩
    rename_i c
    have c : i < s.sets.length := by simpa [v3] using c
    have c' : i < s.sets.val.length := c
    have hi := hi c
    step as ⟨i5, h5⟩
    have v5 : i5.val = i := by rw [h5, ← hi, getElem!_pos]
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    have lacks : (i7 &&& 1#u32).val = ((setOf s i).testBit q.val).toNat :=
      Eng.and_one_shift i7 _ rfl _ _ (by rw [h7, h6, Sd.setOf, getElem!_pos s.sets.val i c']; simp only [v5])
    split
    swap
    · rename_i d
      refine (spec_ok _).2 ⟨_, rfl, skip fun k => d (UScalar.eq_of_val_eq ?_)⟩
      rw [lacks, Bool.eq_false_iff.2 k.2]; rfl
    rename_i d
    have d : ¬ (setOf s i).testBit q.val := fun k => by rw [d, k] at lacks; cases lacks
    step as ⟨i9, h9⟩
    step as ⟨a2, k2⟩
    step as ⟨i10, h10⟩
    step as ⟨i11, h11⟩
    step as ⟨i12, h12⟩
    step as ⟨x, hx⟩
    have bit (b : ℕ) (hb' : b < 13) : x.val.testBit b = bitsOf (f i) (16 * q.val + b) := by
      have := hb.2 l.val hl i9.val (by omega) (i12.val + b) (by omega)
      rw [hx, Nat.testBit_shiftRight, h10, ← getElem!_pos a2.val l.val (by simpa using hl), k2, ← getElem!_pos block.val i9.val (by omega), this]
      dsimp only
      rw [hi]
      congr 1; omega
    refine spec_bind (Pₘ := fun y' => Sums (y', a) cnt.val (fun x k => G x k + if x / 13 < q.val + 1 then term s phi f points i x k else 0)
      fun b => C b + if me.val < q.val then one s f me.val cnt.val i b else 0) ?_ fun y' g' => ?_
    · split
      · rename_i on
        have l1 : y.val.val.length = 13 * cnt.val := g.1
        step as ⟨i13, h13⟩
        have v13 : i13.val = i := by rw [h13, ← hi, getElem!_pos]
        step as ⟨a3, k3⟩
        simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, uncurry_apply_pair]
        step as ⟨i14, h14⟩
        step as ⟨i15, h15⟩
        step as ⟨i16, h16⟩
        step as ⟨w, back, e1, e2, e3⟩
        step with add_bits_spec x a3 w (by rw [show w.val.length = _ from e2]; omega) as ⟨w', w1, w2⟩
        refine ⟨by simp [e3, l1], fun u hu k hk => ?_, g.2.2⟩
        show at' (back w').val u k = _
        rw [e3, vec_slice_val, at']
        by_cases m : u / 13 = q.val
        · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩, ← at', w2 _ (by omega) k hk, bit _ (by omega)]
          beta_reduce
          rw [if_pos (by omega), term, if_pos ⟨on, c, m ▸ d⟩, m, show u - i14.val = u % 13 by omega]
          have : at' w.val (u % 13) k = G u k % 2 ^ 64 := by
            have := g.2.1 u hu k hk
            beta_reduce at this
            rw [if_neg (by omega), add_zero] at this
            rw [← this, at', at', e1, List.getElem!_slice _ _ _ _ (by omega), show i14.val + u % 13 = u by omega]
          rw [this, Nat.mod_add_mod, at', getElem!_pos phi.val i (by omega), k3]
          simp only [v13]
        · rw [List.getElem!_setSlice!_same _ _ _ _ (by omega), ← at', g.2.1 u hu k hk]
          exact congrArg (fun t => (G u k + t) % 2 ^ 64) (if_congr (by omega) rfl rfl)
      · rename_i off
        exact (spec_ok _).2 (g.congr (fun x _ k => by simp [term, off]) fun _ => rfl)
    · split
      · rename_i own
        step with count_bits_spec x a as ⟨a', ha⟩
        refine ⟨_, rfl, g'.1, g'.2.1, fun b hb' => ?_⟩
        have := g'.2.2 b hb'
        subst own
        dsimp only at this ⊢
        rw [if_neg (lt_irrefl _), add_zero] at this
        rw [ha b hb', this, Nat.mod_add_mod, if_pos (Nat.lt_succ_self _), one, if_pos ⟨hq, c, d⟩, bit b hb']
      · rename_i other
        have : q.val ≠ me.val := fun k => other (UScalar.eq_of_val_eq k)
        exact (spec_ok _).2 ⟨_, rfl, g'.congr (fun _ _ _ => rfl) fun b => congrArg _ (if_congr (by omega) rfl rfl)⟩
  · rintro it it' ⟨y, a⟩ e g
    simp only [values.Held.bits_loop0_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok (done (y, a))).2 ⟨_, rfl, g.congr (fun x hx k => by rw [if_pos (by omega)]) fun b => ?_⟩
    split_ifs with c
    · rfl
    · rw [one, if_neg fun k => c k.1]

end Vl

end Refine.PingoHelped.Ahead
