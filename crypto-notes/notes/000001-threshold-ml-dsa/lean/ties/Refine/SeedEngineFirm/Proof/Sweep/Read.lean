import Refine.SeedEngineFirm.Proof.Sweep.Marks
import Refine.SeedEngineFirm.Proof.Sweep.Keys
import Refine.SeedEngineFirm.Proof.Sweep.Rows
/-! # Reading residues, with spares in the places of refused strings -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical Finset
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.sweep (Logs Table Job Drawn Units)
open Common (Bytes)
open Refine.Mldsa (read)
open seed_engine.firm.sweep (Source Read Waiting)

theorem spare_lt (aes form κ short s) : spare aes form κ short s < bound short := by
  unfold spare
  cases h : firstGood short (spares aes form κ short s) with
  | none => cases short <;> simp [bound]
  | some x => simpa [bound] using List.find?_some h
theorem bound_le (short : Bool) : bound short ≤ if short then 2 ^ 10 else 2 ^ 23 := by cases short <;> simp [bound, q]
theorem load_spec (x : Slice U32) (w : Slice (Array U8 4#usize)) (h : x.val.length ≤ w.val.length) : firm.sweep.load x w
    ⦃ r => r.val.length = x.val.length ∧ ∀ j < x.val.length, (r.val[j]!).val = number (bytes (w.val[j]!).val) ⦄ := by
  unfold firm.sweep.load firm.sweep.load_loop
  refine spec_mono (each_loop _ (fun j (v : U32) => v.val = number (bytes (w.val[j]!).val)) _ x le_rfl ?_ ?_) fun r h => ⟨h.1, h.2.1⟩
  · intro i it it' y hi nx l _
    have hi : i.val < x.val.length := hi
    simp only [firm.sweep.load_loop.body, nx, bind_tc_ok, lift]
    refine spec_bind (at_slice w i (by omega)) fun a ha => ?_
    step as ⟨s, hs⟩
    exact ⟨_, by rw [hs], by rw [u32_from_le, ha]⟩
  · intro it it' y nx
    simp only [firm.sweep.load_loop.body, nx, bind_tc_ok]; rfl
theorem piece_read {b : List U8} {t : Tape} {p n : ℕ} (h : bytes b = read t p n) {a k : ℕ} (hk : a + k ≤ n) :
    bytes ((b.drop a).take k) = read t (p + a) k := by
  rw [bytes_take, bytes_drop, h]
  exact Reader.part_eq_read _ _ _ _ _ (by rw [read_length]; omega) fun j hj => by rw [Reader.getD_read _ _ _ _ (by omega), add_assoc]

/-- The number of string k of word j. -/
def placeOf (s : Source) (j k : ℕ) : ℕ := s.first.val + (each s.short * j + k)
theorem numbered_spec (W : Words64) (l : Slice (Usize × Usize)) (s : Source) (h : l.val.length ≤ 16) (hs : s.first.val < 2 ^ 60)
    (hl : ∀ p ∈ l.val, p.1.val < 2 ^ 58 ∧ p.2.val < each s.short) (a n) : firm.sweep.numbered l s a n ⦃ a n => ∀ i < l.val.length,
      (a.val[i]!).val = placeOf s (l.val[i]!).1.val (l.val[i]!).2.val ∧
        bytes (n.val[i]!).val = le 16 (2 ^ 64 * (1 + 8 * s.short.toNat) + (a.val[i]!).val) ⦄ := by
  have := umax W
  unfold firm.sweep.numbered firm.sweep.numbered_loop
  refine index_loop _ (fun k (z : Source × Array Usize 16#usize × Array (Array U8 16#usize) 16#usize) => z.1 = s ∧ ∀ i < k,
    (z.2.1.val[i]!).val = placeOf s (l.val[i]!).1.val (l.val[i]!).2.val ∧
      bytes (z.2.2.val[i]!).val = le 16 (2 ^ 64 * (1 + 8 * s.short.toNat) + (z.2.1.val[i]!).val)) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨s, a, n⟩ hi nx ⟨rfl, g⟩
    have hi : i.val < l.val.length := hi
    dsimp only at *
    simp only [firm.sweep.numbered_loop.body, nx, bind_tc_ok]
    refine spec_bind (at_slice l i hi) fun ⟨w, p⟩ e => ?_
    have hp := get_of_all hl hi
    rw [← e] at hp
    dsimp only at hp
    refine spec_bind (Pₘ := fun z : Bool × Usize => z.1 = s.short ∧ z.2.val = each s.short * w.val + p.val) ?_ ?_
    · cases c : s.short <;> simp only [c, each, Bool.false_eq_true, if_false, if_true] at hp ⊢
      · exact (spec_ok _).2 ⟨rfl, by dsimp only; omega⟩
      · step*
    rintro ⟨b, w1⟩ ⟨rfl, e1⟩
    dsimp only at e1
    have := Bool.toNat_le s.short
    have : each s.short * w.val ≤ 3 * w.val := Nat.mul_le_mul_right _ (by unfold each; split <;> omega)
    have : each s.short ≤ 3 := by unfold each; split <;> omega
    step*
    refine ⟨_, rfl, rfl, fun k hk => ?_⟩
    dsimp only
    rw [a_post, a2_post, set_get _ _ _ _ (by simp; omega), set_get _ _ _ _ (by simp; omega)]
    split
    · subst k
      rw [← e, counter_bytes a1_post i6_post i4_post i5_post (by omega), i3_post, i2_post, i1_post]
      exact ⟨by rw [here_post, e1]; rfl, rfl⟩
    · exact g k (by omega)
  · rintro it it' ⟨s, a, n⟩ nx h
    simp only [firm.sweep.numbered_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.2⟩
theorem good_spec [X : Ext] {aes} (A : Aes X aes) (b : Array U8 16#usize) (a : Usize) (s : Source) (c : Option ext.Cipher) (key : Array U8 64#usize)
    (hc : Ciphers s.long (bytes key.val) c) (hb : c.isSome → bytes b.val =
      read (longTape aes .Aes (bytes key.val)) (16 * (2 ^ 64 * (1 + 8 * s.short.toNat) + a.val)) 16) :
    firm.sweep.good b a s c key ⦃ x => x.val = spare aes s.long (bytes key.val) s.short a.val ⦄ := by
  unfold firm.sweep.good
  step as ⟨t, et⟩
  step with first_good_spec t s.short (by simp [et]) as ⟨o, eo⟩
  rcases c with _ | c
  · exact spare_spec A ..
  rcases o with _ | z
  · exact spare_spec A ..
  refine (spec_ok _).2 ?_
  rw [hc.1, spare, spares, List.range_succ_eq_map, List.flatMap_cons, Nat.zero_add, ← hb rfl,
    firstGood_append (x := z.val) _ (by simp) (by rw [← Array.val_to_slice b, ← et, ← eo]; rfl)]
  rfl
theorem put_field {x a b c d g y : U32} {p : ℕ} (hp : p < 3) (hg : g.val < 2 ^ 10) (ha : a.val = 1023 <<< (10 * p) % U32.size) (hb : b = ~~~ a)
    (hc : c.val = (x &&& b).val) (hd : d.val = g.val <<< (10 * p) % U32.size) (hy : y.val = (c ||| d).val) {k : ℕ} (hk : k < 3) :
    field true y.val k = if k = p then g.val else field true x.val k := by
  have eb : b.val = 2 ^ 32 - (a.val + 1) := by rw [hb]; exact BitVec.toNat_not.trans (by show 2 ^ 32 - 1 - a.val = _; omega)
  refine Nat.eq_of_testBit_eq fun i => ?_
  have up : 10 ≤ i → g.val.testBit i = false := fun h => Nat.testBit_lt_two_pow (hg.trans_le (Nat.pow_le_pow_right (by omega) h))
  have up' : ∀ j, 10 ≤ j → g.val.testBit j = false := fun j h => Nat.testBit_lt_two_pow (hg.trans_le (Nat.pow_le_pow_right (by omega) h))
  have nb (j : ℕ) : b.val.testBit j = (decide (j < 32) && !a.val.testBit j) := eb ▸ Nat.testBit_two_pow_sub_succ a.hBounds j
  simp only [field, if_true, apply_ite (Nat.testBit · i), Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, hy, UScalar.val_or, Nat.testBit_or, hc,
    UScalar.val_and, Nat.testBit_and, nb, hd, ha, U32.size, U32.numBits, UScalarTy.numBits,
    Nat.testBit_shiftLeft, show 1023 = 2 ^ 10 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  by_cases h : i < 10
  · by_cases e : k = p
    · subst e; simp [h, show i + 10 * k < 32 by omega]
    · by_cases u : k < p
      · simp [h, e, show i + 10 * k < 32 by omega, show ¬ 10 * p ≤ i + 10 * k by omega]
      · simp [h, e, show i + 10 * k < 32 by omega, show ¬ i + 10 * k - 10 * p < 10 by omega, up' (i + 10 * k - 10 * p) (by omega)]
  · simp [h, up (by omega)]

/-- The value that string k of word j takes, if it read raw j k. -/
def wanted (aes : Cipher) (κ : Bytes) (s : Source) (raw : ℕ → ℕ → ℕ) (j k : ℕ) : ℕ :=
  if raw j k < bound s.short then raw j k else spare aes s.long κ s.short (placeOf s j k)
/-- Each string of the first n words has its value, waits in the list w, or is still to do and unchanged. -/
structure Mending (aes : Cipher) (κ : Bytes) (s : Source) (raw : ℕ → ℕ → ℕ) (n len : ℕ) (x : List U32) (w : List (Usize × Usize))
    (Todo : ℕ → ℕ → Prop) : Prop where
  length : x.length = len ∧ n ≤ len ∧ n < 2 ^ 58 ∧ s.first.val < 2 ^ 60
  waits : ∀ p ∈ w, p.1.val < n ∧ p.2.val < each s.short ∧ bound s.short ≤ raw p.1.val p.2.val
  cells : ∀ j < n, ∀ k < each s.short, field s.short (x[j]!).val k = wanted aes κ s raw j k ∨ (∃ p ∈ w, p.1.val = j ∧ p.2.val = k) ∨
    Todo j k ∧ field s.short (x[j]!).val k = raw j k
variable [X : Ext] {aes : Cipher} {s : Source} {raw : ℕ → ℕ → ℕ} {n len : ℕ} {Todo : ℕ → ℕ → Prop}
theorem spares_spec (W : Words64) (A : Aes X aes) (r : Read) (l : Slice (Usize × Usize)) (hl : l.val.length ≤ 16) (c : Option ext.Cipher)
    (key : Array U8 64#usize) (hc : Ciphers s.long (bytes key.val) c) (h : Mending aes (bytes key.val) s raw n len r.x.val.val l.val Todo) :
    Read.spares r l s c key ⦃ r' => r'.count = r.count ∧ Mending aes (bytes key.val) s raw n len r'.x.val.val [] Todo ⦄ := by
  have := umax W
  obtain ⟨h1, h2, h3, h4⟩ := h.length
  unfold Read.spares
  refine spec_bind (numbered_spec W l s hl h4 (fun p hp => ⟨(h.waits p hp).1.trans h3, (h.waits p hp).2.1⟩) _ _) fun ⟨a, nb⟩ ha => ?_
  refine spec_bind (Pₘ := fun b : Array (Array U8 16#usize) 16#usize => c.isSome → ∀ i < l.val.length, bytes (b.val[i]!).val =
    read (longTape aes .Aes (bytes key.val)) (16 * (2 ^ 64 * (1 + 8 * s.short.toNat) + (a.val[i]!).val)) 16) ?_ fun b hb => ?_
  · rcases c with _ | c
    · simp
    dsimp only
    step as ⟨u, eu, lu⟩
    step as ⟨v, back, ev, lv, hb⟩
    have lu : u.val.length = l.val.length := lu
    have lv : v.val.length = l.val.length := lv
    refine spec_bind (A.encrypt c u v (by omega)) fun z hz => (spec_ok _).2 fun _ i hi => ?_
    have lz : z.val.length = l.val.length := by simpa [lu] using congrArg List.length hz
    have := congrArg (·[i]?) hz
    simp only [List.getElem?_map, List.getElem?_eq_getElem (lz ▸ hi), List.getElem?_eq_getElem (lu ▸ hi), Option.map_some, Option.some.injEq] at this
    rw [hb, get_put _ _ (by simp; omega), if_pos (by omega), Nat.sub_zero, getElem!_pos z.val i (by omega), this, longTape, counter_block, hc.2,
      ← (ha i hi).2, ← getElem!_pos u.val i (by omega), eu]
    simp [List.slice, hi]
  refine spec_bind (Pₘ := fun r' : Read => r'.count = r.count ∧ Mending aes (bytes key.val) s raw n len r'.x.val.val [] Todo) ?_ fun r' hr => ?_
  · unfold Read.spares_loop
    refine index_loop _ (fun i (z : Read × Source) => z.2 = s ∧ z.1.count = r.count ∧
      Mending aes (bytes key.val) s raw n len z.1.x.val.val (l.val.drop i) Todo) _ _ _ _ (by simp) ⟨rfl, rfl, h⟩ ?_ ?_
    · rintro i it it' ⟨y, s⟩ hi nx ⟨rfl, ec, g⟩
      have hi : i.val < l.val.length := hi
      dsimp only at *
      have ly := g.length.1
      simp only [Read.spares_loop.body, nx, bind_tc_ok, z_read, z_lend]
      refine spec_bind (Residue.at_spec b i (by simp; omega)) fun blk e1 => spec_bind (Residue.at_spec a i (by simp; omega)) fun p e2 =>
        spec_bind (good_spec A blk p s c key hc fun o => by rw [e1, e2]; exact hb o _ hi) fun gd eg => spec_bind (at_slice l i hi) fun ⟨w, k⟩ e3 => ?_
      have hw := h.waits _ (getElem!_pos l.val i.val hi ▸ List.getElem_mem hi : l.val[i.val]! ∈ l.val)
      rw [e2, (ha _ hi).1] at eg
      rw [← e3] at hw eg
      dsimp only at hw eg
      have k3 : each s.short ≤ 3 := by unfold each; split <;> omega
      refine spec_bind (cell_spec y.x.val w (by omega)) fun v ev => ?_
      step as ⟨sh, esh⟩
      have lt := (eg ▸ spare_lt ..).trans_le (bound_le s.short)
      refine spec_bind (Pₘ := fun z : Bool × U32 => z.1 = s.short ∧ ∀ k' < each s.short, field s.short z.2.val k' =
        if k' = k.val then gd.val else field s.short v.val k') ?_ ?_
      · cases c : s.short <;> simp only [c, each, Bool.false_eq_true, if_false, if_true] at hw lt ⊢
        · exact (spec_ok _).2 ⟨rfl, fun k' hk => by rw [if_pos (by omega)]; exact Nat.mod_eq_of_lt lt⟩
        · step*
          exact fun k' hk => put_field hw.2.1 lt (esh ▸ i2_post) i3_post i4_post (esh ▸ i5_post) good2_post hk
      rintro ⟨_, z⟩ ⟨rfl, hz⟩
      step as ⟨_, back, _, hback⟩
      refine ⟨_, rfl, rfl, ec, ⟨by simp [hback, ly], g.length.2⟩, fun p hp => h.waits p (List.mem_of_mem_drop hp), fun j hj k' hk => ?_⟩
      dsimp only at hz ⊢
      rw [hback, alloc.vec.Vec.set_val_eq, get_set _ (by omega)]
      by_cases c1 : j = w.val ∧ k' = k.val
      · rw [if_pos c1.1, hz k' hk, if_pos c1.2, c1.1, c1.2, eg, wanted, if_neg (by omega)]; exact .inl rfl
      have : field s.short (if j = w.val then z else y.x.val.val[j]!).val k' = field s.short (y.x.val.val[j]!).val k' := by
        split
        · rw [hz k' hk, if_neg (by tauto), ev]; subst j; rfl
        · rfl
      rw [this]
      refine (g.cells j hj k' hk).imp_right (Or.imp_left fun ⟨p, hp, e⟩ => ⟨p, ?_, e⟩)
      rw [List.drop_eq_getElem_cons hi, ← getElem!_pos l.val i.val hi, ← e3] at hp
      exact (List.mem_cons.1 hp).resolve_left fun d => c1 (by rw [← e.1, ← e.2, d]; exact ⟨rfl, rfl⟩)
    · rintro it it' ⟨y, s⟩ nx ⟨_, ec, g⟩
      simp only [Read.spares_loop.body, nx, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, ec, by simpa using g⟩
  step as ⟨u, _, _, lu⟩
  have lu : u.val.length = l.val.length := lu
  refine spec_bind (Pieces.flat16_mut u (by omega)) fun ⟨f, _⟩ _ => spec_bind (Pₘ := fun _ => True) ?_ fun _ _ => (spec_ok _).2 hr
  exact spec_mono (clear_slice _ (fun _ => by simp [zeroize.Zeroize.Blanket.zeroize]) f) fun _ _ => trivial

/-- The strings that wait. -/
def waits (w : Waiting) : List (Usize × Usize) := w.refused.val.take w.count.val
theorem low128 (x : U128) (h : x.val ≠ 0) : core.num.U128.trailing_zeros x ⦃ u => u.val < 128 ∧ x.val.testBit u.val = true ∧
    ∀ v, (x.val &&& (x.val - 1)).testBit v = (x.val.testBit v && decide (v ≠ u.val)) ⦄ := by
  step as ⟨u, hu⟩
  rw [hu]; exact Draw.Tens.low_bit h x.hBounds
theorem note_spec (W : Words64) (A : Aes X aes) (r : Read) (run : Usize) (left : U128) (w : Waiting) (c : Option ext.Cipher) (key : Array U8 64#usize)
    (hc : Ciphers s.long (bytes key.val) c) (hr : 32 * run.val + 32 ≤ n) (hw : w.count.val < 16)
    (hl : ∀ v, left.val.testBit v → v / 32 < each s.short ∧ bound s.short ≤ raw (32 * run.val + v % 32) (v / 32))
    (h : Mending aes (bytes key.val) s raw n len r.x.val.val (waits w) fun j k => Todo j k ∨ j / 32 = run.val ∧ left.val.testBit (32 * k + j % 32)) :
    Read.note r (run, left) w s c key ⦃ r' w' => r'.count = r.count ∧ w'.count.val < 16 ∧ Mending aes (bytes key.val) s raw n len r'.x.val.val (waits w') Todo ⦄ := by
  have := umax W
  have rv := run_val
  have sv := side_val
  have := h.length
  unfold Read.note Read.note_loop
  refine loop.spec_decr_nat (fun z => z.2.2.val) (fun z => z.1.count = r.count ∧ z.2.1.count.val < 16 ∧
    (∀ v, z.2.2.val.testBit v → v / 32 < each s.short ∧ bound s.short ≤ raw (32 * run.val + v % 32) (v / 32)) ∧
    Mending aes (bytes key.val) s raw n len z.1.x.val.val (waits z.2.1) fun j k => Todo j k ∨ j / 32 = run.val ∧ z.2.2.val.testBit (32 * k + j % 32))
    _ _ _ ?_ ⟨rfl, hw, hl, h⟩
  rintro ⟨y, w, left⟩ ⟨ec, hw, hl, g⟩
  dsimp only at *
  unfold Read.note_loop.body
  split <;> rename_i z
  · have z : left.val ≠ 0 := fun e => by simp [show left = 0#u128 from UScalar.eq_of_val_eq e] at z
    refine spec_bind (low128 left z) fun u ⟨u1, u2, u3⟩ => ?_
    step as ⟨a, ea⟩
    have ea : a.val = u.val := by rw [ea]; scalar_tac
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    rw [rv, ea] at *
    step as ⟨_, back, _, hb⟩
    step as ⟨i5, e5⟩
    have g' : Mending aes (bytes key.val) s raw n len y.x.val.val ((back (i3, i4)).val.take i5.val)
        fun j k => Todo j k ∨ j / 32 = run.val ∧ (left.val &&& (left.val - 1)).testBit (32 * k + j % 32) := by
      have e : (back (i3, i4)).val.take i5.val = waits w ++ [(i3, i4)] := by
        rw [hb, e5, Array.set_val_eq, List.take_succ_eq_append_getElem (by simp; omega), List.getElem_set_self, List.take_set_of_le le_rfl, waits]
      rw [e]
      refine ⟨g.length, fun p hp => (List.mem_append.1 hp).elim (g.waits p) fun hp => ?_, fun j hj k hk => ?_⟩
      · obtain rfl := List.mem_singleton.1 hp
        have := hl _ u2
        exact ⟨by dsimp only; omega, e4 ▸ this.1, by dsimp only; rw [e3, e1, e2, e4]; exact this.2⟩
      · rcases g.cells j hj k hk with c | ⟨p, hp, c⟩ | ⟨c | c, d⟩
        · exact .inl c
        · exact .inr (.inl ⟨p, List.mem_append_left _ hp, c⟩)
        · exact .inr (.inr ⟨.inl c, d⟩)
        · by_cases f : 32 * k + j % 32 = u.val
          · exact .inr (.inl ⟨(i3, i4), by simp, by dsimp only; omega, by dsimp only; omega⟩)
          · exact .inr (.inr ⟨.inr ⟨c.1, by simp [u3, c.2, f]⟩, d⟩)
    refine spec_bind (Pₘ := fun z : Read × Array (Usize × Usize) 16#usize × Usize => z.1.count = r.count ∧ z.2.2.val < 16 ∧
      Mending aes (bytes key.val) s raw n len z.1.x.val.val (z.2.1.val.take z.2.2.val)
        fun j k => Todo j k ∨ j / 32 = run.val ∧ (left.val &&& (left.val - 1)).testBit (32 * k + j % 32)) ?_ ?_
    · split <;> rename_i d
      · simp only [lift, bind_tc_ok]
        refine spec_bind (spares_spec W A y _ (by simp) c key hc (by rwa [List.take_of_length_le (by simp [d, sv]), ← to_slice_val (back _)] at g')) fun y' hy =>
          (spec_ok _).2 ⟨hy.1.trans ec, by simp, hy.2⟩
      · exact (spec_ok _).2 ⟨ec, by have : i5.val ≠ 16 := fun e => d (UScalar.eq_of_val_eq (e.trans sv.symm)); dsimp only; omega, g'⟩
    rintro ⟨y', a', i6⟩ ⟨h1, h2, h3⟩
    step as ⟨i7, e7⟩
    step as ⟨l1, el⟩
    rw [UScalar.val_and, e7] at el
    rw [← el] at h3 u3
    exact ⟨h1, h2, fun v hv => hl v (by rw [u3] at hv; simp_all), h3, el ▸ Nat.and_le_right.trans_lt (by omega)⟩
  · have z : left.val = 0 := by simpa using z
    exact (spec_ok _).2 ⟨ec, hw, by simpa [z] using g⟩
theorem mend_spec (W : Words64) (A : Aes X aes) (r : Read) (runs : Usize) (w : Waiting) (c : Option ext.Cipher) (key : Array U8 64#usize)
    (hc : Ciphers s.long (bytes key.val) c) (hr : 32 * runs.val = n) (hw : w.count.val < 16)
    (h : Mending aes (bytes key.val) s raw n len r.x.val.val (waits w) fun _ _ => True) : Read.mend r runs w s c key
      ⦃ r' w' => r'.count = r.count ∧ w'.count.val < 16 ∧ Mending aes (bytes key.val) s raw n len r'.x.val.val (waits w') fun _ _ => False ⦄ := by
  unfold Read.mend Read.mend_loop
  refine index_loop _ (fun i (z : Read × Waiting) => z.1.count = r.count ∧ z.2.count.val < 16 ∧
    Mending aes (bytes key.val) s raw n len z.1.x.val.val (waits z.2) fun j _ => 32 * i ≤ j) _ _ _ _ (by simp) ⟨rfl, hw, by simpa using h⟩ ?_ ?_
  · rintro i it it' ⟨y, w⟩ hi nx ⟨ec, hw, g⟩
    dsimp only at *
    have := g.length
    simp only [Read.mend_loop.body, nx, bind_tc_ok, Read.refusals, z_read, bind_assoc]
    obtain ⟨ch, _, e, l1, g1⟩ := Kernels.chunks_spec 32#usize (by simp) y.x.val.deref
    have li : i.val < ch.val.length := by rw [l1]; simp; omega
    simp only [e, bind_tc_ok, uncurry_apply_pair, bind_assoc]
    refine spec_bind (at_slice ch i li) fun a ha => spec_bind (refusals_spec a s.short) fun m hm => ?_
    have ea : ∀ j < 32, a.val[j]! = y.x.val.val[32 * i.val + j]! := fun j hj => by rw [ha, g1 _ li, get_part _ _ (by simpa using hj), deref_val]; rfl
    refine spec_bind (note_spec (Todo := fun j _ => 32 * (i.val + 1) ≤ j) W A y i m w c key hc (by omega) hw (fun v hv => ?_)
      ⟨g.length, g.waits, fun j hj k hk => ?_⟩) fun ⟨y', w'⟩ ⟨h1, h2⟩ => (spec_ok _).2 ⟨_, rfl, h1.trans ec, h2⟩
    · rw [hm, decide_eq_true_eq, ea _ (Nat.mod_lt _ (by omega))] at hv
      refine ⟨hv.1, ?_⟩
      rcases g.cells (32 * i.val + v % 32) (by omega) _ hv.1 with d | ⟨p, hp, d⟩ | d
      · have := spare_lt aes s.long (bytes key.val) s.short (placeOf s (32 * i.val + v % 32) (v / 32))
        rw [d, wanted] at hv; split at hv <;> omega
      · rw [← d.1, ← d.2]; exact (g.waits p hp).2.2
      · exact d.2 ▸ hv.2
    · rcases g.cells j hj k hk with d | d | d
      · exact .inl d
      · exact .inr (.inl d)
      by_cases f : 32 * (i.val + 1) ≤ j
      · exact .inr (.inr ⟨.inl f, d.2⟩)
      by_cases b : bound s.short ≤ raw j k
      · refine .inr (.inr ⟨.inr ⟨by omega, ?_⟩, d.2⟩)
        rw [hm, show (32 * k + j % 32) / 32 = k by omega, show (32 * k + j % 32) % 32 = j % 32 by omega, ea _ (Nat.mod_lt _ (by omega)),
          show 32 * i.val + j % 32 = j by omega, d.2]
        exact decide_eq_true ⟨hk, b⟩
      · exact .inl (by rw [d.2, wanted, if_pos (by omega)])
  · rintro it it' ⟨y, w⟩ nx ⟨ec, hw, g⟩
    simp only [Read.mend_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ec, hw, g.length, g.waits, fun j hj k hk => (g.cells j hj k hk).imp_right (Or.imp_right fun d => by omega)⟩

/-- The residue of string number i. -/
def residueOf (aes : Cipher) (form : keys.Long) (κ : Bytes) (short : Bool) (i : ℕ) : ℕ := if short then shortAt aes form κ i else residueAt aes form κ i
theorem all_spec (W : Words64) (A : Aes X aes) (r : Read) (b : Slice U8) (c : Option ext.Cipher) (key : Array U8 64#usize)
    (hc : Ciphers s.long (bytes key.val) c) {p : ℕ} (hb : bytes b.val = read (longTape aes s.long (bytes key.val)) (4 * p) (4 * n))
    (hs : s.first.val = each s.short * p) (hp : p < 2 ^ 58) (hn : n < 2 ^ 57) (hl : n + 32 ≤ r.x.val.val.length) :
    Read.all r b s c key ⦃ r' => r'.count.val = n ∧ r'.x.val.val.length = r.x.val.val.length ∧ ∀ j < n, ∀ k < each s.short,
      field s.short (r'.x.val.val[j]!).val k = residueOf aes s.long (bytes key.val) s.short (each s.short * (p + j) + k) ⦄ := by
  have := r.x.val.property
  have rv := run_val
  have lb : b.val.length = 4 * n := by simpa [read_length] using congrArg List.length hb
  have : each s.short * p ≤ 3 * p := Nat.mul_le_mul_right _ (by unfold each; split <;> omega)
  unfold Read.all
  refine spec_bind (chunks 4#usize (by simp) b) fun ⟨w, _⟩ ⟨lw, gw⟩ => ?_
  replace lw : w.len.val = n := by simp [lw, lb]
  simp only [uncurry_apply_pair, z_lend, bind_tc_ok]
  step as ⟨u, back, _, lu, hu⟩
  have lu : u.val.length = n := lu.trans lw
  refine spec_bind (load_spec u w (lu.trans lw.symm).le) fun u1 ⟨l1, g1⟩ => ?_
  step as ⟨i, ei⟩
  have lx : (back u1).val.length = r.x.val.val.length := by simp [hu]
  refine spec_bind (range_vec_mut _ w.len i (by omega) (by omega)) fun ⟨u2, back2⟩ ⟨l2, h2⟩ => spec_bind (Polys.fill_spec u2 _ rfl) fun u3 h3 => ?_
  step as ⟨runs, er⟩
  rw [rv, lw] at er
  have lw' : w.val.length = n := lw
  have l3 : u3.val.length = i.val - w.len.val := by simp [h3, l2]
  let raw (j k : ℕ) := field s.short ((back2 u3).val[j]!).val k
  have lo : ∀ j < n, ((back2 u3).val[j]!).val = number (read (longTape aes s.long (bytes key.val)) (4 * (p + j)) 4) := fun j hj => by
    rw [h2, get_put _ _ (by omega), if_neg (by omega), hu, get_put _ _ (by omega), if_pos (by omega), Nat.sub_zero, g1 j (by omega),
      gw j (by omega), piece_read hb (by simp; omega), Nat.mul_add]
    rfl
  have fin : ∀ x, Mending aes (bytes key.val) s raw (32 * runs.val) r.x.val.val.length x [] (fun _ _ => False) → x.length = r.x.val.val.length ∧
      ∀ j < n, ∀ k < each s.short, field s.short (x[j]!).val k = residueOf aes s.long (bytes key.val) s.short (each s.short * (p + j) + k) := fun x g => by
    refine ⟨g.length.1, fun j hj k hk => ((g.cells j (by omega) k hk).resolve_right (by simp)).trans ?_⟩
    rw [wanted, placeOf, hs, ← add_assoc, ← Nat.mul_add]
    simp only [raw, lo j hj]
    cases e : s.short <;> simp only [e, each, Bool.false_eq_true, if_false, if_true, field, bound, residueOf] at hk ⊢
    · rw [show k = 0 by omega, one_mul]; rfl
    · rw [shortAt, ten, show (3 * (p + j) + k) / 3 = p + j by omega, show (3 * (p + j) + k) % 3 = k by omega]
  refine spec_bind (mend_spec (raw := raw) (len := r.x.val.val.length) W A _ runs _ c key hc rfl (by simp) ⟨⟨by simp [h2, lx], by omega, by omega, by omega⟩,
    by simp [waits], fun j hj k hk => .inr (.inr ⟨trivial, rfl⟩)⟩) fun ⟨y, wt⟩ ⟨h4, h5, h6⟩ => ?_
  rw [uncurry_apply_pair]
  split <;> rename_i d
  · step as ⟨v, ev, lv⟩
    refine spec_mono (spares_spec W A y v (by have : v.val.length = _ := lv; omega) c key hc (by simpa [ev, waits, List.slice] using h6))
      fun y' hy => ⟨by rw [hy.1, h4]; exact lw, fin _ hy.2⟩
  · refine (spec_ok _).2 ⟨by rw [h4]; exact lw, fin _ ?_⟩
    rwa [waits, show wt.count.val = 0 by scalar_tac, List.take_zero] at h6

end Refine.SeedEngineFirm.Proof.Pass
