import Refine.SeedEngine.Proof.Check.Base
/-! # Products of pairs of blocks, and the fold of whole entries -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Checks R} {good : T → Prop} {el : T → R}

theorem part_spec (v : Slice T) (a n : Usize) : check.part v a n ⦃ r => r.val = (v.val.drop a.val).take n.val ⦄ := by
  unfold check.part
  have := v.property
  have lv : v.len.val = v.val.length := by simp
  have h1 : (if a < v.len then ok a else ok v.len) ⦃ (s : Usize) => s.val = min a.val v.val.length ⦄ := by
    split <;> rename_i c <;> simp only [spec_ok] <;> scalar_tac
  refine spec_bind h1 fun s hs => ?_
  step as ⟨i2, e2⟩
  have h2 : (if i2 < n then ok v.len else s + n) ⦃ (e : Usize) => e.val = min v.val.length (s.val + n.val) ⦄ := by
    split <;> rename_i c
    · simp only [spec_ok]; scalar_tac
    · step as ⟨e, he⟩
      scalar_tac
  refine spec_bind h2 fun e he => ?_
  refine spec_mono (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨s, e⟩ v (by scalar_tac) (by scalar_tac)) fun r hr => ?_
  rw [hr.1, List.slice]
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  simp only [List.length_take, List.length_drop] at h1 h2
  simp only [List.getElem_take, List.getElem_drop]
  congr 1; omega
theorem take_setSlice (l s : List T) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ l.length) (hs : s.length = b - a) :
    (l.setSlice! a s).take b = l.take a ++ s := by
  have e : min s.length (l.length - a) = s.length := by omega
  simp only [List.setSlice!, e, List.take_length]
  rw [List.take_left' (by simp; omega)]
/-- A range of an array, written, as the first cells then read. -/
theorem write_range {N : Usize} (u : Array T N) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ N.val) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice T)) u ⟨a, b⟩ ⦃ s back =>
      s.val.length = b.val - a.val ∧ ∀ s' : Slice T, (back s').val = u.val.setSlice! a.val s'.val ⦄ := by
  unfold core.array.Array.index_mut
  refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨a, b⟩ u.to_slice hab (by simpa using hb)) ?_
  rintro ⟨s, back⟩ ⟨-, l, eb⟩
  refine (spec_ok _).2 ⟨l, fun s' => ?_⟩
  simp [eb, Array.from_slice]
theorem read_head {N : Usize} (u : Array T N) (b : Usize) (hb : b.val ≤ N.val) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice T)) u ⟨b⟩ ⦃ s =>
      s.val = u.val.take b.val ⦄ :=
  spec_mono (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨b⟩ u.to_slice (by simpa using hb)) fun s h => by
    rw [h.1]; simp [List.slice]
theorem take_set_succ (l : List T) {k : ℕ} (h : k < l.length) (t : T) : (l.set k t).take (k + 1) = l.take k ++ [t] := by
  rw [List.take_add_one, List.take_set_of_le le_rfl, List.getElem?_set_self h]; rfl

/-- The sums s are old plus g. -/
def Adds (good : T → Prop) (el : T → R) (old : List R) (s : List T) (b : ℕ) (g : ℕ → ℕ → R) : Prop := s.length = old.length ∧
  (∀ a ∈ s, good a) ∧ ∀ m < b, ∀ n < b, (s.map el).getD (m * b + n) 0 = old.getD (m * b + n) 0 + g m n
theorem Adds.congr {old : List R} {s : List T} {b : ℕ} {g g' : ℕ → ℕ → R} (h : Adds good el old s b g)
    (e : ∀ m < b, ∀ n < b, g m n = g' m n) : Adds good el old s b g' :=
  ⟨h.1, h.2.1, fun m hm n hn => by rw [h.2.2 m hm n hn, e m hm n hn]⟩
theorem place_lt {b m n : ℕ} (hm : m < b) (hn : n < b) : m * b + n < b * b := by nlinarith
theorem place_inj {b m n m' n' : ℕ} (hn : n < b) (hn' : n' < b) (e : m * b + n = m' * b + n') : m = m' ∧ n = n' := by
  have h1 := congrArg (· % b) e
  have h2 := congrArg (· / b) e
  simp only [Nat.mul_comm _ b, Nat.mul_add_mod, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hn', Nat.mul_add_div (show 0 < b by omega),
    Nat.div_eq_of_lt hn, Nat.div_eq_of_lt hn', Nat.add_zero] at h1 h2
  exact ⟨h2, h1⟩
theorem Adds.set {old : List R} {s : List T} {b m n : ℕ} {g : ℕ → ℕ → R} (h : Adds good el old s b g) (hl : old.length = b * b)
    (hm : m < b) (hn : n < b) {t : T} {z : R} (ht : Is good el t ((s.map el).getD (m * b + n) 0 + z)) :
    Adds good el old (s.set (m * b + n) t) b fun m' n' => g m' n' + if m' = m ∧ n' = n then z else 0 := by
  have a := (are_self (el := el) h.2.1).set ht (m * b + n)
  refine ⟨by simp [h.1], a.1, fun m' hm' n' hn' => ?_⟩
  rw [a.2, getD_set]
  dsimp only
  by_cases c : m' = m ∧ n' = n
  · obtain ⟨rfl, rfl⟩ := c
    rw [if_pos ⟨rfl, by rw [List.length_map, h.1, hl]; exact place_lt hm hn⟩, if_pos ⟨rfl, rfl⟩, h.2.2 _ hm _ hn, add_assoc]
  · rw [if_neg fun e => c ⟨(place_inj hn hn' e.1).1.symm, (place_inj hn hn' e.1).2.symm⟩, if_neg c, add_zero, h.2.2 _ hm' _ hn']
/-- What a pass adds at m b + n, from the products c of blocks. -/
def pairBy (c : ℕ → ℕ → R) (m n : ℕ) : R := if m = n then c m m else if m < n then c m m + c m n + c n m + c n n else 0
/-- The products on len places of the blocks from place a on. -/
def chunk (x y : List R) (size a len m n : ℕ) : R := ∑ k ∈ range len, x.getD (m * size + a + k) 0 * y.getD (n * size + a + k) 0
theorem chunk_add (x y : List R) (size a len m n : ℕ) :
    chunk x y size 0 (a + len) m n = chunk x y size 0 a m n + chunk x y size a len m n := by
  simp only [chunk, sum_range_add, Nat.add_zero, Nat.add_assoc]
theorem piece_getD (x : List R) (a : ℕ) {len k : ℕ} (h : k < len) : ((x.drop a).take len).getD k 0 = x.getD (a + k) 0 := by
  rw [getD_take, if_pos h, getD_drop]
theorem sum_tail (a c : List R) (h : c.length ≤ a.length) (k : ℕ) :
    (((List.range c.length).map fun i => a.getD i 0 + c.getD i 0) ++ a.drop c.length).getD k 0 = a.getD k 0 + c.getD k 0 := by
  by_cases e : k < c.length
  · rw [List.getD_append _ _ _ _ (by simpa using e), getD_range_map, if_pos e]
  · rw [List.getD_append_right _ _ _ _ (by simpa using e), getD_drop, getD_past (l := c) (by omega), add_zero]
    simp only [List.length_map, List.length_range]
    congr 1; omega

section Pairs
variable {I : check.Whole T} (h : WholeLaws C good el I)
include h
theorem sums_spec (u v : Array T 64#usize) {a b c d : Slice T} {A B D E : List R} (ha : Are good el a.val A) (hb : Are good el b.val B)
    (hc : Are good el c.val D) (hd : Are good el d.val E) (n : Usize) (hn : n.val ≤ 64) (la : n.val ≤ a.val.length)
    (lb : n.val ≤ b.val.length) (lc : n.val ≤ c.val.length) (ld : n.val ≤ d.val.length) :
    check.add_pairs_loop0_loop0_loop0_loop0 I ⟨0#usize, n⟩ u v a b c d ⦃ u' v' =>
      Are good el (u'.val.take n.val) ((List.range n.val).map fun i => A.getD i 0 + D.getD i 0) ∧
      Are good el (v'.val.take n.val) ((List.range n.val).map fun i => B.getD i 0 + E.getD i 0) ⦄ := by
  unfold check.add_pairs_loop0_loop0_loop0_loop0
  refine index_loop _ (fun k (r : Array T 64#usize × Array T 64#usize) =>
    Are good el (r.1.val.take k) ((List.range k).map fun i => A.getD i 0 + D.getD i 0) ∧
    Are good el (r.2.val.take k) ((List.range k).map fun i => B.getD i 0 + E.getD i 0)) _ _ _ _ (by simp)
    ⟨by simpa using are_nil, by simpa using are_nil⟩ ?_ ?_
  · rintro i it it' ⟨u, v⟩ hi e ⟨hu, hv⟩
    simp only [check.add_pairs_loop0_loop0_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (slice_is ha i (by omega)) fun _ e1 => spec_bind (slice_is hc i (by omega)) fun _ e2 =>
      spec_bind (h.plus' e1 e2) fun t e3 => spec_bind (Array.update_spec u i t (by simp; omega)) fun _ e4 =>
      spec_bind (slice_is hb i (by omega)) fun _ e5 => spec_bind (slice_is hd i (by omega)) fun _ e6 =>
      spec_bind (h.plus' e5 e6) fun t' e7 => spec_bind (Array.update_spec v i t' (by simp; omega)) fun _ e8 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    subst e4 e8
    simp only [Array.set_val_eq, List.range_succ, List.map_append, List.map_singleton]
    rw [take_set_succ _ (by simp; omega), take_set_succ _ (by simp; omega)]
    exact ⟨hu.push e3, hv.push e7⟩
  · rintro it it' ⟨u, v⟩ e hr
    simp only [check.add_pairs_loop0_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩

variable (W : Words64) {x y : Slice T} (hx : ∀ a ∈ x.val, good a) (hy : ∀ a ∈ y.val, good a) (hl : x.val.length = y.val.length)
  {b size start here : Usize} (hb : b.val ≤ 8) (hs : size.val < 2 ^ 56) (h1 : start.val ≤ size.val) (h2 : here.val ≤ 64)
  {old : List R} (ho : old.length = b.val * b.val)
include W hx hy hl hb hs h1 h2 ho
theorem row_spec {g : ℕ → ℕ → R} (m first : Usize) (hm : m.val < b.val) (hf : first.val = m.val + 1) (sums : Slice T) (u v : Array T 64#usize)
    {p q : Slice T} (hp : p.val = (x.val.drop (m.val * size.val + start.val)).take here.val)
    (hq : q.val = (y.val.drop (m.val * size.val + start.val)).take here.val) (hg : Adds good el old sums.val b.val g) :
    check.add_pairs_loop0_loop0_loop0 I ⟨first, b⟩ x y b size sums u v start here m p q ⦃ r =>
      Adds good el old r.1.val b.val fun m' n => g m' n + if m' = m.val ∧ m.val < n then
        pairBy (chunk (x.val.map el) (y.val.map el) size.val start.val here.val) m' n else 0 ⦄ := by
  have um := umax W
  have ap := hp ▸ ((are_self (el := el) hx).drop (m.val * size.val + start.val)).take here.val
  have aq := hq ▸ ((are_self (el := el) hy).drop (m.val * size.val + start.val)).take here.val
  unfold check.add_pairs_loop0_loop0_loop0
  refine index_loop _ (fun k (r : Slice T × Array T 64#usize × Array T 64#usize) => m.val < k ∧
    Adds good el old r.1.val b.val fun m' n => g m' n + if m' = m.val ∧ m.val < n ∧ n < k then
      pairBy (chunk (x.val.map el) (y.val.map el) size.val start.val here.val) m' n else 0) _ _ _ _ (by omega)
    ⟨by omega, hg.congr fun _ _ _ _ => by rw [if_neg (by omega), add_zero]⟩ ?_ ?_
  · rintro n it it' ⟨sums, u, v⟩ hn e ⟨hmn, hr⟩
    dsimp only at hr
    simp only [check.add_pairs_loop0_loop0_loop0.body, e, bind_tc_ok]
    have b1 : n.val * size.val ≤ 8 * 2 ^ 56 := Nat.mul_le_mul (by omega) hs.le
    have b2 : m.val * size.val ≤ n.val * size.val := Nat.mul_le_mul_right _ hmn.le
    have b3 := place_lt hm hn
    have b4 : b.val * b.val ≤ 64 := Nat.mul_le_mul hb hb
    have ls : sums.val.length = b.val * b.val := hr.1.trans ho
    step as ⟨i, ei⟩
    step as ⟨i1, ei1⟩
    refine spec_bind (part_spec x i1 here) fun c hc => ?_
    step as ⟨i2, ei2⟩
    step as ⟨i3, ei3⟩
    refine spec_bind (part_spec y i3 here) fun d hd => ?_
    rw [ei1, ei] at hc; rw [ei3, ei2] at hd
    have ac := hc ▸ ((are_self (el := el) hx).drop (n.val * size.val + start.val)).take here.val
    have ad := hd ▸ ((are_self (el := el) hy).drop (n.val * size.val + start.val)).take here.val
    have lp := congrArg List.length hp
    have lq := congrArg List.length hq
    have lc := congrArg List.length hc
    have ld := congrArg List.length hd
    simp only [List.length_take, List.length_drop] at lp lq lc ld
    obtain ⟨f1, f2, f3, f4⟩ : c.val.length ≤ p.val.length ∧ p.val.length ≤ here.val ∧ q.val.length = p.val.length ∧
      d.val.length = c.val.length := by omega
    clear lp lq lc ld b1 b2 ei ei1 ei2 ei3 hc hd
    have cl : c.len.val = c.val.length := by simp
    have pl : p.len.val = p.val.length := by simp
    refine spec_bind (sums_spec h u v ap aq ac ad c.len (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
    rintro ⟨u1, v1⟩ ⟨hu, hv⟩
    refine spec_bind (write_range u1 c.len p.len (by omega) (by simp; omega)) ?_
    rintro ⟨s, back⟩ ⟨sl, hback⟩
    refine spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨c.len⟩ p (by simp; omega)) fun s1 ⟨e1, l1⟩ => ?_
    refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ s s1 (by rw [l1]; simpa using sl)) fun s2 e2 => ?_
    refine spec_bind (write_range v1 c.len p.len (by omega) (by simp; omega)) ?_
    rintro ⟨s3, back'⟩ ⟨sl', hback'⟩
    refine spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨c.len⟩ q (by simp; omega)) fun s4 ⟨e4, l4⟩ => ?_
    refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ s3 s4 (by rw [l4]; simp at sl' ⊢; omega)) fun s5 e5 => ?_
    subst e2 e5
    step as ⟨i11, e11⟩
    step as ⟨i12, e12⟩
    refine spec_bind (slice_is (are_self (el := el) hr.2.1) i12 (by omega)) fun t ht => ?_
    refine spec_bind (read_head (back s2) p.len (by simp; omega)) fun s6 e6 => ?_
    refine spec_bind (read_head (back' s5) p.len (by simp; omega)) fun s7 e7 => ?_
    rw [hback, take_setSlice _ _ (by omega) (by simp; omega) (by rw [e1]; simp), e1] at e6
    rw [hback', take_setSlice _ _ (by omega) (by simp; omega) (by rw [e4]; simp; omega), e4] at e7
    have a6 := e6 ▸ hu.append (ap.drop c.len.val)
    have a7 := e7 ▸ hv.append (aq.drop c.len.val)
    refine spec_bind (h.dot' a6 a7 (by rw [e6, e7]; simp; omega)) fun t1 ht1 => spec_bind (h.plus' ht ht1) fun t2 ht2 => ?_
    step as ⟨i15, e15⟩
    step as ⟨i16, e16⟩
    refine spec_bind (Slice.update_spec sums i16 t2 (by simp; omega)) fun s8 e8 => (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
    rw [e12, e11] at ht2
    have := hr.set ho hm hn ht2
    simp only [e8, Slice.set_val_eq, e16, e15]
    refine this.congr fun m' _ n' _ => ?_
    by_cases c1 : m' = m.val ∧ n' = n.val
    · obtain ⟨rfl, rfl⟩ := c1
      rw [if_neg (by omega), if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, hmn, by omega⟩, add_zero, pairBy, if_neg (by omega), if_pos hmn,
        dot_getD _ _ (n := here.val) (by rw [← a6.length, e6]; simp; omega)]
      congr 1
      rw [cl, ac.length, sum_congr rfl fun k hk => by
        rw [sum_tail _ _ (by rw [← ac.length, ← ap.length]; omega), ← ac.length, show c.val.length = d.val.length by omega, ad.length,
          sum_tail _ _ (by rw [← ad.length, ← aq.length]; omega), piece_getD _ _ (mem_range.1 hk), piece_getD _ _ (mem_range.1 hk),
          piece_getD _ _ (mem_range.1 hk), piece_getD _ _ (mem_range.1 hk)]]
      simp only [chunk, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by ring
    · rw [if_neg c1, add_zero]
      congr 1
      exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨sums, u, v⟩ e ⟨-, hr⟩
    simp only [check.add_pairs_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr.congr fun _ _ _ _ => by congr 1; exact if_congr (by omega) rfl rfl⟩

theorem pass_spec {g : ℕ → ℕ → R} (sums : Slice T) (u v : Array T 64#usize) (hg : Adds good el old sums.val b.val g) :
    check.add_pairs_loop0_loop0 I ⟨0#usize, b⟩ x y b size sums u v start here ⦃ r => Adds good el old r.1.val b.val fun m n =>
      g m n + pairBy (chunk (x.val.map el) (y.val.map el) size.val start.val here.val) m n ⦄ := by
  have um := umax W
  unfold check.add_pairs_loop0_loop0
  refine index_loop _ (fun k (r : Slice T × Array T 64#usize × Array T 64#usize) =>
    Adds good el old r.1.val b.val fun m n => g m n + if m < k then
      pairBy (chunk (x.val.map el) (y.val.map el) size.val start.val here.val) m n else 0) _ _ _ _ (by simp)
    (hg.congr fun _ _ _ _ => by simp) ?_ ?_
  · rintro m it it' ⟨sums, u, v⟩ hm e hr
    dsimp only at hr
    simp only [check.add_pairs_loop0_loop0.body, e, bind_tc_ok]
    have b1 : m.val * size.val ≤ 8 * 2 ^ 56 := Nat.mul_le_mul (by omega) hs.le
    have b3 := place_lt hm hm
    have b4 : b.val * b.val ≤ 64 := Nat.mul_le_mul hb hb
    have ls : sums.val.length = b.val * b.val := hr.1.trans ho
    step as ⟨i, ei⟩
    step as ⟨i1, ei1⟩
    refine spec_bind (part_spec x i1 here) fun p hp => ?_
    step as ⟨i2, ei2⟩
    step as ⟨i3, ei3⟩
    refine spec_bind (part_spec y i3 here) fun q hq => ?_
    rw [ei1, ei] at hp; rw [ei3, ei2] at hq
    have ap := hp ▸ ((are_self (el := el) hx).drop (m.val * size.val + start.val)).take here.val
    have aq := hq ▸ ((are_self (el := el) hy).drop (m.val * size.val + start.val)).take here.val
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    refine spec_bind (slice_is (are_self (el := el) hr.2.1) i5 (by omega)) fun t ht => ?_
    refine spec_bind (h.dot' ap aq (by rw [hp, hq]; simp [hl])) fun t1 ht1 => spec_bind (h.plus' ht ht1) fun t2 ht2 => ?_
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    refine spec_bind (Slice.update_spec sums i7 t2 (by simp; omega)) fun s es => ?_
    step as ⟨i8, e8⟩
    rw [e5, e4] at ht2
    have := hr.set ho hm hm ht2
    rw [← e6, ← e7, ← Slice.set_val_eq, ← es] at this
    refine spec_bind (row_spec h W hx hy hl hb hs h1 h2 ho m i8 hm e8 s u v hp hq this) ?_
    rintro ⟨s1, u1, v1⟩ h1
    refine (spec_ok _).2 ⟨_, rfl, h1.congr fun m' _ n _ => ?_⟩
    rw [add_assoc, add_assoc]
    congr 1
    rcases lt_trichotomy m' m.val with c | rfl | c
    · rw [if_pos c, if_neg (by omega), if_neg (by omega), if_pos (by omega), add_zero, add_zero]
    · rw [if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _), zero_add]
      rcases lt_trichotomy n m.val with c | rfl | c
      · rw [if_neg (by omega), if_neg (by omega), pairBy, if_neg (by omega), if_neg (by omega), add_zero]
      · rw [if_pos ⟨rfl, rfl⟩, if_neg (by omega), add_zero, pairBy, if_pos rfl, dot_getD _ _ (n := here.val) (by simp)]
        exact sum_congr rfl fun k hk => by rw [piece_getD _ _ (mem_range.1 hk), piece_getD _ _ (mem_range.1 hk)]
      · rw [if_neg (by omega), if_pos ⟨rfl, c⟩, zero_add]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero, add_zero]
  · rintro it it' ⟨sums, u, v⟩ e hr
    simp only [check.add_pairs_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr.congr fun _ hm _ _ => by rw [if_pos hm]⟩
end Pairs

theorem add_pairs_spec (W : Words64) {I : check.Whole T} (h : WholeLaws C good el I) (x y sums : Slice T) (b size : Usize)
    (hx : ∀ a ∈ x.val, good a) (hy : ∀ a ∈ y.val, good a) (hl : x.val.length = y.val.length) (hb : b.val ≤ 8) (hs : size.val < 2 ^ 56)
    (hn : sums.val.length = b.val * b.val) (hg : ∀ a ∈ sums.val, good a) :
    check.add_pairs I x y b size sums ⦃ r => Paired good el sums.val r.val (x.val.map el) (y.val.map el) b.val size.val ⦄ := by
  have um := umax W
  have run : check.RUN.val = 64 := by unfold check.RUN; rfl
  obtain ⟨z, hz, -⟩ := h.zero
  unfold check.add_pairs check.add_pairs_loop0
  simp only [hz, bind_tc_ok]
  refine spec_bind (loop.spec_decr_nat (fun r => size.val - r.2.2.2.val)
    (fun r : Slice T × Array T 64#usize × Array T 64#usize × Usize => r.2.2.2.val ≤ size.val ∧
      Adds good el (sums.val.map el) r.1.val b.val (pairBy (chunk (x.val.map el) (y.val.map el) size.val 0 r.2.2.2.val)))
    (fun r => Adds good el (sums.val.map el) r.1.val b.val (pairBy (chunk (x.val.map el) (y.val.map el) size.val 0 size.val))) _ _ ?_
    ⟨by simp, by simp, hg, fun m _ n _ => by simp [pairBy, chunk]⟩) ?_
  · rintro ⟨s, u, v, a⟩ ⟨ha, hr⟩
    dsimp only at ha hr
    simp only [check.add_pairs_loop0.body]
    split <;> rename_i c
    · step as ⟨i, ei⟩
      have hh : (if i < check.RUN then size - a else ok check.RUN) ⦃ (r : Usize) => 0 < r.val ∧ r.val ≤ 64 ∧ a.val + r.val ≤ size.val ⦄ := by
        split <;> rename_i c'
        · step as ⟨r, er⟩ <;> scalar_tac
        · simp only [spec_ok]; scalar_tac
      refine spec_bind hh fun here ⟨p1, p2, p3⟩ => ?_
      refine spec_bind (pass_spec h W hx hy hl hb hs ha p2 (by simpa using hn) s u v hr) ?_
      rintro ⟨s1, u1, v1⟩ h1
      step as ⟨a1, e1⟩
      refine ⟨by omega, h1.congr fun m _ n _ => ?_, by omega⟩
      simp only [e1, pairBy, chunk_add]
      split_ifs <;> ring
    · simp only [spec_ok]
      rwa [show a.val = size.val by scalar_tac] at hr
  · rintro ⟨s, u, v⟩ hr
    refine spec_bind (h.wipe_array u) fun _ _ => spec_bind (h.wipe_array v) fun _ _ => (spec_ok _).2
      ⟨by simpa using hr.1, hr.2.1, fun m hm n hn => ?_⟩
    rw [hr.2.2 m hm n hn]; rfl

theorem mixed_length (v w : List R) (size count : ℕ) : (mixed v w size count).length = v.length := by simp [mixed]
theorem mixed_getD (v w : List R) (size : ℕ) {count : ℕ} (h : count ≤ v.length) (i : ℕ) : (mixed v w size count).getD i 0 =
    if i < count then ∑ m ∈ range w.length, w.getD m 0 * v.getD (m * size + i) 0 else v.getD i 0 := by
  by_cases c : i < v.length
  · rw [List.getD_eq_getElem _ _ (by simpa [mixed] using c), List.getD_eq_getElem _ _ c]; simp [mixed]
  · rw [getD_past (by rw [mixed_length]; omega), if_neg (by omega), getD_past (by omega)]
theorem sum_short (w : List R) {c : ℕ} (hc : c ≤ w.length) (g : ℕ → R) (hg : ∀ m, c ≤ m → g m = 0) :
    ∑ m ∈ range (w.take c).length, (w.take c).getD m 0 * g m = ∑ m ∈ range w.length, w.getD m 0 * g m := by
  rw [List.length_take, min_eq_left hc]
  refine (sum_congr rfl fun m hm => by rw [getD_take, if_pos (mem_range.1 hm)]).trans
    (sum_subset (range_subset_range.2 hc) fun m _ hm => ?_)
  rw [hg m (by simpa using hm), mul_zero]
theorem tail_mut (v : alloc.vec.Vec T) (a : Usize) (ha : a.val ≤ v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice T) v ⟨a⟩ ⦃ s back => s.val = v.val.drop a.val ∧
      ∀ s' : Slice T, s'.val.length = v.val.length - a.val → (back s').val = v.val.take a.val ++ s'.val ⦄ := by
  unfold alloc.vec.Vec.index_mut
  refine spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨a⟩ v.slice ha) ?_
  rintro ⟨s, back⟩ ⟨e, -, eb⟩
  refine (spec_ok _).2 ⟨e, fun s' ls => ?_⟩
  have : (⟨back s'⟩ : alloc.vec.Vec T).val = v.val.setSlice! a.val s'.val := eb s'
  rw [this, ← take_setSlice _ _ ha le_rfl ls, List.take_of_length_le (by simp)]

theorem fold_whole_spec (W : Words64) {I : check.Whole T} (h : WholeLaws C good el I) (v : alloc.vec.Vec T) (w : Slice T) (size : Usize)
    (hv : ∀ a ∈ v.val, good a) (hw : ∀ a ∈ w.val, good a) (h0 : v.val ≠ []) (h1 : 1 ≤ w.val.length) (h8 : w.val.length ≤ 8)
    (hs : size.val = upto v.val.length w.val.length) (hl : v.val.length < 2 ^ 56) :
    check.fold_whole I v w size ⦃ r => Are good el r.val (blend (w.val.map el) size.val (v.val.map el)) ⦄ := by
  have um := umax W
  have n0 : 0 < v.val.length := List.length_pos_iff.2 h0
  have s0 : 0 < size.val := hs ▸ upto_pos n0 h1
  have s1 : size.val ≤ v.val.length := hs ▸ upto_le _ h1
  have s2 : upto v.val.length size.val ≤ w.val.length := upto_le_of s0 (by rw [Nat.mul_comm, hs]; exact le_mul_upto _ h1)
  have s3 := le_mul_upto v.val.length s0
  have s4 := mul_upto_lt v.val.length s0
  have s5 := upto_pos n0 s0
  unfold check.fold_whole
  step as ⟨blocks, eb⟩
  have eb : blocks.val = upto v.val.length size.val := by rw [eb]; simp [upto]
  rw [← eb] at s2 s3 s4 s5
  step as ⟨i2, e2⟩
  have s6 : size.val * blocks.val = i2.val * size.val + size.val := by
    rw [show blocks.val = i2.val + 1 by omega]; ring
  rw [s6] at s3 s4
  step as ⟨i3, e3⟩
  have lv : v.len.val = v.val.length := by simp
  step as ⟨full, ef⟩
  rw [lv, e3] at ef
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨blocks⟩ w s2) fun a ⟨ea, _⟩ => ?_
  have aa : Are good el a.val ((w.val.map el).take blocks.val) := by
    rw [ea, List.slice]; exact (are_self hw).take _
  have la : a.val.length = blocks.val := by rw [aa.length]; simp; omega
  refine spec_bind (h.mix v.slice a size full hv aa.1 (by omega) (by omega) (by omega)
    (by rw [la, ← e2]; show _ ≤ v.val.length; omega)) fun m1 h1 => ?_
  rw [aa.2] at h1
  have h1 : Are good el m1.val (mixed (v.val.map el) ((w.val.map el).take blocks.val) size.val full.val) := h1
  have l1 : m1.val.length = v.val.length := by rw [h1.length, mixed_length, List.length_map]
  have first : ∀ k < full.val, (m1.val.map el).getD k 0 = (blend (w.val.map el) size.val (v.val.map el)).getD k 0 := fun k hk => by
    rw [h1.2, mixed_getD _ _ _ (by simp; omega), if_pos hk, blend_getD _ _ (by omega)]
    refine sum_short _ (by simpa using s2) _ fun m hm => getD_past ?_
    have : (i2.val + 1) * size.val ≤ m * size.val := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at this
    simp; omega
  refine spec_bind (Pₘ := fun v1 : alloc.vec.Vec T => v1.val.length = v.val.length ∧ (∀ a ∈ v1.val, good a) ∧
    ∀ k < size.val, (v1.val.map el).getD k 0 = (blend (w.val.map el) size.val (v.val.map el)).getD k 0) ?_ ?_
  · split <;> rename_i c
    · have c : full.val < size.val := c
      have i0 : 0 < i2.val := by
        by_contra z
        rw [show i2.val = 0 by omega] at ef; omega
      refine spec_bind (tail_mut ⟨m1⟩ full (by show _ ≤ m1.val.length; omega)) ?_
      rintro ⟨t, back⟩ ⟨et, hback⟩
      have at' : Are good el t.val _ := et ▸ h1.drop full.val
      have lt : t.val.length = v.val.length - full.val := by rw [et]; simp [l1]
      step as ⟨i4, e4⟩
      refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨i4⟩ w (by show _ ≤ w.val.length; dsimp only; omega))
        fun a' ⟨ea', _⟩ => ?_
      have aa' : Are good el a'.val ((w.val.map el).take i4.val) := by
        rw [ea', List.slice]; exact (are_self hw).take _
      have la' : a'.val.length = i2.val := by rw [aa'.length]; simp; omega
      step as ⟨i5, e5⟩
      have s7 : (i2.val - 1) * size.val + size.val = i2.val * size.val := by
        obtain ⟨j, ej⟩ : ∃ j, i2.val = j + 1 := ⟨i2.val - 1, by omega⟩
        rw [ej, Nat.add_sub_cancel, Nat.succ_mul]
      refine spec_bind (h.mix t a' size i5 at'.1 aa'.1 (by omega) (by omega) (by omega) (by rw [la', lt]; omega)) fun m2 h2 => ?_
      rw [aa'.2, at'.2] at h2
      have l2 : m2.val.length = t.val.length := by rw [h2.length, mixed_length, ← at'.length]
      have e := hback m2 (by rw [l2, lt]; show _ = m1.val.length - _; omega)
      have ae := e ▸ (h1.take full.val).append h2
      refine (spec_ok _).2 ⟨by rw [e]; simp [l1]; omega, ae.1, fun k hk => ?_⟩
      have lf : (List.take full.val (mixed (v.val.map el) ((w.val.map el).take blocks.val) size.val full.val)).length = full.val := by
        simp [mixed_length]; omega
      rw [ae.2]
      by_cases c' : k < full.val
      · rw [List.getD_append _ _ _ _ (by omega), getD_take, if_pos c', ← h1.2, first k c']
      · rw [List.getD_append_right _ _ _ _ (by omega), lf, mixed_getD _ _ _ (by rw [← at'.length]; omega), if_pos (by omega),
          blend_getD _ _ hk]
        refine .trans ?_ (sum_short _ (c := i4.val) (by simp; omega) _ fun m hm => getD_past ?_)
        · refine sum_congr rfl fun m _ => ?_
          rw [getD_drop, mixed_getD _ _ _ (by simp; omega), if_neg (by omega)]
          congr 2; omega
        · have : i2.val * size.val ≤ m * size.val := Nat.mul_le_mul_right _ (by omega)
          simp; omega
    · have c : ¬ full.val < size.val := c
      exact (spec_ok _).2 ⟨l1, h1.1, fun k hk => first k (by omega)⟩
  · rintro v1 ⟨l1, g1, e1⟩
    refine spec_bind (tail_mut v1 size (by omega)) ?_
    rintro ⟨t, back⟩ ⟨et, hback⟩
    refine spec_bind (h.wipe_slice t) fun t' lt => spec_mono (alloc.vec.Vec.truncate_spec _ _ _) fun r hr => ?_
    rw [hr, hback t' (by rw [lt, et]; simp), List.take_left' (by simp; omega)]
    refine ⟨fun a ha => g1 a (List.mem_of_mem_take ha), ext_getD (by simp; omega) fun k hk => ?_⟩
    have hk : k < size.val := by simp at hk; omega
    rw [List.map_take, getD_take, if_pos hk, e1 k hk]

end Refine.SeedEngine.Batch.Check.Proof
