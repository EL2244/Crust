import Refine.Serac.Proof.View.Limits
import Refine.Serac.Proof.Tests
/-! # The reply to the top -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.profile (Profile Kind)
open Common (Bytes)
open Refine.NunatakCores (block atCore runs slotOf pairs byPlace spread inSlot Within Cores ranges place plane)
open Refine.NunatakCores.Proof (block_spec' runs_spec' places_spec' scatter_bits_spec ones mem_inSlot inSlot_nodup inSlot_length range_at
  wordAt allUnder_iff wordAt_set wordAt_zero vi_eq byPlace_congr words_ext place_vi nats_get cast32 castQ)
open Common.Negacyclic (mul conj)
open Fips204 (R Rq ml65 real w1Encode toRq sampleInBall)
open Refine.Mldsa (vi rq si centre1 norm1 AllUnder used ballLoop)
open _root_.MoulinCores (Admitted sideSquares)
variable {p : Profile} {L : view.Limits} {S : ℕ}

theorem split_place {i n k a len : ℕ} (h : a + len ≤ n) :
    (k * n + a ≤ i ∧ i < k * n + a + len) ↔ (i / n = k ∧ a ≤ i % n ∧ i % n < a + len) := by
  have e := Nat.div_add_mod' i n
  constructor
  · rintro ⟨h1, h2⟩
    have : i / n = k := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
    rw [this] at e
    omega
  · rintro ⟨rfl, h1, h2⟩
    omega

/-- The loop writes run number k of the bits at place a of stage number k. -/
theorem place_loop (W : Words64) {c : nunatak_cores.profile.Profile} (h : Cores c) (a len m : Usize) (top : Slice U64) (bits : alloc.vec.Vec U64)
    (hm : m.val = 4 * c.stages.val) (ha : a.val + len.val ≤ block c) (ht : top.val.length = 96)
    (hb : bits.val.length = (m.val * len.val + 63) / 64) (hz : ∀ i, a.val ≤ i % block c → bit top.val i = false) :
    view.place_top_loop a len ⟨0#usize, m⟩ top c.form c.n c.f c.stages c.nonce_digits c.block_digits c.middle c.cell_bits c.masks c.slots
      c.approvers c.sealed bits ⦃ r => r.val.length = 96 ∧ ∀ i, bit r.val i = if i < 6144 ∧ a.val ≤ i % block c ∧ i % block c < a.val + len.val
        then bit bits.val (i / block c * len.val + (i % block c - a.val)) else bit top.val i ⦄ := by
  obtain ⟨b1, -, b3, b4, b5, b6⟩ := h.block_eq
  have := @usize_big
  have hc := core_val
  have ml : m.val * len.val ≤ 24 * 1536 := Nat.mul_le_mul (by omega) (by omega)
  have eb : bits.deref.val = bits.val := by simp [alloc.vec.Vec.deref]
  unfold view.place_top_loop
  refine index_loop _ (fun k (r : Slice U64) => r.val.length = 96 ∧ ∀ i, bit r.val i =
    if i / block c < k ∧ a.val ≤ i % block c ∧ i % block c < a.val + len.val
      then bit bits.val (i / block c * len.val + (i % block c - a.val)) else bit top.val i) _ _ _ _ (by simp) ⟨ht, by simp⟩ ?_ ?_
  · rintro k it it' r hk e ⟨h1, h2⟩
    simp only [view.place_top_loop.body, e, bind_tc_ok]
    have hd : k.val / c.stages.val < 4 := Nat.div_lt_of_lt_mul (by omega)
    have hr : k.val % c.stages.val < c.stages.val := Nat.mod_lt _ (by omega)
    step as ⟨i10, h10⟩
    have : i10.val * profile.CORE.val ≤ 3 * 1536 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i11, h11⟩
    step as ⟨i12, h12⟩
    refine spec_bind (block_spec' h) fun n (hn : n.val = block c) => ?_
    have : i12.val * n.val ≤ 6 * 1536 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i14, h14⟩
    step as ⟨i15, h15⟩
    have e15 : i15.val = k.val * block c := by
      rw [h15, h11, h14, h10, h12, hn, hc, ← b1, ← Nat.mul_assoc, ← Nat.add_mul, Nat.div_add_mod']
    have hkn : k.val * block c + block c ≤ 6144 := by
      rw [← Nat.succ_mul]; exact (Nat.mul_le_mul_right _ (show k.val.succ ≤ 4 * c.stages.val by omega)).trans (by rw [Nat.mul_assoc, b1])
    have hkl : k.val * len.val + len.val ≤ m.val * len.val := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hk
    step as ⟨i16, h16⟩
    step as ⟨i17, h17⟩
    have sp (i : ℕ) := split_place (i := i) (k := k.val) ha
    refine spec_bind (copy_bits_spec W r bits.deref i16 i17 len (by omega) (by rw [eb]; omega) (by omega)
      (by rw [eb]; omega) fun i hi => ?_) fun y hy => ⟨_, rfl, hy.1.trans h1, fun i => ?_⟩
    · have := (sp (i16.val + i)).1 ⟨by omega, by omega⟩
      rw [h2, if_neg (by omega)]
      exact hz _ this.2.1
    · rw [hy.2, h16, e15]
      by_cases d : k.val * block c + a.val ≤ i ∧ i < k.val * block c + a.val + len.val
      · obtain ⟨d1, d2, d3⟩ := (sp i).1 d
        have e := Nat.div_add_mod' i (block c)
        rw [if_pos d, if_pos ⟨by omega, d2, d3⟩, d1, h17]
        rw [d1] at e
        rw [eb, show i - (k.val * block c + a.val) = i % block c - a.val by omega]
      · rw [if_neg d, h2]
        exact if_congr ⟨fun u => ⟨by omega, u.2⟩, fun u => ⟨by by_contra g; exact d ((sp i).2 ⟨by omega, u.2⟩), u.2⟩⟩ rfl rfl
  · rintro it it' r e ⟨h1, h2⟩
    simp only [view.place_top_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, h1, fun i => (h2 i).trans (if_congr (and_congr_left' ?_) rfl rfl)⟩
    rw [Nat.div_lt_iff_lt_mul (by omega), hm, Nat.mul_assoc, b1]

theorem place_top_spec (W : Words64) (top : Slice U64) (x : Usize × Usize × U32) (b : Slice U8) (h : Row p) (hL : IsLimits L p)
    (hx : x.1.val + x.2.1.val ≤ block p.cores) (ht : top.val.length = 96) (hz : ∀ i, x.1.val ≤ i % block p.cores → bit top.val i = false) :
    view.place_top top L x b ⦃ r top' => top'.val.length = 96 ∧ match unpackBits (4 * stages p * x.2.1.val) (bytes b.val) with
      | none => r = .Err .Malformed
      | some n => r = .Ok () ∧ ∀ i, bit top'.val i = if i < 6144 ∧ x.1.val ≤ i % block p.cores ∧ i % block p.cores < x.1.val + x.2.1.val
          then n.testBit (i / block p.cores * x.2.1.val + (i % block p.cores - x.1.val)) else bit top.val i ⦄ := by
  obtain ⟨-, -, -, b4, -⟩ := h.cores.block_eq
  have hs : p.cores.stages.val ≤ 3 := h.stages.2
  have := @usize_big
  obtain ⟨a, len, o⟩ := x
  dsimp only at hx hz
  unfold view.place_top
  rw [hL.profile]
  simp only [uncurry_apply_pair]
  step as ⟨i, hi⟩
  have : i.val * len.val ≤ 12 * 1536 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨j, hj⟩
  refine spec_bind (take_bits_spec W b j (by omega)) fun r hr => ?_
  have ej : j.val = 4 * stages p * len.val := by rw [hj, hi]
  rcases Take.cases hr with ⟨rfl, eo⟩ | ⟨bits, n, rfl, eo, hb, rfl⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on, spec_ok]
    rw [← ej, eo]
    exact ⟨ht, rfl⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step as ⟨m, hm⟩
  refine spec_bind (place_loop W h.cores a len m top bits hm hx ht (by rw [hb, hj, hi, hm]) hz) fun y hy => ?_
  rw [spec_ok, ← ej, eo]
  exact ⟨hy.1, rfl, hy.2⟩

/-! ## All blocks -/
theorem tops_length : ∀ (l : List Part) (b : Bytes) {ns : List ℕ}, tops p l b = some ns → ns.length = l.length
  | [], _, _, e => by cases e; rfl
  | x :: l, b, ns, e => by
    obtain ⟨n, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨ms, g, rfl⟩ := Option.map_eq_some_iff.1 e
    simp [tops_length l _ g]
theorem tops_concat (x : Part) : ∀ (l : List Part) (b : Bytes), tops p (l ++ [x]) b = (tops p l b).bind fun ns =>
    (unpackBits (4 * stages p * x.2.1) ((b.drop (l.map (topBytes p)).sum).take (topBytes p x))).map fun n => ns ++ [n]
  | [], b => by simp only [List.nil_append, tops, List.map_nil, List.sum_nil, List.drop_zero]; cases unpackBits _ _ <;> rfl
  | y :: l, b => by
    simp only [List.cons_append, tops, tops_concat x l, List.map_cons, List.sum_cons, List.drop_drop]
    cases unpackBits (4 * stages p * y.2.1) _ <;> [rfl; skip]
    cases tops p l _ <;> [rfl; skip]
    simp only [Option.bind_some, Option.map_some]
    cases unpackBits _ _ <;> rfl
/-- The first place of block number b, and the block that holds a place. -/
def start (l : List Part) (b : ℕ) : ℕ := ((l.take b).map (·.2.1)).sum
def holder (l : List Part) (y : ℕ) : ℕ := l.findIdx fun x => y < x.1 + x.2.1
theorem start_mono (l : List Part) {a b : ℕ} (h : a ≤ b) : start l a ≤ start l b := by
  rw [start, start, show l.take a = (l.take b).take a by rw [List.take_take, Nat.min_eq_left h]]; exact take_le ..
theorem ends_at (h : Row p) {b : ℕ} (hb : b < (blocks p S).length) :
    (blocks p S)[b].1 = start (blocks p S) b ∧ (blocks p S)[b].1 + (blocks p S)[b].2.1 = start (blocks p S) (b + 1) :=
  ⟨blocks_first h b hb, by rw [blocks_first h b hb, start, sum_succ _ _ hb]⟩
theorem holder_eq (h : Row p) {b y : ℕ} (hb : b < (blocks p S).length) (h1 : start (blocks p S) b ≤ y) (h2 : y < start (blocks p S) (b + 1)) :
    holder (blocks p S) y = b := by
  rw [holder, List.findIdx_eq hb]
  refine ⟨by simpa [(ends_at h hb).2] using h2, fun j hj => ?_⟩
  have := (ends_at (S := S) h (hj.trans hb)).2
  have := start_mono (blocks p S) (show j + 1 ≤ b from hj)
  simp; omega
theorem holder_lt (h : Row p) {b y : ℕ} (hb : b ≤ (blocks p S).length) (h2 : y < start (blocks p S) b) : holder (blocks p S) y < b := by
  induction b with
  | zero => simp [start] at h2
  | succ b ih =>
    by_cases c : y < start (blocks p S) b
    · exact (ih (by omega) c).trans (by omega)
    · rw [holder_eq h hb (by omega) h2]; omega
/-- Bit i of the top, from the bits of the blocks. -/
def topBit (p : Profile) (l : List Part) (ns : List ℕ) (i : ℕ) : Bool :=
  let b := holder l (i % block p.cores)
  ns[b]!.testBit (i / block p.cores * l[b]!.2.1 + (i % block p.cores - l[b]!.1))
theorem topOf_bit (l : List Part) (ns : List ℕ) (i : ℕ) : (topOf p l ns).testBit i = (decide (i < 6144) && topBit p l ns i) := by
  by_cases c : i < 6144
  · rw [topOf, Nat.testBit_ofBits_lt _ _ c]; simp [c, topBit, holder]
  · rw [topOf, Nat.testBit_ofBits_ge _ _ (by omega)]; simp [c]

theorem zeros (k i : ℕ) : bit (List.replicate k 0#u64) i = false := by
  rw [bit_eq]
  by_cases h : i / 64 < k <;> simp [h]

theorem top_loop (W : Words64) (parts : alloc.vec.Vec (Usize × Usize × U32)) (reply : Slice U8) (top : alloc.vec.Vec U64) (h : Row p)
    (hL : IsLimits L p) (hp : parts.val.map part = blocks p S) (hr : reply.val.length = ((blocks p S).map (topBytes p)).sum)
    (ht : top.val = List.replicate 96 0#u64) :
    view.View.take_top_loop0 ⟨0#usize, parts.len⟩ parts L reply top 0#usize (.Ok ()) ⦃ top' r => top'.val.length = 96 ∧
      match tops p (blocks p S) (bytes reply.val) with
      | none => r = .Err .Malformed
      | some ns => r = .Ok () ∧ wide top'.val = topOf p (blocks p S) ns ⦄ := by
  obtain ⟨-, -, b3, -⟩ := h.cores.block_eq
  have := @usize_big
  have tl := (tops_le (S := S) h).2
  have hlen : parts.val.length = (blocks p S).length := by simpa using congrArg List.length hp
  unfold view.View.take_top_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec U64 × Usize × core.result.Result Unit seed_engine.Abort) => s.1.val.length = 96 ∧
    s.2.1.val = (((blocks p S).take k).map (topBytes p)).sum ∧ match tops p ((blocks p S).take k) (bytes reply.val) with
      | none => s.2.2 = .Err .Malformed
      | some ns => s.2.2 = .Ok () ∧ ∀ i, bit s.1.val i =
          (decide (i < 6144 ∧ i % block p.cores < start (blocks p S) k) && topBit p (blocks p S) ns i)) _ _ _ _ (by simp) ?_ ?_ ?_
  · refine ⟨by simp [ht], by simp, rfl, fun i => ?_⟩
    rw [ht, zeros]; simp [start]
  · rintro b it it' ⟨t, a, st⟩ hb e ⟨h1, h2, h3⟩
    have hb : b.val < parts.val.length := by simpa using hb
    have hb' : b.val < (blocks p S).length := hlen ▸ hb
    have eb : (blocks p S)[b.val] = part parts.val[b.val] := by simp [← hp]
    have e1 := sum_succ (topBytes p) (blocks p S) hb'
    have l1 := take_le (topBytes p) (blocks p S) (b.val + 1)
    obtain ⟨s1, s2⟩ := ends_at (S := S) h hb'
    dsimp only at h1 h2 h3
    simp only [view.View.take_top_loop0.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    refine spec_bind (top_bytes_spec W x h hL (hx ▸ (part_at h hp hb).2)) fun size hsize => ?_
    rw [eb, ← hx] at e1 s1 s2
    have tc := tops_concat (p := p) (part x) ((blocks p S).take b.val) (bytes reply.val)
    rw [show (blocks p S).take b.val ++ [part x] = (blocks p S).take (b.val + 1) by
      rw [List.take_succ_eq_append_getElem hb', eb, hx]] at tc
    cases eo : tops p ((blocks p S).take b.val) (bytes reply.val) with
    | none =>
      rw [eo] at h3 tc
      subst h3
      simp only [core.result.Result.is_ok, bind_tc_ok, Bool.false_eq_true, if_false, uncurry_apply_pair]
      step as ⟨a', ha'⟩
      exact ⟨_, rfl, h1, by dsimp only; omega, by rw [tc]; rfl⟩
    | some ns =>
      rw [eo] at h3 tc
      obtain ⟨rfl, h3⟩ := h3
      have nl : ns.length = b.val := by rw [tops_length _ _ eo, List.length_take, Nat.min_eq_left hb'.le]
      simp only [core.result.Result.is_ok, bind_tc_ok, if_true, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair, bind_assoc_eq]
      step as ⟨x', hx'⟩
      obtain rfl : x' = x := hx'.trans hx.symm
      step as ⟨z, hz⟩
      step as ⟨s, hs⟩
      have es : bytes s.val = ((bytes reply.val).drop (((blocks p S).take b.val).map (topBytes p)).sum).take (topBytes p (part x')) := by
        rw [hs, hz, List.slice, Nat.add_sub_cancel_left, h2, hsize]; simp [bytes, List.map_take, List.map_drop]
      refine spec_bind (place_top_spec W t.slice x' s h hL (hx' ▸ (part_at h hp hb).1) h1 fun i hi => ?_) ?_
      · exact (h3 i).trans (by simp only [part] at s1; simp; omega)
      rintro ⟨r, y⟩ ⟨g1, g2⟩
      simp only [uncurry_apply_pair, bind_tc_ok]
      step as ⟨a', ha'⟩
      refine ⟨_, rfl, g1, by dsimp only; omega, ?_⟩
      rw [tc, Option.bind_some, ← es]
      simp only [part] at s1 s2 ⊢
      cases eu : unpackBits (4 * stages p * x'.2.1.val) (bytes s.val) with
      | none => rw [eu] at g2; exact g2
      | some n =>
        rw [eu] at g2
        refine ⟨g2.1, fun i => (g2.2 i).trans ?_⟩
        split
        · rename_i c
          have := holder_eq (y := i % block p.cores) h hb' (by omega) (by omega)
          rw [topBit, this, getElem!_pos (blocks p S) _ hb', eb, ← hx', getElem!_pos (ns ++ [n]) _ (by simp [nl]),
            List.getElem_append_right (by omega), decide_eq_true ⟨c.1, by omega⟩]
          simp [part]
        · rename_i c
          refine (h3 i).trans ?_
          by_cases d : i < 6144 ∧ i % block p.cores < start (blocks p S) b.val
          · have := holder_lt h hb'.le d.2
            rw [decide_eq_true d, decide_eq_true ⟨d.1, by omega⟩, topBit, topBit, getElem!_pos (ns ++ [n]) _ (by simp; omega),
              List.getElem_append_left (by omega), getElem!_pos ns _ (by omega)]
          · rw [decide_eq_false d, decide_eq_false (by omega)]; rfl
  · rintro it it' ⟨t, a, st⟩ e ⟨h1, -, h3⟩
    simp only [view.View.take_top_loop0.body, e, bind_tc_ok]
    rw [show parts.len.val = (blocks p S).length by simpa using hlen, List.take_length] at h3
    refine ⟨_, rfl, h1, ?_⟩
    cases eo : tops p (blocks p S) (bytes reply.val) with
    | none => rw [eo] at h3; exact h3
    | some ns =>
      rw [eo] at h3
      refine ⟨h3.1, Nat.eq_of_testBit_eq fun i => (h3.2 i).trans ?_⟩
      have : i % block p.cores < start (blocks p S) (blocks p S).length := by
        rw [start, List.take_length, blocks_sum h]; exact Nat.mod_lt _ (by omega)
      simp [topOf_bit, this]

end Refine.Serac.Proof
