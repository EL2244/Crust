import Refine.SeedEngine.Statement.Bytes
import Refine.SeedEngine.Proof.Fields
import Refine.Mldsa.Proof.Scalar
/-! # Readers of byte forms -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine

namespace Take
theorem usize_max (W : Words64) : Usize.max = 2 ^ 64 - 1 := by
  have : System.Platform.numBits = 64 := W
  simp [Usize.max, Usize.numBits, this]
theorem number_drop (x : Common.Bytes) (a : ℕ) : number (x.drop a) = number x / 256 ^ a := by
  induction a generalizing x with
  | zero => simp
  | succ a ih =>
    cases x with
    | nil => simp [number]
    | cons c x =>
      have := c.isLt
      rw [List.drop_succ_cons, ih, number_cons, pow_succ', ← Nat.div_div_eq_div_mul]
      congr 1; omega
theorem number_take (x : Common.Bytes) (n : ℕ) : number (x.take n) = number x % 256 ^ n := by
  induction n generalizing x with
  | zero => simp [number, Nat.mod_one]
  | succ n ih =>
    cases x with
    | nil => simp [number]
    | cons c x =>
      have := c.isLt
      rw [List.take_succ_cons, number_cons, ih, number_cons, pow_succ', Nat.mod_mul]
      congr 1
      · omega
      · congr 2; omega
theorem byte_digit (l : List U8) (i : ℕ) (h : i < l.length) : l[i].val = number (bytes l) / 2 ^ (8 * i) % 2 ^ 8 := by
  have e := number_take ((bytes l).drop i) 1
  rw [number_drop, ← bytes_drop, List.drop_eq_getElem_cons h, bytes_cons, List.take_succ_cons, List.take_zero, number_one] at e
  rw [e, pow_mul]; norm_num
theorem number_lt' (l : List U8) : number (bytes l) < 2 ^ (8 * l.length) := by
  have := number_lt (bytes l)
  rwa [bytes_length, show 256 = 2 ^ 8 by norm_num, ← pow_mul] at this
theorem mapM_none {α β : Type} (f : α → Option β) (l : List α) {x : α} (hx : x ∈ l) (e : f x = none) : l.mapM f = none := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rw [List.mapM_cons]
    rcases List.mem_cons.1 hx with rfl | h
    · simp [e]
    · cases f y <;> simp [ih h]
end Take
open Take

variable (W : Words64)
include W
@[step] theorem word_spec (b : Slice U8) (i : Usize) (h : 8 * i.val + 8 ≤ b.val.length) :
    lanes.word b i ⦃ r => r.val = number (((bytes b.val).drop (8 * i.val)).take 8) ⦄ := by
  unfold lanes.word
  have := usize_max W
  have := b.property
  step as ⟨s, back, hs, hb⟩
  step as ⟨a, ha⟩
  step as ⟨a', ha'⟩
  step as ⟨z, hz⟩
  step as ⟨s1, h1, h1'⟩
  step as ⟨s2, h2⟩
  rw [u64_from_le, hb, h2, Array.from_slice_val _ _ (by simp only [Slice.length] at h1'; simp; omega), h1, List.slice, bytes_take, bytes_drop,
    ha, show z.val - 8 * i.val = 8 by omega]
@[step] theorem bytes_spec (count bits : Usize) (h : count.val < 2 ^ 56) (hb : bits.val ≤ 32) :
    wire.bytes count bits ⦃ r => r.val = (count.val * bits.val + 7) / 8 ⦄ := by
  unfold wire.bytes
  have := usize_max W
  have : count.val * bits.val ≤ 2 ^ 56 * 32 := Nat.mul_le_mul h.le hb
  step*

/-- The words hold the first k bytes of b, and zeros after them. -/
def Take.Filled (b : Slice U8) (n k : ℕ) (v : alloc.vec.Vec U64) : Prop :=
  v.val.length = n ∧ ∀ p, bit v.val p = (decide (p < 8 * k) && (number (bytes b.val)).testBit p)
omit W in
theorem Take.bit_set (l : List U64) (i : ℕ) (x : U64) (h : i < l.length) (p : ℕ) :
    bit (l.set i x) p = if p / 64 = i then x.val.testBit (p % 64) else bit l p := by
  rw [bit_eq, bit_eq]
  split
  · rename_i e; rw [e]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self h]
  · rename_i e; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]
theorem Take.whole_words (b : Slice U8) (out : alloc.vec.Vec U64) (m : Usize) {n : ℕ} (hm : 8 * m.val ≤ b.val.length) (hn : m.val ≤ n)
    (h : Filled b n 0 out) : wire.take_bits_loop0 ⟨0#usize, m⟩ b out ⦃ Filled b n (8 * m.val) ⦄ := by
  unfold wire.take_bits_loop0
  refine index_loop _ (fun i v => Filled b n (8 * i) v) _ _ _ _ (by simp) h ?_ ?_
  · rintro i it it' v hi e ⟨h1, h2⟩
    simp only [wire.take_bits_loop0.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨old, back, hold, hb⟩
    refine ⟨_, rfl, by simp [hb, h1], fun p => ?_⟩
    rw [hb, alloc.vec.Vec.set_val_eq, bit_set _ _ _ (by omega), h2, hx, number_take, number_drop, show 256 = 2 ^ 8 by norm_num, ← pow_mul, ← pow_mul,
      Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    split
    · rw [show p % 64 + 8 * (8 * i.val) = p by omega]; congr 1; simp; omega
    · congr 1; simp; omega
  · intro it it' v e h
    simp only [wire.take_bits_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, h⟩
omit W in
theorem Take.last_bytes (b : Slice U8) (out : alloc.vec.Vec U64) (a : Usize) {n : ℕ} (ha : a.val ≤ b.val.length) (hn : b.val.length ≤ 8 * n)
    (h : Filled b n a.val out) : wire.take_bits_loop1 ⟨a, b.len⟩ b out ⦃ Filled b n b.val.length ⦄ := by
  unfold wire.take_bits_loop1
  refine index_loop _ (fun i v => Filled b n i v) _ _ _ _ (by simpa using ha) h ?_ ?_
  · rintro i it it' v hi e ⟨h1, h2⟩
    have hi : i.val < b.val.length := by simpa using hi
    simp only [wire.take_bits_loop1.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    step as ⟨y1, hy1⟩
    step as ⟨r, hr⟩
    step as ⟨sh, hsh⟩
    step as ⟨y2, hy2⟩
    step as ⟨j, hj⟩
    step as ⟨x, back, hx, hb⟩
    step as ⟨x1, hx1⟩
    refine ⟨_, rfl, by simp [hb, h1], fun p => ?_⟩
    have e1 : y1.val = y.val := by rw [hy1]; simp
    rw [hb, alloc.vec.Vec.set_val_eq, bit_set _ _ _ (by omega)]
    split
    · rename_i c
      have old := h2 p
      rw [bit_eq, c, getElem!_pos _ _ (by omega), ← hx] at old
      rw [hx1, UScalar.val_or, Nat.testBit_or, old, hy2, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits], Nat.testBit_mod_two_pow,
        Nat.testBit_shiftLeft, e1, hy, byte_digit, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
      by_cases c1 : p < 8 * i.val
      · simp [c1, show p < 8 * (i.val + 1) by omega, show ¬ p % 64 ≥ sh.val by omega]
      · by_cases c2 : p < 8 * (i.val + 1)
        · simp [c1, c2, show p % 64 ≥ sh.val by omega, show p % 64 - sh.val < 8 by omega, show p % 64 < 64 by omega,
            show p % 64 - sh.val + 8 * i.val = p by omega]
        · simp [c1, c2, show ¬ p % 64 - sh.val < 8 by omega]
    · rw [h2]; congr 1; simp; omega
  · intro it it' v e h
    simp only [wire.take_bits_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, by simpa using h⟩
theorem Take.fill_spec (b : Slice U8) (bits : Usize) (held : U64) (hv a : Usize) (k : ℕ) (hb : bits.val ≤ 32) (hh : hv.val < 8)
    (e : 8 * a.val = k + hv.val) (hk : k + bits.val ≤ 8 * b.val.length)
    (h : held.val = number (bytes b.val) / 2 ^ k % 2 ^ hv.val) :
    wire.take_values_loop0_loop0 b bits held hv a ⦃ held' hv' a' => bits.val ≤ hv'.val ∧ hv'.val < bits.val + 8 ∧
      8 * a'.val = k + hv'.val ∧ held'.val = number (bytes b.val) / 2 ^ k % 2 ^ hv'.val ⦄ := by
  unfold wire.take_values_loop0_loop0
  apply loop.spec_decr_nat (fun s => bits.val - s.2.1.val) (fun s => s.2.1.val < bits.val + 8 ∧ 8 * s.2.2.val = k + s.2.1.val ∧
    s.1.val = number (bytes b.val) / 2 ^ k % 2 ^ s.2.1.val)
  · rintro ⟨x, u, c⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold wire.take_values_loop0_loop0.body
    have := usize_max W
    have := b.property
    split
    · have hu : u.val < bits.val := by scalar_tac
      step as ⟨y, hy⟩
      step as ⟨y1, hy1⟩
      step as ⟨y2, hy2⟩
      step as ⟨x1, hx1⟩
      step as ⟨c1, hc1⟩
      step as ⟨u1, hu1⟩
      refine ⟨by omega, by omega, ?_, by omega⟩
      have hy8 : y.val < 2 ^ 8 := y.hBounds
      have e1 : y1.val = y.val := by rw [hy1]; simp
      have p : 2 ^ u.val ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have e2 : y2.val = y.val * 2 ^ u.val := by
        rw [hy2, e1, Nat.shiftLeft_eq]
        exact Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits]; show _ < 2 ^ 64; nlinarith)
      rw [hx1, Scalar.or_high (k := u.val) (by rw [h3]; exact Nat.mod_lt _ (by positivity)) e2, hu1, pow_add, Nat.mod_mul, h3, hy,
        byte_digit, h2, pow_add, ← Nat.div_div_eq_div_mul, mul_comm]
    · step*
  · exact ⟨by dsimp only; omega, e, h⟩
theorem Take.values_loop (b : Slice U8) (count bits : Usize) (out : alloc.vec.Vec U32) (hb : bits.val ≤ 32) (ho : out.val = [])
    (hl : b.val.length = (count.val * bits.val + 7) / 8) :
    wire.take_values_loop0 ⟨0#usize, count⟩ b bits out 0#u64 0#usize 0#usize ⦃ v held =>
      nats v.val = split bits.val count.val (number (bytes b.val)) ∧ held.val = number (bytes b.val) / 2 ^ (bits.val * count.val) ⦄ := by
  unfold wire.take_values_loop0
  refine index_loop _ (fun i (s : alloc.vec.Vec U32 × U64 × Usize × Usize) => nats s.1.val = split bits.val i (number (bytes b.val)) ∧
    s.2.2.1.val < 8 ∧ 8 * s.2.2.2.val = bits.val * i + s.2.2.1.val ∧
    s.2.1.val = number (bytes b.val) / 2 ^ (bits.val * i) % 2 ^ s.2.2.1.val) _ _ _ _ (by simp) (by simp [ho, split, nats, Nat.mod_one]) ?_ ?_
  · rintro i it it' ⟨v, x, u, c⟩ hi e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    simp only [wire.take_values_loop0.body, e, bind_tc_ok]
    have hk : bits.val * i.val + bits.val ≤ count.val * bits.val := by nlinarith
    step with fill_spec W b bits x u c (bits.val * i.val) hb h2 h3 (by omega) h4 as ⟨x1, u1, c1, f1, f2, f3, f4⟩
    have hlen : v.val.length = i.val := by simpa [split] using congrArg List.length h1
    have : count.val ≤ Usize.max := by scalar_tac
    have p : 2 ^ bits.val ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) hb
    have p0 : 0 < 2 ^ bits.val := by positivity
    step as ⟨t, ht⟩
    have ht : t.val = 2 ^ bits.val := by
      rw [ht, Nat.shiftLeft_eq, one_mul]
      exact Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits]; show _ < 2 ^ 64; omega)
    step as ⟨m, hm⟩
    step as ⟨y, hy⟩
    step as ⟨y1, hy1⟩
    step as ⟨v1, hv1⟩
    step as ⟨x2, hx2⟩
    step as ⟨u2, hu2⟩
    obtain ⟨d, hd⟩ : ∃ d, u1.val = bits.val + d := ⟨u1.val - bits.val, by omega⟩
    have ey : y.val = number (bytes b.val) / 2 ^ (bits.val * i.val) % 2 ^ bits.val := by
      rw [hy, Scalar.and_low (k := bits.val) (by omega), f4, hd, pow_add, Nat.mod_mul_right_mod]
    have ey1 : y1.val = y.val := by
      have : y.val < 2 ^ 32 := by rw [ey]; exact (Nat.mod_lt _ p0).trans_le p
      rw [hy1]; scalar_tac
    refine ⟨_, rfl, ?_, by dsimp only; omega, by dsimp only; rw [mul_add]; omega, ?_⟩
    · rw [hv1, nats_append, h1, split, split, List.range_succ, List.map_append]
      simp [nats, ey1, ey]
    · dsimp only
      rw [hx2, f4, hd, Nat.shiftRight_eq_div_pow, pow_add, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← pow_add, mul_add, mul_one,
        show u2.val = d by omega]
  · rintro it it' ⟨v, x, u, c⟩ e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    simp only [wire.take_values_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, ?_⟩
    show x.val = _
    rw [h4]
    refine Nat.mod_eq_of_lt ?_
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    have := number_lt' b.val
    rwa [show 8 * b.val.length = u.val + bits.val * count.val by rw [mul_comm count.val] at hl; omega] at this

omit W in
theorem Take.refuse {α β : Type} {rel : α → β → Prop} {o : Option β} (h : o = none) :
    Matches rel (.Err Abort.Malformed) (orElse .Malformed o) := by subst h; rfl
omit W in
theorem Take.accept {α β : Type} {rel : α → β → Prop} {o : Option β} {a b} (h : o = some b) (r : rel a b) :
    Matches rel (.Ok a) (orElse .Malformed o) := by subst h; exact r
omit W in
theorem Take.cases {α β : Type} {rel : α → β → Prop} {o : Option β} {r} (h : Matches rel r (orElse .Malformed o)) :
    (r = .Err .Malformed ∧ o = none) ∨ ∃ a b, r = .Ok a ∧ o = some b ∧ rel a b := by
  cases r <;> cases o
  · exact h.elim
  · exact .inr ⟨_, _, rfl, rfl, h⟩
  · exact .inl ⟨congrArg _ h, rfl⟩
  · exact h.elim
omit W in
theorem Take.passed_on (T : Type) (e : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    (core.convert.FromSame Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem Take.fill_words (b : Slice U8) (out : alloc.vec.Vec U64) (n m : Usize) (ho : out.val = List.replicate n.val 0#u64)
    (hm : m.val = b.val.length / 8) (hn : b.val.length ≤ 8 * n.val) :
    (do
      let out1 ← wire.take_bits_loop0 ⟨0#usize, m⟩ b out
      let i6 ← b.len / 8#usize
      let i7 ← 8#usize * i6
      let out2 ← wire.take_bits_loop1 ⟨i7, b.len⟩ b out1
      ok (core.result.Result.Ok out2 : core.result.Result _ Abort)) ⦃ r => ∃ v, r = .Ok v ∧ v.val.length = n.val ∧ wide v.val = number (bytes b.val) ⦄ := by
  have h0 : Filled b n.val 0 out := ⟨by simp [ho], fun p => by
    rw [bit_eq, ho]; by_cases c : p / 64 < n.val <;> simp [c]⟩
  have := b.property
  step with whole_words W b out m (by omega) (by omega) h0 as ⟨v, hv⟩
  step as ⟨j, hj⟩
  step as ⟨a, ha⟩
  have hj : j.val = b.val.length / 8 := by simpa using hj
  step with last_bytes b v a (n := n.val) (by omega) hn (by rwa [ha, hj, ← hm]) as ⟨w, hw⟩
  refine ⟨w, rfl, hw.1, Nat.eq_of_testBit_eq fun p => (hw.2 p).trans ?_⟩
  by_cases c : p < 8 * b.val.length
  · simp [c]
  · rw [Nat.testBit_lt_two_pow ((number_lt' b.val).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp
@[step] theorem take_bits_spec (b : Slice U8) (count : Usize) (h : count.val < 2 ^ 56) :
    wire.take_bits b count ⦃ r => Matches (HoldBits count.val) r (orElse .Malformed (unpackBits count.val (bytes b.val))) ⦄ := by
  unfold wire.take_bits
  step as ⟨n, hn⟩
  have hN := number_lt' b.val
  split
  · exact (spec_ok _).2 (refuse (if_neg fun c => by have := c.1; simp only [bytes_length] at this; scalar_tac))
  · have hl : b.val.length = (count.val + 7) / 8 := by scalar_tac
    have fin : ∀ (n : Usize) r, n.val = (count.val + 64 - 1) / 64 → number (bytes b.val) < 2 ^ count.val →
        (∃ v, r = .Ok v ∧ v.val.length = n.val ∧ wide v.val = number (bytes b.val)) →
        Matches (HoldBits count.val) r (orElse .Malformed (unpackBits count.val (bytes b.val))) := by
      rintro n r hn hc ⟨v, rfl, h1, h2⟩
      exact accept (if_pos ⟨by simpa using hl, hc⟩) ⟨by omega, h2⟩
    step as ⟨c, hc⟩
    split
    · have c8 : count.val % 8 = 0 := by rwa [← hc]
      step as ⟨k, hk⟩
      step as ⟨out, ho⟩
      step as ⟨m, hm⟩
      refine spec_mono (fill_words W b out k m ho (by simpa using hm) (by omega)) fun r => fin k r hk ?_
      rwa [show 8 * b.val.length = count.val by omega] at hN
    · have c8 : ¬ count.val % 8 = 0 := by rwa [← hc]
      step as ⟨j, hj⟩
      step as ⟨y, hy⟩
      step as ⟨t, ht⟩
      step as ⟨z, hz⟩
      have ez : z.val = number (bytes b.val) / 2 ^ count.val := by
        rw [hz, hy, byte_digit, Nat.mod_eq_of_lt, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add,
          show 8 * j.val + t.val = count.val by omega]
        rwa [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show 8 + 8 * j.val = 8 * b.val.length by omega]
      have iz : z.val = 0 ↔ number (bytes b.val) < 2 ^ count.val := by rw [ez, Nat.div_eq_zero_iff]; simp
      split
      · exact (spec_ok _).2 (refuse (if_neg fun c => by have := iz.2 c.2; scalar_tac))
      · step as ⟨k, hk⟩
        step as ⟨out, ho⟩
        step as ⟨m, hm⟩
        exact spec_mono (fill_words W b out k m ho (by simpa using hm) (by omega)) fun r => fin k r hk (iz.1 (by scalar_tac))
@[step] theorem take_values_spec (b : Slice U8) (count bits : Usize) (h : count.val < 2 ^ 56) (hb : bits.val ≤ 32) :
    wire.take_values b count bits ⦃ r => Matches Hold r (orElse .Malformed (unpack bits.val count.val (bytes b.val))) ⦄ := by
  unfold wire.take_values
  step as ⟨n, hn⟩
  split
  · exact (spec_ok _).2 (refuse (if_neg fun c => by have := c.1; simp only [bytes_length] at this; scalar_tac))
  · have hl : b.val.length = (count.val * bits.val + 7) / 8 := by rw [← hn]; scalar_tac
    step with values_loop W b count bits (alloc.vec.Vec.with_capacity U32 count) hb rfl hl as ⟨v, x, hv, hx⟩
    have iz : x.val = 0 ↔ number (bytes b.val) < 2 ^ (bits.val * count.val) := by rw [hx, Nat.div_eq_zero_iff]; simp
    split
    · exact (spec_ok _).2 (refuse (if_neg fun c => by have := iz.2 c.2; scalar_tac))
    · exact (spec_ok _).2 (accept (if_pos ⟨by simpa using hl, iz.1 (by scalar_tac)⟩) hv)
omit W in
theorem Take.unpack_length {w n b l} (h : unpack w n b = some l) : l.length = n := by
  unfold unpack at h
  split at h
  · cases h; simp [split]
  · cases h
omit W in
theorem Take.unpackQ_length {n b l} (h : unpackQ n b = some l) : l.length = n :=
  unpack_length (Option.filter_eq_some_iff.1 h).1
omit W in
theorem Take.over_loop (v : alloc.vec.Vec U32) (n : Usize) (h : v.val.length = n.val) :
    wire.take_residues_loop ⟨0#usize, n⟩ v false ⦃ r => (r = false ↔ ∀ x ∈ nats v.val, x < q) ⦄ := by
  unfold wire.take_residues_loop
  refine index_loop _ (fun i r => r = false ↔ ∀ x ∈ (nats v.val).take i, x < q) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e hr
    simp only [wire.take_residues_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    refine ⟨_, rfl, ?_⟩
    have hq : mldsa.ring.Q.val = q := by simp [mldsa.ring.Q]
    rw [List.take_succ_eq_append_getElem (by simp; omega), List.forall_mem_append, ← hr, Bool.or_eq_false_iff]
    simp [nats, ← hx, ← hq]
  · intro it it' r e hr
    simp only [wire.take_residues_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp; omega)] at hr⟩
@[step] theorem take_residues_spec (b : Slice U8) (count : Usize) (h : count.val < 2 ^ 56) :
    wire.take_residues b count ⦃ r => Matches Hold r (orElse .Malformed (unpackQ count.val (bytes b.val))) ⦄ := by
  unfold wire.take_residues
  step as ⟨r, hr⟩
  have hr : Matches Hold r (orElse .Malformed (unpack 23 count.val (bytes b.val))) := hr
  rcases Take.cases hr with ⟨rfl, e⟩ | ⟨v, l, rfl, e, hv⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, passed_on]
    refine (spec_ok _).2 (refuse ?_)
    rw [unpackQ, e]; rfl
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    have hv : nats v.val = l := hv
    step with over_loop v count (by rw [← unpack_length e, ← hv, nats_length]) as ⟨o, ho⟩
    rw [hv] at ho
    split
    · refine (spec_ok _).2 (refuse ?_)
      rw [unpackQ, e, Option.filter_some, if_neg]
      intro c
      have := ho.2 (by simpa using c)
      simp_all
    · refine (spec_ok _).2 (accept ?_ hv)
      rw [unpackQ, e, Option.filter_some, if_pos]
      simp_all
@[step] theorem take_f_spec (b : Slice U8) :
    wire.take_f b ⦃ r => Matches (fun a l => nats a.val = l) r (orElse .Malformed (unpackQ 11 (bytes b.val))) ⦄ := by
  unfold wire.take_f
  have hd : fq.DEGREE.val = 11 := by simp [fq.DEGREE]
  step as ⟨r, hr⟩
  rw [hd] at hr
  rcases Take.cases hr with ⟨rfl, e⟩ | ⟨v, l, rfl, e, hv⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, passed_on]
    exact (spec_ok _).2 (refuse e)
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    have hv : nats v.val = l := hv
    have hl : v.val.length = 11 := by rw [← unpackQ_length e, ← hv, nats_length]
    step as ⟨s, back, hs, hb⟩
    have : s.length = v.deref.length := by simp [Slice.length, hs, hl]
    step as ⟨s2, h2⟩
    refine accept e ?_
    rw [hb, h2, Array.from_slice_val _ _ (by simpa using hl), deref_val, hv]
theorem Take.ring_loop (b : Slice U8) (count : Usize) (out : alloc.vec.Vec U32) (h : count.val < 2 ^ 56) (ho : out.val = [])
    (hl : b.val.length = 32 * count.val) : wire.take_ring_loop ⟨0#usize, count⟩ b out ⦃ r => Matches Hold r (orElse .Malformed
      (((List.range count.val).mapM fun i => unpackQ 11 (((bytes b.val).drop (32 * i)).take 32)).map List.flatten)) ⦄ := by
  unfold wire.take_ring_loop
  have := usize_max W
  have hd : fq.DEGREE.val = 11 := by simp [fq.DEGREE]
  refine span_loop stepsSize _ (fun i v => v.val.length = 11 * i ∧ ∃ ls,
    ((List.range i).mapM fun i => unpackQ 11 (((bytes b.val).drop (32 * i)).take 32)) = some ls ∧ nats v.val = ls.flatten) _ _ _ _
    ⟨by simp [ho], [], rfl, by simp [ho, nats]⟩ ?_ ?_
  · rintro i it it' v - hi e ⟨h1, ls, h2, h3⟩
    simp only [wire.take_ring_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨i1, hi1⟩
    step as ⟨z, hz⟩
    step as ⟨s, hs⟩
    step as ⟨r, hr⟩
    rw [hd, hs, List.slice, bytes_take, bytes_drop, ha, show z.val - 32 * i.val = 32 by omega] at hr
    rcases Take.cases hr with ⟨rfl, e⟩ | ⟨w, l, rfl, e, hw⟩
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, passed_on]
      refine (spec_ok _).2 (.inr ⟨_, rfl, refuse ?_⟩)
      rw [mapM_none _ _ (List.mem_range.2 hi) e]; rfl
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      have hw : nats w.val = l := hw
      have hwl : w.val.length = 11 := by rw [← unpackQ_length e, ← hw, nats_length]
      step with extend_spec' core.clone.CloneU32 (fun _ => rfl) v (alloc.vec.Vec.deref w) (by rw [deref_val]; omega) as ⟨v1, hv1⟩
      refine .inl ⟨_, rfl, by rw [hv1, List.length_append, deref_val]; omega, ls ++ [l], ?_, ?_⟩
      · rw [List.range_succ, List.mapM_append, h2]; simp [e]
      · rw [hv1, nats_append, deref_val, h3, hw]; simp
  · rintro it it' v e ⟨-, ls, h2, h3⟩
    simp only [wire.take_ring_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, accept (b := ls.flatten) ?_ h3⟩
    rw [show max (0#usize).val count.val = count.val by simp] at h2
    rw [h2]; rfl
@[step] theorem take_ring_spec (b : Slice U8) (whole : Bool) (count : Usize) (h : count.val < 2 ^ 56) :
    wire.take_ring b whole count ⦃ r => Matches Hold r (orElse .Malformed (unpackRing whole count.val (bytes b.val))) ⦄ := by
  unfold wire.take_ring unpackRing
  have := usize_max W
  have hd : fq.DEGREE.val = 11 := by simp [fq.DEGREE]
  split
  · step as ⟨n, hn⟩
    split
    · exact (spec_ok _).2 (refuse (if_neg fun c => by simp only [bytes_length] at c; scalar_tac))
    · have hl : b.val.length = 32 * count.val := by scalar_tac
      step as ⟨m, hm⟩
      rw [if_pos (by simpa using hl)]
      exact ring_loop W b count _ h rfl hl
  · exact take_residues_spec W b count h
omit W
theorem takes : Takes := fun W b count bits whole h =>
  ⟨take_bits_spec W b count h, fun hb => ⟨bytes_spec W count bits h hb, take_values_spec W b count bits h hb⟩,
    take_residues_spec W b count h, take_f_spec W b, take_ring_spec W b whole count h⟩

end Refine.SeedEngine.Proof
