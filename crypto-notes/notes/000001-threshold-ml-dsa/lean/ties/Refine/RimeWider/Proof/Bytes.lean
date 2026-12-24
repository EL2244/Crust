import Refine.RimeWider.Proof.Rows
import Refine.AllLive.Proof.Pack
import Refine.AllLive.Proof.Wipe
import Refine.AllLive.Proof.Party.Mask
/-! # Holders of secrets, the reader, packed vectors and masks -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)

@[step] theorem wiped_new_spec {T : Type} (inst : zeroize.Zeroize T) (x : T) : wipe.Wiped.new inst x ⦃ r => r = x ⦄ := by
  simp [wipe.Wiped.new]
@[step] theorem cut_spec (N : Usize) (b : Slice U8) (a : Usize) (h : a.val + N.val ≤ b.val.length) :
    wipe.cut N b a ⦃ r => r.val = part b.val a.val N.val ⦄ :=
  spec_mono (AllLive.Tie.cut_spec N b a h) fun _ k => k.1
@[step] theorem xor_spec (out x : Slice U8) (h : out.val.length ≤ x.val.length) :
    wipe.xor out x ⦃ r => r.val.length = out.val.length ∧ bytes r.val = Rime.xorBytes (bytes out.val) (bytes x.val) ⦄ := by
  refine spec_mono (AllLive.Tie.xor_spec out x h) fun r ⟨hl, k⟩ => ⟨hl, ?_⟩
  refine List.ext_getElem (by simp [Rime.xorBytes, hl, h]) fun j h1 h2 => Fin.ext ?_
  have hj : j < out.val.length := by simpa [hl] using h1
  have e := congrArg (fun f => (f 0).val) (k j 1 (by omega))
  simp only [Rime.xor, AllLive.Tie.part_apply, Fin.val_zero, add_zero] at e
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ (by simpa using hj),
    List.getD_eq_getElem _ _ (by simp; omega)] at e
  rw [e]
  simp only [Rime.xorBytes, List.getElem_zipWith, Fin.val_ofNat]
  exact (Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) (Fin.isLt _) (Fin.isLt _))).symm
@[step] theorem same_spec (a b : Slice U8) : wipe.same a b ⦃ r => r = true ↔ a.val = b.val ⦄ := by
  unfold wipe.same
  dsimp only
  split
  · rename_i c
    refine (spec_ok _).2 ⟨fun k => absurd k (by simp), fun k => ?_⟩
    have : a.val.length = b.val.length := by rw [k]
    scalar_tac
  · have h : a.val.length = b.val.length := by scalar_tac
    exact AllLive.Tie.same_spec a b h

@[step] theorem reader_new_spec (e : Abort) : pack.Reader.new e ⦃ r => r.at.val = 0 ∧ r.refusal = e ⦄ := by
  simp [pack.Reader.new]
@[step] theorem reader_take_spec (r : pack.Reader) (b : Slice U8) (n : Usize) (h : r.at.val ≤ b.val.length) :
    pack.Reader.take r b n ⦃ y r' => r'.refusal = r.refusal ∧ if r.at.val + n.val ≤ b.val.length then
      r'.at.val = r.at.val + n.val ∧ ∃ s, y = .Ok s ∧ s.val = part b.val r.at.val n.val else y = .Err r.refusal ⦄ := by
  unfold pack.Reader.take
  step as ⟨i, hi⟩
  split
  · exact (spec_ok _).2 ⟨rfl, show ite _ _ _ by rw [if_neg (by scalar_tac)]⟩
  · step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    step as ⟨s, hs, hs'⟩
    rw [if_pos (by scalar_tac)]
    exact ⟨hj, s, rfl, by rw [hs, hk, hj, List.slice]; simp [part]⟩
@[step] theorem reader_done_spec (r : pack.Reader) (b : Slice U8) :
    pack.Reader.done r b ⦃ y => y = if r.at.val = b.val.length then .Ok () else .Err r.refusal ⦄ := by
  unfold pack.Reader.done
  dsimp only
  split
  · exact (spec_ok _).2 (by rw [if_pos (by scalar_tac)])
  · exact (spec_ok _).2 (by rw [if_neg (by scalar_tac)])
theorem packed_eq : packed = AllLive.Tie.packed := rfl
@[step] theorem take_spec (b : Slice U8) (bits : U32) (count : Usize) (h1 : 1 ≤ bits.val) (h32 : bits.val ≤ 32)
    (hb : 32 * bits.val * count.val ≤ b.val.length) :
    pack.take b bits count ⦃ v => v.val.length = count.val ∧ AllUnder (2 ^ bits.val) v.val count.val ∧
      ∀ p < count.val * 256, word v.val p = unpackAt (bytes b.val) 0 bits.val p ⦄ :=
  AllLive.Tie.take_spec b bits count h1 h32 hb
@[step] theorem put_spec (v : Slice Poly) (bits : U32) (out : Slice U8) (a : Usize) (h1 : 1 ≤ bits.val) (h32 : bits.val ≤ 32)
    (hv : AllUnder (2 ^ bits.val) v.val v.val.length) (ho : a.val + 32 * bits.val * v.val.length ≤ out.val.length) :
    pack.put v bits out a ⦃ r => Written r.val out.val a.val (packed bits.val v.val.length (word v.val)) ⦄ :=
  AllLive.Tie.put_spec v bits out a h1 h32 hv ho
@[step] theorem below_q_spec (v : Slice Poly) : pack.below_q v ⦃ r => r = true ↔ AllRed v.val v.val.length ⦄ :=
  AllLive.Tie.below_q_spec v
theorem put_bits_spec (bits : Slice U8) (f : ℕ → Bool) (h : ∀ k < bits.val.length, (bits.val[k]!).val = (f k).toNat) :
    pack.put_bits bits ⦃ v => bytes v.val = bitBytes bits.val.length f ⦄ :=
  spec_mono (AllLive.Tie.put_bits_spec bits) fun _ k => k _ _ ⟨rfl, fun j => h j.val j.isLt⟩
theorem take_bits_spec (b : Slice U8) (count : Usize) (_h : count.val < 2 ^ 16) : pack.take_bits b count ⦃ o =>
    (o.isSome ↔ ∃ f, bytes b.val = bitBytes count.val f) ∧ ∀ v ∈ o, v.val.length = count.val ∧
      ∀ k < count.val, (v.val[k]!).val = (((bytes b.val).getD (k / 8) 0).val.testBit (k % 8)).toNat ⦄ := by
  refine spec_mono (AllLive.Tie.take_bits_spec b count) fun o k => ?_
  have k := k _ rfl
  cases o with
  | none => exact ⟨⟨fun c => absurd c (by simp), fun ⟨f, hf⟩ => (k ⟨_, hf⟩).elim⟩, fun _ c => absurd c (by simp)⟩
  | some v =>
    refine ⟨⟨fun _ => ⟨fun j => ((bytes b.val).getD (j / 8) 0).val.testBit (j % 8), k.2⟩, fun _ => rfl⟩, fun w c => ?_⟩
    cases c
    exact ⟨k.1.1, fun j hj => k.1.2 ⟨j, hj⟩⟩
/-- The words of a reduced vector are the entries of the vector that it holds. -/
theorem entry_fqs {n : ℕ} {v : List Poly} (h : AllRed v n) {p : ℕ} (hp : p < n * 256) : entry (fqs n v) p = word v p := by
  rw [entry, dif_pos hp]
  exact ZMod.val_cast_of_lt (AllLive.Tie.word_lt h hp)
namespace Ports
theorem number_getD (b : Bytes) (a : ℕ) : ∀ n, number (part b a n) = ∑ i ∈ Finset.range n, (b.getD (a + i) 0).val * 256 ^ i := by
  intro n
  induction n generalizing a with
  | zero => simp [part, number]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    by_cases h : a < b.length
    · have e : part b a (n + 1) = b[a] :: part b (a + 1) n := by
        simp only [part]; rw [List.drop_eq_getElem_cons h, List.take_succ_cons]
      rw [e, number_cons, ih, Finset.mul_sum, add_zero, List.getD_eq_getElem _ _ h, pow_zero, mul_one, add_comm]
      refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
      rw [show a + 1 + i = a + (i + 1) by omega, pow_succ]; ring
    · have z (i : ℕ) : b.getD (a + i) 0 = 0 := List.getD_eq_default _ _ (by omega)
      simp only [z]
      simp [part, List.drop_eq_nil_of_le (not_lt.1 h), number]
theorem num_ten (b : Bytes) (a : ℕ) : num b a 10 = AllLive.Tie.five b a + 2 ^ 40 * AllLive.Tie.five b (a + 5) := by
  simp only [num, number_getD, Finset.sum_range_succ, Finset.sum_range_zero, AllLive.Tie.five, Nat.add_assoc, Nat.add_zero,
    Nat.reduceAdd]
  omega
theorem high_value : party.HIGH ⦃ v => v.val = 2 ^ 40 % q ⦄ := by
  unfold party.HIGH
  step as ⟨a, ha, _⟩
  refine spec_mono (U64.rem_spec a (by decide)) fun v hv => ?_
  rw [hv, ha]; simp [U64.size, U64.numBits, q]
theorem half_spec (b : Slice U8) (a : Usize) (h : a.val + 5 ≤ b.val.length) :
    party.half b a ⦃ v => v.val = AllLive.Tie.five (bytes b.val) a.val ⦄ := AllLive.Tie.half_spec b a h
end Ports
open Ports
open AllLive.Tie (five five_lt word_lt word_set allRed_of slice_index) in
theorem add_mask_spec {n : ℕ} (b : Slice U8) (up : Bool) (z : Slice Poly) (hn : n ≤ 6) (hb : 2560 * n ≤ b.val.length)
    (hl : z.val.length = n) (hz : AllRed z.val n) : party.add_mask b up z ⦃ y => y.val.length = n ∧ AllRed y.val n ∧
      fqs n y.val = fqs n z.val + (if up then 1 else -1 : ℤ) • tens n (bytes b.val) 0 ⦄ := by
  have big := usize_big
  unfold party.add_mask party.add_mask_loop
  refine spec_bind (Usize.mul_spec (by simp [hl]; omega)) fun N hN => ?_
  have hN : N.val = 256 * n := by rw [hN]; simp [hl]
  refine index_loop _ (fun k (s : Slice Poly) => s.val.length = n ∧ (∀ p < 256 * n, word s.val p < q) ∧ ∀ p < 256 * n,
    (word s.val p : Fq) = word z.val p + if p < k then (if up then (num (bytes b.val) (10 * p) 10 : Fq) else
      -(num (bytes b.val) (10 * p) 10 : Fq)) else 0) _ _ _ _ (by simp) ⟨hl, fun p hp => word_lt hz (by omega), by simp⟩ ?_ ?_
  · rintro i it it' s hi e ⟨l, red, val⟩
    unfold party.add_mask_loop.body
    simp only [e, bind_tc_ok, Std.lift]
    step as ⟨a, ha⟩
    step as ⟨a', ha'⟩
    refine spec_bind (half_spec b a' (by omega)) fun hi5 e5 => ?_
    have u5 := five_lt (bytes b.val) a'.val
    refine spec_bind (Refine.Mldsa.reduce_spec hi5 (by omega)) fun top et => ?_
    step as ⟨c, hc⟩
    refine spec_bind (half_spec b c (by omega)) fun lo e0 => spec_bind high_value fun w hw => ?_
    have u0 := five_lt (bytes b.val) c.val
    have tq : top.val < q := et ▸ Nat.mod_lt _ (by decide)
    have wq : w.val < q := hw ▸ Nat.mod_lt _ (by decide)
    have pr : top.val * w.val < q * q := Nat.mul_lt_mul'' tq wq
    have q23 : q * q < 2 ^ 46 := by decide
    have es : (core.num.U64.wrapping_add lo (core.num.U64.wrapping_mul (core.convert.num.FromU64U32.from top) w)).val =
        lo.val + top.val * w.val := by
      have : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
      simp only [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, UScalar.size_UScalarTyU64, this,
        show (core.convert.num.FromU64U32.from top).val = top.val by simp]
      omega
    refine spec_bind (Refine.Mldsa.reduce_spec _ (by rw [es]; omega)) fun m hm => ?_
    have mq : m.val < q := hm ▸ Nat.mod_lt _ (by decide)
    have em : (m.val : Fq) = (num (bytes b.val) (10 * i.val) 10 : ℕ) := by
      rw [hm, es, num_ten, e0, et, e5, hw, ha', ha, hc]
      push_cast [ZMod.natCast_mod]; ring
    step as ⟨d, hd⟩
    step as ⟨t, ht⟩
    refine spec_bind (slice_index s d (by omega)) fun row er =>
      spec_bind (Refine.Mldsa.read_spec row t (by show _ < 256; omega)) fun x ex => ?_
    have ex : x.val = word s.val i.val := by rw [ex, er, hd, ht]; rfl
    have xq : x.val < q := ex ▸ red _ (by omega)
    have next : (if up = true then mldsa.ring.add x m else mldsa.ring.sub x m) ⦃ y => y.val < q ∧
        (y.val : Fq) = x.val + if up = true then (m.val : Fq) else -(m.val : Fq) ⦄ := by
      split
      · exact Refine.Mldsa.add_spec x m xq mq
      · exact spec_mono (Refine.Mldsa.sub_spec x m xq mq) fun y h => ⟨h.1, h.2.trans (sub_eq_add_neg _ _)⟩
    refine spec_bind next fun y ⟨yq, ey⟩ => ?_
    step as ⟨d', hd'⟩
    step as ⟨t', ht'⟩
    step as ⟨row', back, er', eb⟩
    step as ⟨new, en⟩
    have ws (p : ℕ) : word (back new).val p = if p = i.val then y.val else word s.val p := by
      rw [eb, en, er', Slice.set_val_eq, ← getElem!_pos s.val d'.val (by omega), word_set _ _ _ _ (by omega) (by omega),
        show 256 * d'.val + t'.val = i.val by omega]
    refine ⟨_, rfl, by rw [eb]; simp [l], fun p hp => ?_, fun p hp => ?_⟩
    · rw [ws]; split; exacts [yq, red p hp]
    · rw [ws]
      by_cases k : p = i.val
      · rw [if_pos k, ey, ex, val _ (by omega), em, k, if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _), add_zero]
      · rw [if_neg k, val p hp]; simp only [show p < i.val + 1 ↔ p < i.val by omega]
  · rintro it it' s e ⟨l, red, val⟩
    unfold party.add_mask_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, l, allRed_of l.ge red, funext fun p => ?_⟩
    have hp := p.isLt
    have := val p.val (by omega)
    rw [if_pos (by omega)] at this
    refine this.trans ?_
    cases up <;> simp [fqs, tens]
end Refine.RimeWider
