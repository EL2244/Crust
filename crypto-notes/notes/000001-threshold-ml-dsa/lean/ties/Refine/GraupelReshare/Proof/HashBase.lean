import Refine.GraupelReshare.Statement.Hash
import Refine.Graupel.Proof.HashPrf
/-! # Encoded parts, sponges and uniform values, in the second translation -/
noncomputable section
namespace Refine.GraupelReshare.Hash
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Finset Refine.Graupel
open Fips204.Keccak hiding State
open Refine.Mldsa (Took Gives)
open Refine.Mldsa.Encode (Width shift_eq)
open Refine.Graupel.Hash (Stream two start xof hashBytes draw draws width keepBelow Trying trying_next draws_step rd ascii_short)
open ControlFlow
open graupel_reshare_hash

/-! ## Parts -/
theorem width_loop (x : U64) : graupel_reshare_hash.graupel.wire.Parts.part_loop0 x 1#u32 ⦃ n => n.val ≤ 8 ∧ Width x.val n.val ⦄ := by
  unfold graupel_reshare_hash.graupel.wire.Parts.part_loop0
  apply loop.spec_decr_nat (fun n => 8 - n.val) (fun n => 1 ≤ n.val ∧ n.val ≤ 8 ∧ (n.val = 1 ∨ 256 ^ (n.val - 1) ≤ x.val))
  · rintro n ⟨h1, h2, h3⟩
    unfold graupel_reshare_hash.graupel.wire.Parts.part_loop0.body
    have p : 0 < 256 ^ n.val := by positivity
    step*
    · have : i1.val ≠ 0 := by scalar_tac
      rw [i1_post, i_post, shift_eq, Ne, Nat.div_eq_zero_iff_lt p] at this
      exact ⟨by omega, by scalar_tac, .inr (by rw [length1_post, Nat.add_sub_cancel]; omega), by scalar_tac⟩
    · have : i1.val = 0 := by scalar_tac
      rw [i1_post, i_post, shift_eq, Nat.div_eq_zero_iff_lt p] at this
      exact ⟨h2, h1, this, h3⟩
    · exact ⟨h2, h1, by rw [show n.val = 8 by scalar_tac]; scalar_tac, h3⟩
  · simp

theorem digits_loop (z : graupel_reshare_hash.graupel.wire.Parts) (x : U64) (n : U32) (hn : n.val ≤ 8) (hz : z.val.val.length ≤ 2 ^ 30) :
    graupel_reshare_hash.graupel.wire.Parts.part_loop1 ⟨0#u32, n⟩ z x n ⦃ r => bytes r.val.val = bytes z.val.val ++
      (List.range n.val).map fun i => Fin.ofNat 256 (x.val / 256 ^ (n.val - 1 - i)) ⦄ := by
  have := usize_big
  unfold graupel_reshare_hash.graupel.wire.Parts.part_loop1
  refine span_loop steps32 _ (fun k r => bytes r.val.val = bytes z.val.val ++
    (List.range k).map fun i => Fin.ofNat 256 (x.val / 256 ^ (n.val - 1 - i))) _ _ _ _ (by simp) ?_ ?_
  · intro i it it' r _ hi e h
    have hl : r.val.val.length ≤ 2 ^ 30 + 8 := by
      have := congrArg List.length h; simp at this; omega
    simp only [graupel_reshare_hash.graupel.wire.Parts.part_loop1.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨v, ev⟩
    refine .inl ⟨_, rfl, ?_⟩
    rw [ev, bytes_append, h, List.range_succ, List.map_append, List.append_assoc]
    congr 2
    simp only [bytes_cons, bytes_nil, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    apply Fin.ext
    rw [byte_val, e5, ← e1, ← e2, ← shift_eq, ← e3, ← e4]; simp
  · intro it it' r e h
    simp only [graupel_reshare_hash.graupel.wire.Parts.part_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, by simpa using h⟩

/-- The value holds the encoded parts l, in at most 2 ^ 25 bytes times their number. -/
def Holds (p : graupel_reshare_hash.graupel.wire.Parts) (l : List Bytes) : Prop := bytes p.val.val = Graupel.Hash.parts l ∧ p.val.val.length ≤ 2 ^ 25 * l.length
theorem new_spec : graupel_reshare_hash.graupel.wire.Parts.new ⦃ p => Holds p [] ⦄ := by
  unfold graupel_reshare_hash.graupel.wire.Parts.new
  step*
  simp [Holds, Graupel.Hash.parts, *, alloc.vec.Vec.with_capacity]
theorem part_any (p : graupel_reshare_hash.graupel.wire.Parts) (x : Slice U8) {l : List Bytes} (h1 : bytes p.val.val = Graupel.Hash.parts l) (h2 : p.val.val.length ≤ 2 ^ 29)
    {y : Bytes} (hy : bytes x.val = y) (hx : y.length ≤ 2 ^ 24) : graupel_reshare_hash.graupel.wire.Parts.part p x ⦃ q =>
      bytes q.val.val = Graupel.Hash.parts (l ++ [y]) ∧ q.val.val.length ≤ p.val.val.length + 9 + y.length ⦄ := by
  have := usize_big
  subst hy
  rw [bytes_length] at hx
  unfold graupel_reshare_hash.graupel.wire.Parts.part
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
  step as ⟨c, ec⟩
  have hc : c.val = x.val.length := by rw [ec]; simp
  step as ⟨b, eb⟩
  step with width_loop as ⟨n, hn, hw⟩
  step as ⟨d, ed⟩
  step as ⟨v, ev⟩
  step with digits_loop ⟨v⟩ b n hn (by simp [ev]; omega) as ⟨z, hz⟩
  have lz : z.val.val.length = p.val.val.length + 1 + n.val := by
    have := congrArg List.length hz; simp [ev] at this; omega
  step as ⟨w, hw'⟩
  refine ⟨?_, by simp [hw', lz]; omega⟩
  simp only [hw', bytes_append, hz, ev, h1, Graupel.Hash.parts, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, Fips204.Keccak.encodeString, bytes_length, List.append_assoc]
  rw [← hc, ← eb, Refine.Mldsa.Encode.leftEncode_eq hw]
  have : byte d = Fin.ofNat 256 n.val := by apply Fin.ext; rw [byte_val, ed]; simp
  simp only [bytes_cons, bytes_nil, List.cons_append, List.nil_append, this]
theorem part_spec (p : graupel_reshare_hash.graupel.wire.Parts) (x : Slice U8) {l : List Bytes} (h : Holds p l) (hl : l.length ≤ 16) {y : Bytes}
    (hy : bytes x.val = y) (hx : y.length ≤ 2 ^ 24) : graupel_reshare_hash.graupel.wire.Parts.part p x ⦃ q => Holds q (l ++ [y]) ⦄ :=
  spec_mono (part_any p x h.1 (by have := h.2; omega) hy hx) fun q hq => ⟨hq.1, by have := h.2; have := hq.2; simp; omega⟩
theorem with_spec (p : graupel_reshare_hash.graupel.wire.Parts) (x : Slice U8) {l : List Bytes} (h : Holds p l) (hl : l.length ≤ 16) {y : Bytes}
    (hy : bytes x.val = y) (hx : y.length ≤ 2 ^ 24) : graupel_reshare_hash.graupel.wire.Parts.with p x ⦃ q => Holds q (l ++ [y]) ⦄ := by
  unfold graupel_reshare_hash.graupel.wire.Parts.with; exact part_spec p x h hl hy hx
theorem number_spec (x : Usize) (h : x.val < 2 ^ 16) : hash.number x ⦃ a => bytes a.val = two x.val ⦄ := by
  unfold hash.number
  step as ⟨i, ei⟩
  rw [u16_to_le, ei, two]; congr 1; simp; omega
/-! ## Sponges -/
theorem parts_bytes (p : graupel_reshare_hash.graupel.wire.Parts) : graupel_reshare_hash.graupel.wire.Parts.bytes p ⦃ s => s.val = p.val.val ⦄ := by
  unfold graupel_reshare_hash.graupel.wire.Parts.bytes; step*; simp [*, alloc.vec.Vec.deref]
theorem sha3_spec (label : Slice U8) (p : graupel_reshare_hash.graupel.wire.Parts) {l} (s : String) (h : Holds p l) (e : bytes label.val = ascii s)
    (hs : (ascii s).length < 99) : hash.sha3 label p ⦃ d => bytes d.val = sha3 64 (hashBytes (s, l)) ⦄ := by
  unfold hash.sha3
  have := ascii_short e hs
  step as ⟨x, hx⟩
  step as ⟨x1, h1⟩
  step with parts_bytes as ⟨y, hy⟩
  step as ⟨x2, h2⟩
  step as ⟨d, hd⟩
  rw [hd, hy, h.1, e]
  simp only [sha3, Refine.Mldsa.read, Nat.zero_add, sponge_eq_spongeP, hashBytes, Graupel.Hash.parts, List.flatMap_cons, List.nil_append]
theorem cshake_spec (label : Slice U8) (p : graupel_reshare_hash.graupel.wire.Parts) {l} (s : String) (h : Holds p l) (e : bytes label.val = ascii s)
    (hs : 0 < (ascii s).length ∧ (ascii s).length < 99) : hash.cshake label p ⦃ t => Gives t (xof s l) 0 ⦄ := by
  unfold hash.cshake
  have := ascii_short e hs.2
  have hne : label.val ≠ [] := fun c => by rw [← e, c] at hs; simp at hs
  step as ⟨x, hx⟩
  step with parts_bytes as ⟨y, hy⟩
  step as ⟨x2, h2⟩
  step as ⟨d, hd⟩
  rwa [hy, h.1, e, Refine.Mldsa.labelled_eq _ _ (List.ne_nil_of_length_pos hs.1)] at hd
theorem kmac_spec (k label : Slice U8) (p : graupel_reshare_hash.graupel.wire.Parts) {l} (s : String) (key : Key) (hk : Are k.val key) (h : Holds p l)
    (e : bytes label.val = ascii s) (hs : (ascii s).length < 99) :
    hash.kmac k label p ⦃ t => Gives t (kmacXof256 (List.ofFn key) (Graupel.Hash.parts l) (ascii s)) 0 ⦄ := by
  unfold hash.kmac
  have := ascii_short e hs
  have : k.val.length < 2 ^ 61 := by rw [← bytes_length, hk]; simp
  step as ⟨x, hx⟩
  step with parts_bytes as ⟨y, hy⟩
  step as ⟨x2, h2⟩
  step as ⟨d, hd⟩
  rwa [hy, h.1, e, Refine.Mldsa.kmac_eq, hk] at hd
theorem bytes_spec (N : Usize) (t : mldsa.keccak.Stream) {f} (h : Gives t f 0) :
    hash.bytes N t ⦃ a => bytes a.val = List.ofFn (start f N.val) ⦄ := by
  unfold hash.bytes
  step as ⟨s, back, hs, hb⟩
  step as ⟨t', y, hl, hy, _⟩
  have : s.val.length = N.val := by simp [hs]
  rw [hb, Array.from_slice_val _ _ (by omega), hy, this]
  simp only [Refine.Mldsa.read, Nat.zero_add]; rfl

theorem core_sha3_spec (label : Slice U8) (p : graupel_reshare_hash.graupel.wire.Parts) {l} (s : String) (h : bytes p.val.val = Graupel.Hash.parts l) (e : bytes label.val = ascii s)
    (hs : (ascii s).length < 99) : graupel_reshare_hash.graupel.hash.sha3 label p ⦃ d => bytes d.val = sha3 64 (hashBytes (s, l)) ⦄ := by
  unfold graupel_reshare_hash.graupel.hash.sha3
  have := ascii_short e hs
  step as ⟨x, hx⟩
  step as ⟨x1, h1⟩
  step with parts_bytes as ⟨y, hy⟩
  step as ⟨x2, h2⟩
  step as ⟨d, hd⟩
  rw [hd, hy, h, e]
  simp only [sha3, Refine.Mldsa.read, Nat.zero_add, sponge_eq_spongeP, hashBytes, Graupel.Hash.parts, List.flatMap_cons, List.nil_append]
theorem parts_number_spec (p : graupel_reshare_hash.graupel.wire.Parts) (d : Usize) {l : List Bytes} (h : Holds p l) (hl : l.length ≤ 16)
    (hd : d.val < 2 ^ 16) : graupel_reshare_hash.graupel.wire.Parts.number p d ⦃ q => Holds q (l ++ [two d.val]) ⦄ := by
  unfold graupel_reshare_hash.graupel.wire.Parts.number
  step as ⟨i, ei⟩
  step as ⟨y, ey⟩
  step as ⟨s, es⟩
  have e : bytes s.val = two d.val := by
    have : i.val = d.val := by rw [ei]; simp; omega
    rw [es, to_slice_val, ey, two, ← this]; exact toLE_bytes 2 i.bv
  exact part_spec _ _ h hl e (by simp [two])
theorem one_below_spec (t : mldsa.keccak.Stream) (m : U64) {f i} (h : Gives t f i) (hm : 2 ≤ m.val) :
    graupel_reshare_hash.graupel.hash.one_below t m ⦃ v t' => v.val = (draw (width m.val) (keepBelow m.val) f 256 i).1 ∧
      Gives t' f (draw (width m.val) (keepBelow m.val) f 256 i).2 ⦄ := by
  have s1 : (m.val - 1).size ≤ 64 := Nat.size_le.2 (by scalar_tac)
  have s0 : 0 < (m.val - 1).size := Nat.size_pos.2 (by omega)
  unfold graupel_reshare_hash.graupel.hash.one_below
  step with (show _root_.graupel.hash.width m ⦃ r => r.val = (m.val - 1).size ⦄ from width_spec m (by omega)) as ⟨b, hb⟩
  step as ⟨c, hc⟩
  have hc' : c.val = b.val := by rw [hc]; simp
  step as ⟨c1, hc1⟩
  step as ⟨n, hn⟩
  step as ⟨sh, hsh⟩
  step as ⟨mask, hmask⟩
  have em : mask.val = 2 ^ (m.val - 1).size - 1 := by
    rw [hmask, hsh, hb, show U64.rMax = 2 ^ 64 - 1 by simp [U64.rMax]]
    generalize (m.val - 1).size = s at *
    interval_cases s <;> rfl
  have en : n.val = width m.val := by rw [hn, hc1, hc', hb]
  unfold graupel_reshare_hash.graupel.hash.one_below_loop
  have n8 : n.val ≤ 8 := by rw [en, width]; omega
  refine loop.spec_decr_nat (fun x => 256 - x.2.2.2.val + if x.2.2.1 then 0 else 1)
    (fun x => Trying (width m.val) (keepBelow m.val) f i x.1 x.2.1.val x.2.2.1 x.2.2.2.val) _ _ _ ?_
    ⟨by simp, by simp, i, h, by simp⟩
  rintro ⟨s, v, kept, k⟩ hx
  unfold graupel_reshare_hash.graupel.hash.one_below_loop.body
  cases kept
  · simp only [Bool.false_eq_true, if_false, graupel_reshare_hash.graupel.hash.TRIES]
    split
    · rename_i hk
      obtain ⟨-, h0, j, hj, hd⟩ := hx
      step as ⟨y, back, hy, ly, hback⟩
      step as ⟨s', y', ly', hy', hs'⟩
      step as ⟨x, hx⟩
      step as ⟨z, hz⟩
      step as ⟨ok, hok⟩
      have ln : y.val.length = width m.val := en ▸ ly
      rw [ln] at hy' hs' ly'
      have ex : x.val = number (Refine.Mldsa.read f j (width m.val)) := by
        have e1 : bytes (back y').val = bytes y'.val ++ List.replicate (8 - n.val) 0 := by
          rw [hback, List.setSlice!]
          simp only [Array.repeat_val, List.take_zero, List.nil_append, List.length_replicate, Nat.sub_zero, Nat.zero_add,
            List.drop_replicate, bytes_append, ly', ← en]
          rw [List.take_of_length_le (by simp; omega)]
          simp [bytes, byte, Nat.min_eq_left n8]
        rw [← hy', ← number_zeros _ (8 - n.val), ← e1, ← fromLE_toNat]
        show x.bv.toNat = _
        rw [hx]; simp
      have ez : z.val = x.val % 2 ^ (m.val - 1).size := by
        rw [hz, UScalar.val_and, em, Nat.and_two_pow_sub_one_eq_mod]
      have hk' : k.val < 256 := by scalar_tac
      by_cases c : z.val < m.val
      · have : ok = true := by rw [hok]; simpa using c
        subst this
        simp only [if_true, bind_tc_ok]
        step as ⟨k1, e1⟩
        refine ⟨e1 ▸ trying_next hk' hd hs' ?_ (by simp), by simp; omega⟩
        rw [← ex, keepBelow, ← ez, if_pos c]; rfl
      · have : ok = false := by rw [hok]; simpa using c
        subst this
        simp only [Bool.false_eq_true, if_false, bind_tc_ok]
        step as ⟨k1, e1⟩
        refine ⟨e1 ▸ trying_next hk' hd hs' ?_ h0, by simp; omega⟩
        rw [← ex, keepBelow, ← ez, if_neg c]; rfl
    · exact (spec_ok _).2 (hx.done (.inr (by scalar_tac)))
  · exact (spec_ok _).2 (hx.done (.inl rfl))

theorem below_spec (t : mldsa.keccak.Stream) (n : Usize) (m : U64) {f} (h : Gives t f 0) (hm : 2 ≤ m.val) :
    graupel_reshare_hash.graupel.hash.below t n m ⦃ v => nats v.val.val = draws (width m.val) (keepBelow m.val) f n.val 0 ⦄ := by
  unfold graupel_reshare_hash.graupel.hash.below
  step as ⟨z, hz⟩
  unfold graupel_reshare_hash.graupel.hash.below_loop
  refine index_loop _ (fun k x => x.2.val.val.length = k ∧ ∃ j, Gives x.1 f j ∧ draws (width m.val) (keepBelow m.val) f n.val 0 =
    nats x.2.val.val ++ draws (width m.val) (keepBelow m.val) f (n.val - k) j) _ _ _ _ (by simp)
    ⟨by simp [hz, alloc.vec.Vec.with_capacity], 0, h, by simp [hz, alloc.vec.Vec.with_capacity, nats]⟩ ?_ ?_
  · rintro k it it' ⟨s, v⟩ hk e ⟨hl, j, hj, hd⟩
    simp only [graupel_reshare_hash.graupel.hash.below_loop.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step with one_below_spec s m hj hm as ⟨x, s', hx, hs'⟩
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, by simp [hv', hl], _, hs', ?_⟩
    rw [hd, draws_step _ _ _ _ hk, hv', nats_append, ← hx]; rfl
  · rintro it it' ⟨s, v⟩ e ⟨-, j, -, hd⟩
    simp only [graupel_reshare_hash.graupel.hash.below_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simp [hd, draws]⟩

end Refine.GraupelReshare.Hash
