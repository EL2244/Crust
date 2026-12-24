import Refine.Ogive.Proof.Halves.Reading
/-! # Halves as bytes, and pads -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Poly Gives read)
open AllLive.Tie (word fqs)
variable [X : ogive.Ext] {φ : Fns} {x : params.Row} {ρ : Row}

theorem put_half_spec (hr : IsRow x ρ) (v : Slice U16) (out : alloc.vec.Vec U8) (hl : v.length = 768)
    (hv : ∀ y ∈ nats v.val, y < ρ.m) (ho : out.length + 960 ≤ Usize.max) :
    halves.put_half x v out ⦃ r => bytes r.val = bytes out.val ++ ρ.enc (nats v.val) ⦄ := by
  have := usize_big
  have hl' : v.val.length = 768 := hl
  have ho' : out.val.length + 960 ≤ Usize.max := ho
  unfold halves.put_half
  refine spec_bind (ct.open_slice_spec _ v) fun _ _ => ?_
  rw [even_spec hr, bind_tc_ok]
  split
  · rename_i he
    have he : ρ.Even := of_decide_eq_true he
    obtain ⟨-, -, b, c⟩ := Row.even_sizes he
    refine spec_bind (half_width_spec hr he) fun w hw => ?_
    simp only [half_w, bind_tc_ok]
    step as ⟨n, hn⟩
    step as ⟨z, hz⟩
    unfold halves.put_half_loop
    refine spec_bind (index_loop _ (fun k (s : pack.Bits) => IsBits s n.val (((nats v.val).take k).flatMap (lowBits ρ.w)))
      (fun s : pack.Bits => IsBits s n.val ((nats v.val).flatMap (lowBits ρ.w))) _ _ _ (by simp) hz ?_ ?_) fun s hs => ?_
    · intro i it it' s hi e hs
      have hi : i.val < 768 := hi
      simp only [halves.put_half_loop.body, e, bind_tc_ok, lift]
      step as ⟨y, hy⟩
      refine spec_bind (half_width_spec hr he) fun w' hw' => spec_bind (put_spec hs _ _ (by omega) ?_) fun t ht => (spec_ok _).2 ⟨_, rfl, ?_⟩
      · rw [bits_length, List.length_take, nats_length, hl', min_eq_left hi.le, hw', hn, hw, ← Nat.mul_succ, mul_comm]
        exact Nat.mul_le_mul_right _ hi
      rw [take_bits _ _ (by rw [nats_length]; omega), nats_get, getElem!_pos v.val i.val (by omega), ← hy, ← hw']
      simpa [hw'] using ht
    · intro it it' s e hs
      simp only [halves.put_half_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [hl'])] at hs⟩
    have room := hs.room
    refine spec_mono (extend_spec out _ (by rw [deref_val]; omega)) fun r h => ?_
    rw [h, bytes_append, deref_val, hs.full (by rw [bits_length, nats_length, hn, hw, hl', mul_comm]), Row.enc, if_pos he, pack]
  · rename_i he
    exact digits_put_spec hr (fun c => he (decide_eq_true c)) v out hl hv ho
theorem even_word (hr : IsRow x ρ) (he : ρ.Even) {β : Type} (b : Slice U8) (hb : b.val.length = ρ.h) (p : Usize) (hp : p.val < 768)
    (k : U16 → Result β) (post : β → Prop) (hk : ∀ y : U16, y.val = field (bytes b.val) (ρ.w * p.val) ρ.w → k y ⦃ post ⦄) :
    (do let i ← halves.width x; let i1 ← i * p; let i2 ← halves.width x; let i3 ← pack.bits_at b i1 i2
        let i4 ← lift (UScalar.cast .U16 i3); k i4) ⦃ post ⦄ := by
  have := usize_big
  obtain ⟨a, -, c, d⟩ := Row.even_sizes he
  have pr : ρ.w * p.val + ρ.w ≤ ρ.w * 768 := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hp
  refine spec_bind (half_width_spec hr he) fun w hw => spec_bind (Usize.mul_spec (by rw [hw]; omega)) fun j hj =>
    spec_bind (half_width_spec hr he) fun w' hw' => ?_
  rw [hw] at hj
  refine spec_bind (bits_at_spec b j w' (by omega) (by rw [Slice.length, hb]; omega) (by omega)) fun y hy => ?_
  simp only [lift, bind_tc_ok]
  refine hk _ ?_
  rw [hj, hw'] at hy
  have := (field_lt (bytes b.val) (ρ.w * p.val) ρ.w).trans_le (Nat.pow_le_pow_right (by decide) d)
  rw [UScalar.cast_val_eq, hy, Nat.mod_eq_of_lt (by show _ < 2 ^ 16; omega)]
theorem take_half_spec (hr : IsRow x ρ) (b : Slice U8) :
    halves.take_half x b ⦃ r => Gave (fun v l => nats v.val = l) r (must .malformed (ρ.dec (bytes b.val))) ⦄ := by
  have := usize_big
  unfold halves.take_half
  rw [even_spec hr, bind_tc_ok]
  split
  · rename_i he
    have he : ρ.Even := of_decide_eq_true he
    refine spec_bind (half_len_spec hr) fun n hn => ?_
    simp only [Row.dec, bytes_length, if_pos he]
    by_cases k : b.val.length = ρ.h
    · rw [if_neg (by simp [UScalar.eq_equiv, hn, k]), if_neg (not_not.2 k)]
      simp only [half_w, bind_tc_ok]
      unfold halves.take_half_loop
      refine spec_bind (index_loop _ (fun k (o : alloc.vec.Vec U16) => nats o.val = upTo k fun p => field (bytes b.val) (ρ.w * p) ρ.w)
        (fun o : alloc.vec.Vec U16 => nats o.val = upTo 768 fun p => field (bytes b.val) (ρ.w * p) ρ.w) _ _ _ (by simp) rfl ?_ ?_)
        fun o ho => (spec_ok _).2 ho
      · intro i it it' o hi e ho
        have hi : i.val < 768 := hi
        have l : o.val.length = i.val := by simpa using congrArg List.length ho
        simp only [halves.take_half_loop.body, e, bind_tc_ok]
        refine even_word hr he b k i hi _ _ fun y hy => ?_
        step as ⟨t, ht⟩
        exact ⟨_, rfl, by rw [ht, nats_append, ho, upTo_succ, ← hy]; rfl⟩
      · intro it it' o e ho
        simp only [halves.take_half_loop.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, ho⟩
    · rw [if_pos (by simp [UScalar.eq_equiv, hn, k]), if_pos k]; exact (spec_ok _).2 rfl
  · rename_i he
    exact digits_take_spec hr (fun c => he (decide_eq_true c)) b
theorem even_pad_spec (hr : IsRow x ρ) (he : ρ.Even) (s : mldsa.keccak.Stream) {f : Stream} {a : ℕ} (hs : Gives s f a)
    (out : Slice U16) (ho : out.val.length = 768) : halves.even_pad x s out ⦃ t o => Gives t f (a + ρ.h) ∧ o.val.length = 768 ∧
      ρ.pad (read f a ρ.h) = some (nats o.val) ⦄ := by
  unfold halves.even_pad halves.even_pad_loop
  refine spec_bind (half_len_spec hr) fun n hn => spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun z ⟨_, lz⟩ => ?_
  have lz : z.val.length = ρ.h := by rw [show z.val.length = n.val from lz, hn]
  simp only [half_w, bind_tc_ok, wiped_new, lift, alloc.vec.Vec.deref_mut]
  refine spec_bind (Refine.Mldsa.squeeze_spec s _ hs) ?_
  rintro ⟨t, y⟩ ⟨h1, h2, h3⟩
  replace h1 : y.val.length = ρ.h := h1.trans lz
  replace h2 : bytes y.val = read f a ρ.h := lz ▸ h2
  replace h3 : Gives t f (a + ρ.h) := lz ▸ h3
  refine spec_bind (index_loop _ (fun k (o : Slice U16) => Filled o.val 768 k fun p => field (bytes y.val) (ρ.w * p) ρ.w)
    (fun o : Slice U16 => Filled o.val 768 768 fun p => field (bytes y.val) (ρ.w * p) ρ.w) _ _ _ (by simp) ⟨ho, by simp⟩ ?_ ?_) fun o h =>
    (spec_ok _).2 ⟨h3, h.1, ?_⟩
  · intro i it it' o hi e h
    have hi : i.val < 768 := hi
    have lo := h.1
    simp only [halves.even_pad_loop.body, e, bind_tc_ok]
    refine even_word hr he _ (by rw [deref_val]; exact h1) i hi _ _ fun u hu => ?_
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, ?_⟩
    rw [ho', Slice.set_val_eq]
    exact h.set hi (by rw [hu, deref_val]; rfl)
  · intro it it' o e h
    simp only [halves.even_pad_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  · simp only [Row.pad, if_pos he]
    rw [Filled.nats h, h2]
omit X in
theorem pads_succ (f : Stream) (a K : ℕ) : ρ.pads f a (K + 1) =
    (ρ.pads f a K).bind fun l => (ρ.pad (read f (a + ρ.padBytes * K) ρ.padBytes)).map fun v => l ++ [v] := by
  rw [Row.pads, List.range_succ, List.mapM_append, Row.pads]
  cases List.mapM (fun j => ρ.pad (read f (a + ρ.padBytes * j) ρ.padBytes)) (List.range K) with
  | none => rfl
  | some l => simp only [List.mapM_cons, List.mapM_nil]; cases ρ.pad (read f (a + ρ.padBytes * K) ρ.padBytes) <;> rfl
theorem pads_spec (hr : IsRow x ρ) (s : mldsa.keccak.Stream) {f : Stream} {a : ℕ} (hs : Gives s f a) (count : Usize)
    (hc : count.val ≤ 2 ^ 16) :
    halves.pads x s count ⦃ r _ => r.map (nats ·.val) = (ρ.pads f a count.val).map List.flatten ⦄ := by
  have := usize_big
  unfold halves.pads halves.pads_loop
  simp only [half_w, bind_tc_ok, wiped_new]
  step as ⟨n, hn⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun z ⟨_, lz⟩ => ?_
  have lz : z.val.length = 768 * count.val := by rw [show z.val.length = n.val from lz, hn]
  let I (k : ℕ) (y : mldsa.keccak.Stream × alloc.vec.Vec U16 × Bool) := Gives y.1 f (a + ρ.padBytes * k) ∧
    y.2.1.val.length = 768 * count.val ∧
    (ρ.pads f a k).map List.flatten = if y.2.2 then some (nats (y.2.1.val.take (768 * k))) else none
  refine spec_bind (index_loop _ I (I count.val) _ _ _ (by simp) ⟨hs, lz, rfl⟩ ?_ ?_) ?_
  · rintro j it it' ⟨t, o, fine⟩ hj e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [halves.pads_loop.body, e, bind_tc_ok, half_w, even_spec hr]
    step as ⟨i, hi⟩
    step as ⟨j', hj'⟩
    step as ⟨i', hi'⟩
    step as ⟨half, back, b1, b2, b3⟩
    have lh : half.val.length = 768 := by have : half.val.length = _ := b2; omega
    have close (t' : mldsa.keccak.Stream) (u : Slice U16) (g : Bool) (k1 : Gives t' f (a + ρ.padBytes * j.val + ρ.padBytes))
        (k2 : u.val.length = 768) (k3 : ρ.pad (read f (a + ρ.padBytes * j.val) ρ.padBytes) = if g then some (nats u.val) else none) :
        I (j.val + 1) (t', back u, fine && g) := by
      have e : (back u).val = o.val.take (768 * j.val) ++ u.val ++ o.val.drop (768 * j.val + 768) := by
        rw [b3, show (o.setSlice! i.val u.val).val = o.val.setSlice! i.val u.val from Slice.setSlice!_val _ _ _, List.setSlice!, hi,
          Nat.min_eq_left (by omega), List.take_length, k2]
      refine ⟨by rwa [Nat.mul_succ, ← Nat.add_assoc], by rw [e]; simp [h2, k2]; omega, ?_⟩
      dsimp only
      rw [pads_succ, k3, e, List.take_left' (by simp [h2, k2]; omega), nats_append]
      cases hp : ρ.pads f a j.val <;> cases fine <;> cases g <;> simp_all
    split
    · rename_i he
      have he : ρ.Even := of_decide_eq_true he
      have pb : ρ.padBytes = ρ.h := if_pos he
      refine spec_bind (even_pad_spec hr he t h1 half lh) ?_
      rintro ⟨t', u⟩ ⟨k1, k2, k3⟩
      exact (spec_ok _).2 ⟨_, rfl, by simpa using close t' u true (by rw [← pb] at k1; exact k1) k2 (by rw [← pb] at k3; exact k3)⟩
    · rename_i he
      have he : ¬ ρ.Even := fun c => he (decide_eq_true c)
      have pb : ρ.padBytes = 1484 := if_neg he
      refine spec_bind (digits_pad_spec hr he t h1 half lh) ?_
      rintro ⟨g, t', u⟩ ⟨k1, k2, k3⟩
      exact (spec_ok _).2 ⟨_, rfl, close t' u g (by rw [← pb] at k1; exact k1) k2 (by rw [← pb] at k3; exact k3)⟩
  · rintro it it' ⟨t, o, fine⟩ e h
    simp only [halves.pads_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  rintro ⟨t, o, fine⟩ ⟨-, h2, h3⟩
  dsimp only at h2 h3
  rw [List.take_of_length_le h2.le] at h3
  cases fine <;> exact (spec_ok _).2 h3.symm
end Refine.Ogive
