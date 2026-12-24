import Refine.GlazeSamples.Proof.Bytes.Pack
/-! # unpack -/
noncomputable section
namespace Refine.GlazeSamples.Packed.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Classical
open Common (Bytes)
open MoulinUnaided.Ring (big)
open GlazeLasting.Arith.Own (le_add le_congr number_get)

variable {M : Type} {I : wide.Modulus M} {n : ℕ}
/-- After t bits of the bytes b, held keeps the bits that were read and not yet taken. -/
def Got (b : Slice U8) (t : ℕ) (held : U128) (bits : U32) (p : Usize) : Prop :=
  8 * p.val = t + bits.val ∧ held.val = number (bytes b.val) % 2 ^ (8 * p.val) / 2 ^ t
theorem fetch_spec (b : Slice U8) (t : ℕ) (z : U32) (hz : z.val ≤ 64) (room : t + z.val ≤ 8 * b.length) (held bits p) (h : Got b t held bits p) (hb : bits.val < 8) :
    samples.unpack_loop0_loop0_loop0 b held bits p z ⦃ r => Got b t r.1 r.2.1 r.2.2 ∧ z.val ≤ r.2.1.val ∧ r.2.1.val < z.val + 8 ⦄ := by
  unfold samples.unpack_loop0_loop0_loop0
  refine loop.spec_decr_nat (fun x => 72 - x.2.1.val) (fun x => Got b t x.1 x.2.1 x.2.2 ∧ x.2.1.val < z.val + 8) _ _ _ ?_ ⟨h, by dsimp only; omega⟩
  rintro ⟨held, bits, p⟩ ⟨⟨g1, g2⟩, g3⟩
  dsimp only at g1 g2 g3
  simp only [samples.unpack_loop0_loop0_loop0.body, lift, bind_tc_ok]
  split
  · next c =>
    have c : bits.val < z.val := c
    have hp : p.val < b.val.length := by have : b.length = b.val.length := rfl; omega
    have lb := b.property
    step as ⟨u, hu⟩
    have eu : u.val = number (bytes b.val) / 2 ^ (8 * p.val) % 256 := by rw [hu, number_get _ _ hp, pow8]
    have u8 : u.val < 2 ^ 8 := by rw [eu]; exact Nat.mod_lt _ (by norm_num)
    have sh : u.val * 2 ^ bits.val < 2 ^ 128 := by
      calc u.val * 2 ^ bits.val < 2 ^ 8 * 2 ^ 64 := Nat.mul_lt_mul'' u8 (Nat.pow_lt_pow_right (by norm_num) (by omega))
        _ ≤ 2 ^ 128 := by norm_num
    have pt : 2 ^ (8 * p.val) = 2 ^ t * 2 ^ bits.val := by rw [← pow_add, g1]
    have hl : held.val < 2 ^ bits.val := by
      rw [g2, Nat.div_lt_iff_lt_mul (by positivity), mul_comm (2 ^ bits.val), ← pt]; exact Nat.mod_lt _ (by positivity)
    step as ⟨m, hm⟩
    have em : m.val = u.val * 2 ^ bits.val := by
      rw [hm, Nat.shiftLeft_eq, show (UScalar.cast .U128 u).val = u.val by simp, GlazeLasting.Arith.Own.size128, Nat.mod_eq_of_lt sh]
    step as ⟨b1, h1⟩
    step as ⟨p1, e1⟩
    refine ⟨⟨show 8 * p1.val = t + b1.val by omega, ?_⟩, by omega, by omega⟩
    show (held ||| m).val = number (bytes b.val) % 2 ^ (8 * p1.val) / 2 ^ t
    rw [UScalar.val_or, em, Nat.or_comm, mul_comm, ← Nat.two_pow_add_eq_or_of_lt hl, g2, e1, Nat.mul_succ, pow_add, Nat.mod_mul, eu]
    conv_rhs => rw [show 2 ^ (8 * p.val) * (number (bytes b.val) / 2 ^ (8 * p.val) % 2 ^ 8) = 2 ^ t * (2 ^ bits.val * (number (bytes b.val) / 2 ^ (8 * p.val) % 256)) by
      rw [← mul_assoc, ← pt]; rfl, Nat.add_mul_div_left _ _ (by positivity), add_comm]
  · next c => exact (spec_ok _).2 ⟨⟨g1, g2⟩, Nat.le_of_not_lt c, g3⟩
theorem low_bits (N a t z : ℕ) (h : t + z ≤ a) : N % 2 ^ a / 2 ^ t % 2 ^ z = N / 2 ^ t % 2 ^ z := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases c : i < z
  · simp [c, show i + t < a by omega]
  · simp [c]
/-- The words of samples before v, and those of sample v before w, are read. All others are zero. -/
def Filled (f : ℕ → ℕ) (count v w : ℕ) (out : alloc.vec.Vec moulin_mpc.ring.int192.I192) : Prop := out.val.length = count ∧
  ∀ u < count, ∀ j < 3, ((out.val[u]!).val[j]!).val = if u < v ∨ (u = v ∧ j < w) then f u / 2 ^ (64 * j) % 2 ^ 64 else 0
theorem take_word (B : Bits I n) (b : Slice U8) (count : ℕ) (v : Usize) (hv : v.val < count) (room : n * v.val + n ≤ 8 * b.length) (c : U32) (hc : c.val = (n + 63) / 64)
    (out held bits p) (ho : Filled (fun u => number (bytes b.val) / 2 ^ (n * u) % 2 ^ n) count v.val 0 out) (h : Got b (n * v.val) held bits p) (hb : bits.val < 8) :
    samples.unpack_loop0_loop0 I ⟨0#u32, c⟩ b out held bits p v ⦃ r =>
      Filled (fun u => number (bytes b.val) / 2 ^ (n * u) % 2 ^ n) count (v.val + 1) 0 r.1 ∧ Got b (n * v.val + n) r.2.1 r.2.2.1 r.2.2.2 ∧ r.2.2.1.val < 8 ⦄ := by
  have := B.1; have := B.2.1
  unfold samples.unpack_loop0_loop0
  refine span_loop steps32 _ (fun w (r : alloc.vec.Vec _ × U128 × U32 × Usize) => Filled (fun u => number (bytes b.val) / 2 ^ (n * u) % 2 ^ n) count v.val w r.1 ∧
    Got b (n * v.val + min n (64 * w)) r.2.1 r.2.2.1 r.2.2.2 ∧ r.2.2.1.val < 8) _ _ _ _ ⟨ho, by simpa using h, hb⟩ ?_ ?_
  · rintro w it it' ⟨o, held, bits, p⟩ - hw e ⟨⟨f1, f2⟩, g, lb⟩
    have hw : 64 * w.val < n := by omega
    rw [min_eq_right hw.le] at g
    dsimp only at f1 f2 g lb
    simp only [samples.unpack_loop0_loop0.body, e, bind_tc_ok, lift]
    refine spec_bind (width_spec B w hw) fun z hz => ?_
    refine spec_bind (fetch_spec b _ z (by omega) (by omega) held bits p g lb) ?_
    rintro ⟨h1, b1, p1⟩ ⟨⟨g1, g2⟩, g3, g4⟩
    dsimp only at g1 g2 g3 g4 ⊢
    have z64 : z.val ≤ 64 := by omega
    have pz : 2 ^ z.val ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) z64
    step as ⟨i, hi⟩
    have ei : i.val = 2 ^ z.val := by
      rw [hi, Nat.shiftLeft_eq, GlazeLasting.Arith.Own.size128, one_mul]; exact Nat.mod_eq_of_lt (by omega)
    have : 0 < 2 ^ z.val := by positivity
    clear hi
    step as ⟨k, hk⟩
    have ew : (UScalar.cast .U64 (h1 &&& k)).val = number (bytes b.val) / 2 ^ (n * v.val) % 2 ^ n / 2 ^ (64 * w.val) % 2 ^ 64 := by
      rw [UScalar.cast_val_eq, UScalar.val_and, hk, ei, Nat.and_two_pow_sub_one_eq_mod, word_read _ _ hw, ← hz, g2, low_bits _ _ _ _ (by omega)]
      exact Nat.mod_eq_of_lt ((Nat.mod_lt _ this).trans_le pz)
    generalize UScalar.cast .U64 (h1 &&& k) = word at ew
    have cw : (UScalar.cast .Usize w).val = w.val := by simp
    step as ⟨a, back, ha, hback⟩
    step as ⟨a', ha'⟩
    step as ⟨h2, e2⟩
    step as ⟨b2, e3⟩
    refine .inl ⟨_, rfl, ⟨by simp [hback, f1], fun u hu j hj => ?_⟩, ⟨by dsimp only; omega, ?_⟩, by dsimp only; omega⟩
    · show (((back a').val[u]!).val[j]!).val = _
      rw [hback, alloc.vec.Vec.set_val_eq, List.getElem!_eq_getElem?_getD (l := List.set ..), List.getElem?_set]
      by_cases c1 : v.val = u
      · subst c1
        have old := f2 v.val hu j hj
        rw [getElem!_pos o.val _ (by omega), ← ha] at old
        simp only [if_true, f1, hu, Option.getD_some, ha', Array.set_val_eq, cw, List.getElem!_eq_getElem?_getD, List.getElem?_set] at old ⊢
        by_cases c2 : w.val = j
        · subst c2; simp [ew, show w.val < 3 by omega]
        · rw [if_neg c2, old]; exact if_congr (by simp only [lt_irrefl, false_or, true_and]; omega) rfl rfl
      · rw [if_neg c1, ← List.getElem!_eq_getElem?_getD, f2 u hu j hj]; exact if_congr (by omega) rfl rfl
    · show h2.val = _
      rw [e2, Nat.shiftRight_eq_div_pow, g2, Nat.div_div_eq_div_mul, ← pow_add]
      congr 2; omega
  · rintro it it' ⟨o, held, bits, p⟩ e ⟨⟨f1, f2⟩, g, lb⟩
    simp only [samples.unpack_loop0_loop0.body, e, bind_tc_ok]
    have m : max (0#u32).val c.val = (n + 63) / 64 := by simp [hc]
    rw [m] at f2 g
    rw [min_eq_left (by omega)] at g
    refine (spec_ok _).2 ⟨_, rfl, ⟨f1, fun u hu j hj => ?_⟩, g, lb⟩
    rw [f2 u hu j hj]
    by_cases c1 : u < v.val ∨ (u = v.val ∧ j < (n + 63) / 64)
    · rw [if_pos c1, if_pos (by omega)]
    · rw [if_neg c1]
      split
      · rw [Nat.div_eq_of_lt ((Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))), Nat.zero_mod]
      · rfl
theorem unpack_spec (w : Glaze.Words64) (B : Bits I n) (b : Slice U8) (count : Usize) (hc : count.val < 2 ^ 32) :
    samples.unpack I b count ⦃ r => Option.Rel (fun x v => Hold x.val v) r (readSamples n count.val (bytes b.val)) ⦄ := by
  have := B.1; have := B.2.1
  unfold samples.unpack
  refine spec_bind (size_spec w B count hc) fun m hm => ?_
  split
  · next c =>
    rw [readSamples, if_neg fun h => by simp at c h; omega]
    exact (spec_ok _).2 .none
  · next c =>
    have lb : b.val.length = (n * count.val + 7) / 8 := by simp at c; omega
    refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun o ho => ?_
    refine spec_bind (Pₘ := fun (r : alloc.vec.Vec _ × U128) => Filled (fun u => number (bytes b.val) / 2 ^ (n * u) % 2 ^ n) count.val count.val 0 r.1 ∧
      r.2.val = number (bytes b.val) / 2 ^ (n * count.val)) ?_ ?_
    · unfold samples.unpack_loop0
      refine index_loop _ (fun v (r : alloc.vec.Vec _ × U128 × U32 × Usize) => Filled (fun u => number (bytes b.val) / 2 ^ (n * u) % 2 ^ n) count.val v 0 r.1 ∧
        Got b (n * v) r.2.1 r.2.2.1 r.2.2.2 ∧ r.2.2.1.val < 8) _ _ _ _ (by simp) ⟨⟨by simp [ho.1], fun u hu j hj => ?_⟩, ⟨by simp, by simp [Nat.mod_one]⟩, by simp⟩ ?_ ?_
      · rw [if_neg (by simp)]
        show ((o.val[u]!).val[j]!).val = 0
        rw [ho.1, getElem!_pos (List.replicate ..) u (by simpa using hu), List.getElem_replicate, words_of _ 0 MoulinUnaided.Ring.big_zero j hj]; simp
      · rintro i it it' ⟨q, held, bits, p⟩ hi e ⟨f, g, l8⟩
        simp only [samples.unpack_loop0.body, e, bind_tc_ok]
        refine count_spec B _ _ fun c hc => ?_
        have : n * i.val + n ≤ n * count.val := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
        refine spec_bind (take_word B b count.val i hi (by show _ ≤ 8 * b.val.length; omega) c hc q held bits p f g l8) ?_
        rintro ⟨q1, h1, b1, p1⟩ x
        exact (spec_ok _).2 ⟨_, rfl, by rwa [Nat.mul_succ]⟩
      · rintro it it' ⟨q, held, bits, p⟩ e ⟨f, ⟨g1, g2⟩, l8⟩
        simp only [samples.unpack_loop0.body, e, bind_tc_ok]
        dsimp only at g1 g2 l8
        refine (spec_ok _).2 ⟨_, rfl, f, ?_⟩
        show held.val = _
        rw [g2, show p.val = (bytes b.val).length by rw [bytes_length]; omega, ← pow8, Nat.mod_eq_of_lt (number_lt _)]
    · rintro ⟨q, held⟩ ⟨⟨f1, f2⟩, g⟩
      dsimp only at f1 f2 g ⊢
      have z : held = 0#u128 ↔ number (bytes b.val) < 2 ^ (n * count.val) := by
        rw [← Nat.div_eq_zero_iff_lt (by positivity), ← g]; exact ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
      simp only [uncurry_apply_pair]
      split
      · next h =>
        rw [readSamples, if_pos ⟨by rw [bytes_length, lb], z.1 h⟩]
        refine (spec_ok _).2 (.some (List.ext_getElem (by simp [f1]) fun i h1 h2 => ?_))
        have hi : i < count.val := by simpa [f1] using h1
        simp only [List.getElem_map, List.getElem_range]
        refine of_words _ _ ((Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by norm_num) B.2.1)) fun j hj => ?_
        have := f2 i hi j hj
        rwa [if_pos (.inl hi), getElem!_pos q.val _ (by omega)] at this
      · next h =>
        rw [readSamples, if_neg fun k => h (z.2 k.2)]
        exact (spec_ok _).2 .none

end Refine.GlazeSamples.Packed.Own
