import Refine.LargeEngine.Proof.Texts.Write
import Refine.LargeEngine.Proof.Laws.Bit
/-! # Texts that are read -/
noncomputable section
namespace Refine.LargeEngine.Proof.Texts
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Refine.LargeEngine.Proof.Numbers (usize_max ring_eq mask_spec)
open large_engine.base (Ring Planes)
open large_engine.text (Text)
open seed_engine (Abort)

theorem reads_length {t : Text} {l : Bits} (h : Reads t l) : t.at.val + l.length = t.len.val := by
  have := h.cap.2
  rw [h.rest, List.length_drop, toBits_length]; omega
theorem reads_bit {t : Text} {l : Bits} (h : Reads t l) (i : ℕ) : l.getD i false = bit t.words.val (t.at.val + i) := by
  rw [← testBit_ofBits, h.rest, ofBits_drop, ofBits_toBits, Nat.mod_eq_of_lt h.clean, Nat.testBit_div_two_pow, Nat.add_comm]; rfl
theorem reads_on {t : Text} {l : Bits} (h : Reads t l) {a : Usize} {n : ℕ} (ha : a.val = t.at.val + n) (hn : n ≤ l.length) :
    Reads { t with «at» := a } (l.drop n) := by
  have := reads_length h
  refine ⟨⟨h.cap.1, by show a.val ≤ t.len.val; omega⟩, h.room, h.clean, ?_⟩
  show _ = (toBits t.len.val (wide t.words.val)).drop a.val
  rw [ha, ← List.drop_drop, ← h.rest]

theorem of_spec (W : Words64) (b : Slice U8) (h : b.val.length < 2 ^ 56) : Text.of b ⦃ r => Reads r (textOf (bytes b.val)) ⦄ := by
  unfold Text.of
  have := usize_max W
  step as ⟨a, ha⟩
  have ha : a.val = b.val.length / 8 := by simpa using ha
  step as ⟨n, hn⟩
  step as ⟨z, hz⟩
  step as ⟨m, hm⟩
  have hm : m.val = b.val.length / 8 := by simpa using hm
  have lz : z.val.length = n.val := by simp [hz]
  step as ⟨p, back, h1, h2, h3⟩
  have h2 : p.val.length = m.val := h2
  obtain ⟨c, rest, ec, hc⟩ := as_chunks_spec 8#usize (by simp) b
  have lc : c.val.length = b.val.length / 8 := by simpa using congrArg List.length hc
  simp only [ec, bind_tc_ok]
  refine spec_bind (OnBit.words_of p c (by omega)) fun o ⟨lo, ho⟩ => ?_
  step as ⟨k, hk⟩
  have hk : k.val = b.val.length % 8 := by simpa using hk
  have h0 : Take.Filled b n.val (8 * m.val) (back o) := by
    refine ⟨by rw [h3, List.length_setSlice!, lz], fun i => ?_⟩
    rw [bit_eq, h3]
    by_cases d : i / 64 < m.val
    · have e : (c.val[i / 64]!).val = (b.val.drop (8 * (i / 64))).take 8 := by
        have := congrArg (·[i / 64]?) hc
        simp only [List.getElem?_map, List.getElem?_range (show i / 64 < b.val.length / (8#usize : Usize).val from hm ▸ d),
          List.getElem?_eq_getElem (show i / 64 < c.val.length by omega), Option.map_some, Option.some.injEq] at this
        rw [getElem!_pos c.val _ (by omega)]; exact this
      rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩, Nat.sub_zero, ho _ (by omega), e, bytes_take, bytes_drop,
        Take.number_take, Take.number_drop, show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul, ← pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
        decide_eq_true (by omega), decide_eq_true (by omega), show i % 64 + 8 * (8 * (i / 64)) = i by omega]
    · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega), decide_eq_false (by omega), hz, Bool.false_and]
      by_cases d' : i / 64 < n.val <;> simp [d']
  apply spec_bind (Pₘ := Take.Filled b n.val b.val.length)
  · unfold Text.of_loop
    refine index_loop _ (fun i v => Take.Filled b n.val (8 * m.val + i) v) _ _ _ _ (by simp) h0 ?_ ?_
    · rintro i it it' v hi e ⟨g1, g2⟩
      simp only [Text.of_loop.body, e, bind_tc_ok]
      step as ⟨j0, hj0⟩
      step as ⟨j, hj⟩
      step as ⟨y, hy⟩
      step as ⟨y1, hy1⟩
      step as ⟨sh, hsh⟩
      step as ⟨y2, hy2⟩
      step as ⟨x, back, hx, hb⟩
      step as ⟨x1, hx1⟩
      refine ⟨_, rfl, by simp [hb, g1], fun p => ?_⟩
      have e1 : y1.val = y.val := by rw [hy1]; simp
      rw [hb, alloc.vec.Vec.set_val_eq, Take.bit_set _ _ _ (by omega)]
      split
      · rename_i c
        have old := g2 p
        rw [bit_eq, c, getElem!_pos _ _ (by omega), ← hx] at old
        rw [hx1, UScalar.val_or, Nat.testBit_or, old, Copy.shl_bit hy2 _ (by omega), e1, hy, Take.byte_digit, Nat.testBit_mod_two_pow,
          Nat.testBit_div_two_pow]
        by_cases c1 : p < 8 * (8 * m.val + i.val)
        · simp [c1, show p < 8 * (8 * m.val + (i.val + 1)) by omega, show ¬ sh.val ≤ p % 64 by omega]
        · by_cases c2 : p < 8 * (8 * m.val + (i.val + 1))
          · simp [c1, c2, show sh.val ≤ p % 64 by omega, show p % 64 - sh.val < 8 by omega, show p % 64 - sh.val + 8 * j.val = p by omega]
          · simp [c1, c2, show ¬ p % 64 - sh.val < 8 by omega]
      · rw [g2]; congr 1; simp; omega
    · intro it it' v e g
      simp only [Text.of_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨v, rfl, by rwa [show 8 * m.val + k.val = b.val.length by omega] at g⟩
  rintro w ⟨lw, hw⟩
  step as ⟨len, hlen⟩
  have hlen : len.val = 8 * b.val.length := by simpa using hlen
  have ew : wide w.val = number (bytes b.val) := Nat.eq_of_testBit_eq fun p => (hw p).trans <| by
    by_cases c : p < 8 * b.val.length
    · simp [c]
    · rw [Nat.testBit_lt_two_pow ((Take.number_lt' b.val).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp
  refine ⟨⟨by show len.val < _; omega, Nat.zero_le _⟩, by show len.val / 64 + 2 ≤ w.val.length; omega, ?_, ?_⟩
  · show wide w.val < 2 ^ len.val
    rw [ew, hlen]; exact Take.number_lt' _
  · show _ = (toBits len.val (wide w.val)).drop 0
    rw [ew, hlen, textOf, bytes_length]; rfl

theorem next_spec (W : Words64) {t : Text} {l : Bits} (h : Reads t l) (bits : Usize) (h1 : 1 ≤ bits.val) (h2 : bits.val ≤ 64) (hl : bits.val ≤ l.length) :
    Text.next t bits ⦃ v t' => v.val = ofBits (l.take bits.val) ∧ Reads t' (l.drop bits.val) ⦄ := by
  unfold Text.next
  have := usize_max W
  have := reads_length h
  have := h.cap
  have := h.room
  step as ⟨w, hw⟩
  step as ⟨s, hs⟩
  step as ⟨a, ha⟩
  step as ⟨x, hx⟩
  step as ⟨x', hx'⟩
  step as ⟨w', hw'⟩
  step as ⟨y, hy⟩
  step as ⟨y1, hy1⟩
  step as ⟨s', hs'⟩
  step as ⟨y2, hy2⟩
  step as ⟨z, hz⟩
  step with mask_spec bits h1 h2 as ⟨m, hm⟩
  step as ⟨v, hv⟩
  refine ⟨?_, reads_on h ha hl⟩
  rw [and_mask hm hv, ofBits_take]
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases c : j < bits.val
  · rw [testBit_ofBits, reads_bit h, hz, UScalar.val_or, Nat.testBit_or, hx', Nat.testBit_shiftRight, Copy.shl_bit hy2 _ (by omega),
      Copy.shl_bit hy1 _ (by omega)]
    congr 1
    by_cases d : s.val + j < 64
    · rw [hx, bit_at _ d, show 64 * w.val + (s.val + j) = t.at.val + j by omega]
      by_cases d' : s'.val ≤ j
      · rw [decide_eq_false (p := 1 ≤ _) (by omega)]; simp
      · rw [decide_eq_false d']; simp
    · rw [high_bit x (by omega), decide_eq_true (by omega), decide_eq_true (by omega), hy, bit_at _ (by omega)]
      simp only [Bool.false_or, Bool.true_and]
      congr 1; omega
  · simp [c]

theorem done_spec (W : Words64) {t : Text} {l : Bits} (h : Reads t l) : Text.done t ⦃ r => r = if Spent l then .Ok () else .Err .Malformed ⦄ := by
  unfold Text.done
  have := reads_length h
  have := h.cap
  have := h.room
  step as ⟨left, hleft⟩
  have el : left.val = l.length := by omega
  by_cases c : left < 8#usize
  · have c' : l.length < 8 := by scalar_tac
    simp only [if_pos c]
    apply spec_bind (Pₘ := fun (a : Array U64 1#usize) => ∀ i < 64, bit a.val i = l.getD i false)
    · simp only [lift, Array.to_slice_mut, bind_tc_ok]
      refine spec_bind (OnBit.add_lanes W _ (alloc.vec.Vec.deref t.words) 0#usize t.at left
        (by simp; omega) (by simp; omega) (by simp; omega) (by omega)) fun s ⟨g1, _, g2⟩ => (spec_ok _).2 fun i hi => ?_
      have := g2 i (by simpa [per] using hi)
      rw [Array.from_slice_val _ s (by simpa using g1)]
      have z : bit [0#u64] i = false := by simp [bit, wide, nats]
      have inj : ∀ a b, OnBit.val a = OnBit.val b → a = b := by decide
      refine inj _ _ ?_
      simp only [OnBit.see_eq, deref_val] at this
      by_cases d : i < l.length
      · simpa [z, el, d, OnBit.val_false, OnBit.val, ← reads_bit h] using this
      · simpa [z, el, d, OnBit.val_false] using this
    intro a ha
    step as ⟨x, hx⟩
    have ex : ∀ i < 64, x.val.testBit i = l.getD i false := fun i hi => by rw [← ha i hi, hx, bit_at _ hi]; simp
    have key : x = 0#u64 ↔ Spent l := by
      rw [Spent, and_iff_right c', ← ofBits_eq_zero, UScalar.eq_equiv, show x.val = ofBits l from Nat.eq_of_testBit_eq fun i => ?_]
      · rfl
      · rw [testBit_ofBits]
        by_cases d : i < 64
        · exact ex i d
        · rw [high_bit x (by omega), List.getD_eq_default _ _ (by omega)]
    split
    · rename_i d; rw [if_pos (key.1 d)]; exact (spec_ok _).2 rfl
    · rename_i d; rw [if_neg (mt key.2 d)]; exact (spec_ok _).2 rfl
  · simp only [if_neg c, bind_tc_ok]
    rw [if_neg fun s => c (by have := s.1; scalar_tac)]; exact (spec_ok _).2 rfl

theorem valueAt_succ (bits : ℕ) (l : Bits) (k : ℕ) : (l.drop (k * bits)).drop bits = l.drop ((k + 1) * bits) := by
  rw [List.drop_drop, Nat.succ_mul]
theorem Became.next {ρ : Ring} {ty : UScalarTy} {x y z : List (UScalar ty)} {f g : ℕ → ZMod (size ρ)} (h : Became ρ x y f)
    (h' : Became ρ y z fun i => see ρ y i + g i) : Became ρ x z fun i => f i + g i :=
  ⟨h'.1.trans h.1, h'.2.1, fun i hi => (h'.2.2 i (by rwa [h.1])).trans (congrArg (· + g i) (h.2.2 i hi))⟩
theorem Became.congr {ρ : Ring} {ty : UScalarTy} {x y : List (UScalar ty)} {f g : ℕ → ZMod (size ρ)} (h : Became ρ x y f)
    (e : ∀ i, f i = g i) : Became ρ x y g := funext e ▸ h

variable {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) (ρ : Ring) [L : Laws B ρ]
include L
/-- After k values, with a flag for a residue from q on. -/
def Taken (ρ : Ring) (l : Bits) (bits a : ℕ) (out : List (UScalar ty)) (k : ℕ) (s : Text × Slice (UScalar ty) × Bool) : Prop :=
  Reads s.1 (l.drop (k * bits)) ∧ s.2.1.val.length = out.length ∧ (s.2.2 = false ↔ (ρ = .Q → ∀ j < k, valueAt bits l j < q)) ∧
    (s.2.2 = false → Became ρ out s.2.1.val fun i => see ρ out i + if a ≤ i ∧ i < a + k then (valueAt bits l (i - a) : ZMod (size ρ)) else 0)
theorem take_loop_spec {t : Text} {l : Bits} (h : Reads t l) (out : Slice (UScalar ty)) (a count bits : Usize) (hw : Width ρ bits.val)
    (hl : count.val * bits.val ≤ l.length) (ha : a.val + count.val ≤ per ρ * out.val.length) (ha' : a.val + count.val < 2 ^ 63)
    (hr : Reduced ρ out.val) : Text.take_loop B ⟨0#usize, count⟩ t out a bits false ⦃ Taken ρ l bits.val a.val out.val count.val ⦄ := by
  have W := L.words64
  have := usize_max W
  obtain ⟨w1, w2, w3, w4⟩ := width_le hw
  unfold Text.take_loop
  refine index_loop _ (Taken ρ l bits.val a.val out.val) _ _ _ _ (by simp)
    ⟨by simpa using h, rfl, by simp, fun _ => ⟨rfl, hr, fun i _ => by beta_reduce; rw [if_neg (by simp)]; simp⟩⟩ ?_ ?_
  · rintro i it it' ⟨s, o, ov⟩ hi e ⟨g1, g2, g3, g4⟩
    dsimp only at g1 g2 g3 g4
    have hm : (i.val + 1) * bits.val ≤ count.val * bits.val := Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at hm
    simp only [Text.take_loop.body, e, bind_tc_ok]
    step as ⟨m, hm1⟩
    have em : m.val = min bits.val 64 := by rw [hm1]; scalar_tac
    step with next_spec W g1 m (by omega) (by omega) (by rw [List.length_drop]; omega) as ⟨v, s1, hv, k1⟩
    rw [L.ring, bind_tc_ok, ring_eq, bind_tc_ok]
    apply spec_bind (Pₘ := fun (b : Bool) => b = false ↔ (ρ = .Q → v.val < q))
    · split
      · rename_i c
        have c : ρ = .Q := of_decide_eq_true c
        have : (UScalar.cast .U64 mldsa.ring.Q).val = q := by simp [mldsa.ring.Q]
        simp only [lift, bind_tc_ok, spec_ok, c, forall_const, decide_eq_false_iff_not]
        scalar_tac
      · rename_i c
        have c : ρ ≠ .Q := fun d => c (decide_eq_true d)
        simp [c]
    intro b hb
    step as ⟨j, hj⟩
    step with L.put o j v (by rw [g2]; omega) as ⟨o1, p1, p2⟩
    have flag : (ρ = .Q → v.val = valueAt bits.val l i.val) → ((ov || b) = false ↔ (ρ = .Q → ∀ j < i.val + 1, valueAt bits.val l j < q)) := fun ev => by
      rw [Bool.or_eq_false_iff, g3, hb]
      refine ⟨fun ⟨u, w⟩ c j hj => ?_, fun u => ⟨fun c j hj => u c j (by omega), fun c => ev c ▸ u c _ (by omega)⟩⟩
      by_cases d : j = i.val
      · rw [d, ← ev c]; exact w c
      · exact u c j (by omega)
    have sum : ∀ (x : ZMod (size ρ)) k, ((x + if a.val ≤ k ∧ k < a.val + i.val then (valueAt bits.val l (k - a.val) : ZMod (size ρ)) else 0) +
        if k = j.val then (valueAt bits.val l i.val : ZMod (size ρ)) else 0) =
        x + if a.val ≤ k ∧ k < a.val + (i.val + 1) then (valueAt bits.val l (k - a.val) : ZMod (size ρ)) else 0 := fun x k => by
      by_cases d : k = j.val
      · rw [if_pos d, if_neg (by omega), if_pos (by omega), show k - a.val = i.val by omega, add_zero]
      · rw [if_neg d, add_zero]; congr 1; exact if_congr (by omega) rfl rfl
    split
    · rename_i d
      have d : 64 < bits.val := by scalar_tac
      obtain rfl := w3 d
      have z : ov = false := g3.2 nofun
      have p3 := Became.next (g4 z) (p2 (g4 z).2.1 nofun)
      step as ⟨j', hj'⟩
      step as ⟨n, hn⟩
      step with next_spec W k1 n (by omega) (by omega) (by rw [List.length_drop, List.length_drop]; omega) as ⟨u, s2, hu, k2⟩
      step with L.put_high o1 j' u (by rw [p1, g2]; omega) p3.2.1 as ⟨o2, p4⟩
      refine ⟨_, rfl, ?_, p4.1.trans (p1.trans g2), flag nofun, fun _ => Became.congr (Became.next p3 p4) fun k => ?_⟩
      · rwa [List.drop_drop, show m.val + n.val = bits.val by omega, valueAt_succ] at k2
      · have ev : valueAt bits.val l i.val = v.val + 2 ^ 64 * u.val := by
          rw [valueAt, show bits.val = m.val + n.val by omega, List.take_add, ofBits_append, List.length_take, List.length_drop,
            show m.val + n.val = bits.val by omega, ← hv, ← hu, show min m.val (l.length - i.val * bits.val) = 64 by omega]
        rw [← sum, show j'.val = j.val by omega, add_assoc, ev]
        congr 1
        split <;> simp [above]
    · rename_i d
      have d : m.val = bits.val := by scalar_tac
      rw [d] at hv k1
      refine (spec_ok _).2 ⟨_, rfl, valueAt_succ _ _ _ ▸ k1, p1.trans g2, flag fun _ => hv, fun c => ?_⟩
      obtain ⟨c1, c2⟩ := Bool.or_eq_false_iff.1 c
      exact Became.congr (Became.next (g4 c1) (p2 (g4 c1).2.1 (hb.1 c2))) fun k => by rw [← sum, hv]; rfl
  · rintro it it' ⟨s, o, ov⟩ e g
    simp only [Text.take_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩

theorem take_spec {t : Text} {l : Bits} (h : Reads t l) (out : Slice (UScalar ty)) (a count bits : Usize) (hw : Width ρ bits.val)
    (hc : count.val < 2 ^ 52) (ha : a.val + count.val ≤ per ρ * out.val.length) (ha' : a.val < 2 ^ 62) (hr : Reduced ρ out.val) :
    Text.take B t out a count bits ⦃ r t' out' => out'.val.length = out.val.length ∧ match takeValues ρ bits.val count.val l with
      | .ok y => r = .Ok () ∧ Reads t' y.2 ∧ Became ρ out.val out'.val fun i =>
          see ρ out.val i + if a.val ≤ i ∧ i < a.val + count.val then ((y.1.getD (i - a.val) 0 : ℕ) : ZMod (size ρ)) else 0
      | .error e => r = .Err e ∧ ∃ l', Reads t' l' ⦄ := by
  have W := L.words64
  have := usize_max W
  obtain ⟨w1, w2, w3, w4⟩ := width_le hw
  have := reads_length h
  have := h.cap
  have := h.room
  have : count.val * bits.val ≤ 2 ^ 52 * 104 := Nat.mul_le_mul hc.le w2
  have listed : ∀ k, (if a.val ≤ k ∧ k < a.val + count.val then (valueAt bits.val l (k - a.val) : ZMod (size ρ)) else 0) =
      if a.val ≤ k ∧ k < a.val + count.val then ((((List.range count.val).map (valueAt bits.val l)).getD (k - a.val) 0 : ℕ) : ZMod (size ρ))
        else 0 := fun k => by
    split
    · rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp
    · rfl
  unfold Text.take
  rw [takeValues_eq]
  step as ⟨n, hn⟩
  step as ⟨m, hm⟩
  split
  · rw [if_neg fun c => by have := c.1; scalar_tac]
    exact (spec_ok _).2 ⟨rfl, rfl, l, h⟩
  · have hl : count.val * bits.val ≤ l.length := by scalar_tac
    rw [L.ring, bind_tc_ok, ring_eq, bind_tc_ok]
    split
    · rename_i c
      obtain rfl : ρ = .Bit := of_decide_eq_true c
      have e1 := w4 rfl
      rw [if_pos ⟨hl, nofun⟩]
      rw [e1, mul_one] at hl
      step with L.add_bits rfl out (alloc.vec.Vec.deref t.words) a t.at count ha (by simp; omega) (by omega) (by omega) as ⟨o, ho⟩
      step as ⟨k, hk⟩
      refine ⟨ho.1, reads_on h (by rw [hk, e1, mul_one]) (by rwa [e1, mul_one]), Became.congr ho fun k => ?_⟩
      rw [← listed, OnBit.lane_eq, deref_val, ← reads_bit h, valueAt, e1, ofBits_take, ofBits_drop, mul_one, ← testBit_ofBits, Nat.toNat_testBit,
        pow_one]
    · refine spec_bind (take_loop_spec B ρ h out a count bits hw hl ha (by omega) hr) ?_
      rintro ⟨s, o, ov⟩ ⟨g1, g2, g3, g4⟩
      dsimp only at g1 g2 g3 g4
      cases ov
      · rw [if_pos ⟨hl, g3.1 rfl⟩]
        exact (spec_ok _).2 ⟨g2, rfl, g1, Became.congr (g4 rfl) fun k => by rw [listed]⟩
      · rw [if_neg fun c => Bool.noConfusion (g3.2 c.2)]
        exact (spec_ok _).2 ⟨g2, rfl, _, g1⟩

/-- The planes that have been read, and zeros after them. -/
def sofar (planes count : ℕ) (v : List (List ℕ)) : Grid := { Grid.ofLists count v with planes := planes }
omit L in
theorem lane_past (x : List (UScalar ty)) {i : ℕ} (h : per ρ * x.length ≤ i) : lane ρ x i = 0 := by
  cases ρ <;> simp only [per, lane] at h ⊢ <;> rw [List.getD_eq_default _ _ (by rw [nats_length]; omega)]
  simp
theorem take_all_spec {t : Text} {l : Bits} (h : Reads t l) (planes count bits : Usize) (hw : Width ρ bits.val) (hp : planes.val < 2 ^ 16)
    (hc : count.val < 2 ^ 44) : Text.take_all B t planes count bits ⦃ r t' =>
      Matches (fun x y => Holds ρ x y.1 ∧ Reads t' y.2) r (takeGrid ρ bits.val planes.val count.val l) ∧ ∃ l', Reads t' l' ⦄ := by
  unfold Text.take_all
  refine spec_bind ((onPlanes_holds B ρ).1 planes count hp hc) fun x hx => ?_
  apply spec_bind (Pₘ := fun (s : Text × Planes Self (UScalar ty) × core.result.Result Unit Abort) =>
    match takeLists ρ bits.val count.val l planes.val with
    | .ok y => s.2.2 = .Ok () ∧ Reads s.1 y.2 ∧ Holds ρ s.2.1 (sofar planes.val count.val y.1)
    | .error e => s.2.2 = .Err e ∧ ∃ l', Reads s.1 l')
  · unfold Text.take_all_loop
    refine index_loop _ (fun k (s : Text × Planes Self (UScalar ty) × core.result.Result Unit Abort) =>
      match takeLists ρ bits.val count.val l k with
      | .ok y => s.2.2 = .Ok () ∧ Reads s.1 y.2 ∧ Holds ρ s.2.1 (sofar planes.val count.val y.1)
      | .error e => s.2.2 = .Err e ∧ ∃ l', Reads s.1 l') _ _ _ _ (by simp) ⟨rfl, h, hx⟩ ?_ ?_
    · rintro c it it' ⟨s, o, read⟩ hi e g
      simp only [Text.take_all_loop.body, e, bind_tc_ok, takeLists_succ]
      cases ey : takeLists ρ bits.val count.val l c.val with
      | error z =>
        rw [ey] at g
        obtain ⟨rfl, g⟩ : read = .Err z ∧ ∃ l', Reads s l' := g
        simp only [core.result.Result.is_ok, bind_tc_ok, Bool.false_eq_true, if_false]
        exact (spec_ok _).2 ⟨_, rfl, rfl, g⟩
      | ok y =>
        rw [ey] at g
        obtain ⟨rfl, g1, g2⟩ : read = .Ok () ∧ Reads s y.2 ∧ Holds ρ o (sofar planes.val count.val y.1) := g
        have ly : y.1.length = c.val := (takeLists_ok (v := y.1) (r := y.2) ey).1
        simp only [core.result.Result.is_ok, bind_tc_ok, if_true]
        refine spec_bind ((((onPlanes_holds B ρ).2.2 o _ g2).2.1 c hi).2) ?_
        rintro ⟨p, back⟩ ⟨hp1, hp2⟩
        have room : count.val ≤ per ρ * p.val.length := by rw [hp1.length]; exact words_room ρ _
        refine spec_bind (take_spec B ρ g1 p 0#usize count bits hw (by omega) (by simpa using room) (by simp) hp1.reduced) ?_
        rintro ⟨r, s', p'⟩ ⟨k1, k2⟩
        refine (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [show (Except.ok y >>= _) = (fun z => (y.1 ++ [z.1], z.2)) <$> takeValues ρ bits.val count.val y.2 from rfl]
        cases ez : takeValues ρ bits.val count.val y.2 with
        | error z => rw [ez] at k2; exact k2
        | ok z =>
          rw [ez] at k2
          obtain ⟨k2, k3, k4⟩ := k2
          have zero : ∀ i, see ρ p.val i = 0 := fun i => by
            by_cases d : i < count.val
            · rw [hp1.inside i d]; simp [sofar, Grid.ofLists, ← ly]
            · rw [see, hp1.outside i (by simpa [sofar, Grid.ofLists] using d), Nat.cast_zero]
          have pl : Plane ρ count.val p'.val fun i => (z.1.getD i 0 : ℕ) := by
            refine ⟨k1.trans hp1.length, k4.2.1, fun i d => ?_, fun i d => ?_⟩
            · rw [k4.2.2 i (by omega)]; simp [d, zero]
            · by_cases d' : i < per ρ * p.val.length
              · have := lane_of_see ρ k4.2.1 (a := 0) (i := i) (by rw [k4.2.2 i d']; simp [d, zero])
                simpa using this
              · exact lane_past ρ _ (by rw [k1]; omega)
          refine ⟨k2, k3, ?_⟩
          convert hp2 p' _ pl using 1
          simp only [sofar, Grid.ofLists, Grid.setPlane, Grid.mk.injEq, true_and]
          funext k
          by_cases d : k = c.val
          · subst d; simp [← ly]
          · rw [Function.update_of_ne d]
            rcases Nat.lt_or_gt_of_ne d with d | d
            · rw [List.getD_append _ _ _ _ (by omega)]
            · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default y.1 _ (by omega)]
    · rintro it it' ⟨s, o, read⟩ e g
      simp only [Text.take_all_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, g⟩
  rintro ⟨s, o, read⟩ g
  rw [takeGrid_eq]
  cases ey : takeLists ρ bits.val count.val l planes.val with
  | error z =>
    rw [ey] at g
    obtain ⟨rfl, g⟩ : read = .Err z ∧ ∃ l', Reads s l' := g
    show (core.result.Result.Insts.CoreOpsTry.branch (.Err z) >>= _) ⦃ _ ⦄
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
    exact (spec_ok _).2 ⟨rfl, g⟩
  | ok y =>
    rw [ey] at g
    obtain ⟨rfl, g1, g2⟩ : read = .Ok () ∧ Reads s y.2 ∧ Holds ρ o (sofar planes.val count.val y.1) := g
    rw [← (takeLists_ok (v := y.1) (r := y.2) ey).1] at g2
    show (core.result.Result.Insts.CoreOpsTry.branch (.Ok ()) >>= _) ⦃ _ ⦄
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    exact (spec_ok _).2 ⟨⟨g2, g1⟩, _, g1⟩

end Refine.LargeEngine.Proof.Texts
