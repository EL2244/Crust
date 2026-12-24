import Refine.Ogive.Proof.Halves.Response
/-! # Values in digits: writing -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Poly Gives read)
open AllLive.Tie (word fqs)
variable [X : ogive.Ext] {φ : Fns} {x : params.Row} {ρ : Row}

theorem min_spec (a b : Usize) : core.cmp.Ord.min.trait_default core.cmp.OrdUsize a b ⦃ r => r.val = min a.val b.val ⦄ :=
  spec_mono (core.cmp.Ord.min.trait_default_Usize.spec a b) fun r h => by
    rw [h]; simp only [core.cmp.impls.OrdUsize.min]; split <;> scalar_tac
omit X in
theorem nibbles (a b : ℕ) (ha : a < 16) (hb : b < 16) (l : List Bool) :
    bitString (lowBits 4 a ++ lowBits 4 b ++ l) = .ofNat 256 (a + 16 * b) :: bitString l := by
  refine bits_ext (by simp; omega) fun e => ?_
  rw [bitAt_bitString]
  by_cases c : e < 8
  · have all : ∀ a < 16, ∀ b < 16, ∀ e < 8, (lowBits 4 a ++ lowBits 4 b).getD e false = ((a + 16 * b) % 256).testBit e := by decide +kernel
    rw [List.getD_append _ _ _ _ (by simpa using c), all a ha b hb e c, bitAt, show e / 8 = 0 by omega, Nat.mod_eq_of_lt c]; rfl
  · rw [List.getD_append_right _ _ _ _ (by simpa using c), ← bitAt_bitString, bitAt, bitAt,
      show e / 8 = (e - 8) / 8 + 1 by omega, List.getD_cons_succ]
    simp only [List.length_append, lowBits_length]
    congr 1; omega
omit X in
theorem pack_four : ∀ (n : ℕ) (v : List ℕ), v.length = 2 * n → (∀ y ∈ v, y < 16) →
    pack 4 v = upTo n fun p => .ofNat 256 (v[2 * p]! + 16 * v[2 * p + 1]!)
  | 0, v, h, _ => by obtain rfl := List.length_eq_zero_iff.1 h; rfl
  | n + 1, a :: b :: v, h, k => by
    have := pack_four n v (by simp at h; omega) fun y hy => k y (by simp [hy])
    rw [pack] at this
    rw [pack, List.flatMap_cons, List.flatMap_cons, ← List.append_assoc, nibbles a b (k a (by simp)) (k b (by simp)), this]
    simp [upTo, List.range_succ_eq_map, Nat.mul_succ]
  | n + 1, [], h, _ => by simp at h
  | n + 1, [_], h, _ => by simp at h
theorem put_high (d : U16) (v : Slice U16) (out : alloc.vec.Vec U8) (hd : 0 < d.val) (hl : v.val.length = 768)
    (hv : ∀ y ∈ nats v.val, y < 16 * d.val) (ho : out.val.length + 960 ≤ Usize.max) :
    digits.put_loop0 ⟨0#usize, 384#usize⟩ v out d ⦃ r => bytes r.val = bytes out.val ++ pack 4 ((nats v.val).map (· / d.val)) ⦄ := by
  have small (y : ℕ) (h : y ∈ nats v.val) : y / d.val < 16 := Nat.div_lt_of_lt_mul (by have := hv y h; omega)
  have get (j : ℕ) (hj : j < 768) : ((nats v.val).map (· / d.val))[j]! = (v.val[j]!).val / d.val := by
    rw [getElem!_pos _ j (by simp; omega), List.getElem_map, ← nats_get, getElem!_pos _ j (by simp; omega)]
  rw [pack_four 384 _ (by simp [hl]) (by simpa using small)]
  unfold digits.put_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec U8) => bytes s.val = bytes out.val ++ upTo k fun p =>
    .ofNat 256 (((nats v.val).map (· / d.val))[2 * p]! + 16 * ((nats v.val).map (· / d.val))[2 * p + 1]!)) _ _ _ _ (by simp) (by simp [upTo]) ?_ ?_
  · intro i it it' s hi e hs
    have hi : i.val < 384 := hi
    have l : s.val.length = out.val.length + i.val := by simpa using congrArg List.length hs
    simp only [digits.put_loop0.body, e, bind_tc_ok, lift]
    step as ⟨j, hj⟩
    step as ⟨a, ha⟩
    step as ⟨a', ha'⟩
    step as ⟨k, hk⟩
    step as ⟨k', hk'⟩
    step as ⟨b, hb⟩
    step as ⟨b', hb'⟩
    have ea : a = v.val[2 * i.val]! := by rw [ha, getElem!_pos _ _ (by omega)]; simp [hj]
    have eb : b = v.val[2 * i.val + 1]! := by rw [hb, getElem!_pos _ _ (by omega)]; simp [hk', hk]
    have la := small _ (nats_mem (l := v.val) (j := 2 * i.val) (by omega))
    have lb := small _ (nats_mem (l := v.val) (j := 2 * i.val + 1) (by omega))
    rw [← ea, ← ha'] at la
    rw [← eb, ← hb'] at lb
    step as ⟨c, hc⟩
    step as ⟨c', hc'⟩
    step as ⟨t, ht⟩
    refine ⟨_, rfl, ?_⟩
    rw [ht, bytes_append, hs, upTo_succ, List.append_assoc, get _ (by omega), get _ (by omega), ← ea, ← eb, ← ha', ← hb']
    congr 2
    exact congrArg (fun z => [z]) (show byte _ = Fin.ofNat 256 _ from Fin.ext (by rw [byte_val, UScalar.cast_val_eq, hc', hc]; rfl))
  · intro it it' s e hs
    simp only [digits.put_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
omit X in
theorem digits_lt {L : ℕ} (hL : 1 < L) (l : List ℕ) : Nat.ofDigits L (l.map (· % L)) < L ^ l.length := by
  simpa using Nat.ofDigits_lt_base_pow_length hL (l := l.map (· % L)) fun y hy => by
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy; exact Nat.mod_lt _ (by omega)
theorem put_group (l : U32) (d : U16) (v : Slice U16) (a n : Usize) (hd : d.val = l.val) (h1 : 1 < l.val) (hn : l.val ^ n.val < 2 ^ 64)
    (ha : a.val + n.val ≤ v.val.length) : digits.put_loop1_loop0 ⟨0#usize, n⟩ l v d a n 0#u64
      ⦃ r => r.val = Nat.ofDigits l.val (part ((nats v.val).map (· % l.val)) a.val n.val) ⦄ := by
  have big := v.property
  unfold digits.put_loop1_loop0
  refine index_loop _ (fun k (y : U64) => y.val = Nat.ofDigits l.val ((part (nats v.val) (a.val + n.val - k) k).map (· % l.val))) _ _ _ _
    (by simp) (by simp [part]) ?_ ?_
  · intro i it it' y hi e hy
    have step : part (nats v.val) (a.val + n.val - (i.val + 1)) (i.val + 1) =
        (v.val[a.val + n.val - 1 - i.val]!).val :: part (nats v.val) (a.val + n.val - i.val) i.val := by
      rw [show a.val + n.val - (i.val + 1) = a.val + n.val - 1 - i.val by omega,
        show a.val + n.val - i.val = a.val + n.val - 1 - i.val + 1 by omega, part, part,
        List.drop_eq_getElem_cons (by simp; omega), List.take_succ_cons, ← nats_get, getElem!_pos _ _ (by simp; omega)]
    have lt := digits_lt h1 (part (nats v.val) (a.val + n.val - (i.val + 1)) (i.val + 1))
    rw [part_length _ (by simp; omega), step, List.map_cons, Nat.ofDigits_cons, ← hy] at lt
    have := Nat.pow_le_pow_right (n := l.val) (by omega) (show i.val + 1 ≤ n.val by omega)
    simp only [digits.put_loop1_loop0.body, e, bind_tc_ok, lift]
    have c : (core.convert.num.FromU64U32.from l).val = l.val := by simp
    refine spec_bind (U64.mul_spec (by rw [c, mul_comm]; scalar_tac)) fun z hz => ?_
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    step as ⟨m, hm⟩
    step as ⟨w, hw⟩
    step as ⟨u, hu⟩
    have ew : w = v.val[a.val + n.val - 1 - i.val]! := by rw [hw, getElem!_pos _ _ (by omega)]; simp [hm, hk, hj]
    have c' : (core.convert.num.FromU64U16.from u).val = u.val := by simp
    refine spec_bind (U64.add_spec (by rw [c', hz, c, hu, hd, ew, mul_comm]; scalar_tac)) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [step, List.map_cons, Nat.ofDigits_cons, ← hy, hr, c', hz, c, hu, hd, ew]; ring
  · intro it it' y e hy
    simp only [digits.put_loop1_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hy, Nat.add_sub_cancel, part, part, List.map_take, List.map_drop]
omit X in
/-- The facts on groups of digits that the loops use. -/
theorem Row.group_facts (h : ρ.L = 22 ∨ ρ.L = 24) : 1 < ρ.L ∧ ρ.L ≤ 24 ∧ 0 < ρ.full ∧ ρ.L ^ ρ.full < 2 ^ 64 ∧ ρ.m = 16 * ρ.L ∧
    (∀ n, n < ρ.groups ↔ ρ.full * n < 768) ∧ ρ.h = 384 + (ρ.digitBits + 7) / 8 ∧ ρ.digitBits ≤ 4000 ∧
    ∀ n < ρ.groups, ρ.span (ρ.digits n) ≤ 64 ∧ ρ.span ρ.full * n + ρ.span (ρ.digits n) ≤ ρ.digitBits ∧
      ((List.range n).map fun k => ρ.span (ρ.digits k)).sum = ρ.span ρ.full * n ∧
      (n + 1 < ρ.groups → ρ.digits n = ρ.full) := by
  rcases h with k | k
  · obtain ⟨a, b, -, -, c, d, e⟩ := Row.sizes_22 k
    simp only [Row.digits, Row.span, a, b, c, d, e, k]
    exact ⟨by decide, by decide, by decide, by decide, trivial, fun n => by omega, trivial, by decide, by decide +kernel⟩
  · obtain ⟨a, b, -, -, c, d, e⟩ := Row.sizes_24 k
    simp only [Row.digits, Row.span, a, b, c, d, e, k]
    exact ⟨by decide, by decide, by decide, by decide, trivial, fun n => by omega, trivial, by decide, by decide +kernel⟩
/-- The bits of the first n groups of digits. -/
def Row.groupBits (ρ : Row) (v : List ℕ) (n : ℕ) : List Bool := (List.range n).flatMap fun n =>
  lowBits (ρ.span (ρ.digits n)) (Nat.ofDigits ρ.L (part (v.map (· % ρ.L)) (ρ.full * n) ρ.full))
omit X in
theorem groupBits_length (v : List ℕ) (n : ℕ) : (ρ.groupBits v n).length = ((List.range n).map fun k => ρ.span (ρ.digits k)).sum := by
  simp [Row.groupBits, List.length_flatMap]
theorem put_low (hr : IsRow x ρ) (he : ¬ ρ.Even) (d : U16) (hd : d.val = ρ.L) (v : Slice U16) (hl : v.val.length = 768) (b : pack.Bits)
    (hb : IsBits b ρ.digitBits []) : digits.put_loop1 x.grid v d b 0#usize ⦃ r => IsBits r ρ.digitBits (ρ.groupBits (nats v.val) ρ.groups) ⦄ := by
  have g := hr.grid_val
  have := usize_big
  obtain ⟨l1, -, f0, top, -, gr, -, -, all⟩ := Row.group_facts (Row.odd hr.1 he)
  unfold digits.put_loop1
  refine loop.spec_decr_nat (fun s => 768 - s.2.val) (fun s => ∃ n ≤ ρ.groups, s.2.val = min 768 (ρ.full * n) ∧
    IsBits s.1 ρ.digitBits (ρ.groupBits (nats v.val) n)) _ _ _ ?_ ⟨0, by omega, by simp, hb⟩
  rintro ⟨s, a⟩ ⟨n, hn, ha, hs⟩
  dsimp only at ha hs
  simp only [digits.put_loop1.body, half_w, bind_tc_ok]
  split
  · rename_i k
    have k : a.val < 768 := k
    have lt : n < ρ.groups := (gr n).2 (by omega)
    obtain ⟨s1, s2, s3, -⟩ := all n lt
    refine spec_bind (digit_group_spec hr) fun f hf => ?_
    step as ⟨r, hr'⟩
    refine spec_bind (min_spec _ _) fun c hc => ?_
    have hc : c.val = ρ.digits n := by rw [hc, hf, hr', Row.digits]; omega
    have cf : c.val ≤ ρ.full := by rw [hc, Row.digits]; omega
    have ca : a.val + c.val ≤ 768 := by rw [hc, Row.digits]; omega
    refine spec_bind (put_group _ d v a c (by omega) (by omega)
      (by rw [g]; exact (Nat.pow_le_pow_right (by omega) cf).trans_lt top) (by omega)) fun y hy => ?_
    refine spec_bind (digit_width_spec hr he c cf) fun w hw => ?_
    refine spec_bind (put_spec hs y w (by rw [hw, hc]; exact s1) (by rw [groupBits_length, s3, hw, hc]; exact s2)) fun t ht => ?_
    step as ⟨a', ha'⟩
    have pos : 0 < c.val := by rw [hc, Row.digits]; omega
    refine ⟨⟨n + 1, lt, by rw [ha', hc, Row.digits, Nat.mul_succ]; omega, ?_⟩, by omega⟩
    rw [Row.groupBits, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have e : part ((nats v.val).map (· % ρ.L)) (ρ.full * n) ρ.full = part ((nats v.val).map (· % ρ.L)) a.val c.val := by
      rw [part, part, show a.val = ρ.full * n by omega, hc, Row.digits, List.take_eq_take_iff]
      simp [hl]
    rw [e, ← hc, ← hw, ← g, ← hy]; exact g ▸ ht
  · rename_i k
    have k : ¬ a.val < 768 := k
    have : n = ρ.groups := by have := (gr n).1; omega
    exact (spec_ok _).2 (this ▸ hs)
theorem digits_put_spec (hr : IsRow x ρ) (he : ¬ ρ.Even) (v : Slice U16) (out : alloc.vec.Vec U8) (hl : v.length = 768)
    (hv : ∀ y ∈ nats v.val, y < ρ.m) (ho : out.length + 960 ≤ Usize.max) :
    digits.put x.grid v out ⦃ r => bytes r.val = bytes out.val ++ ρ.enc (nats v.val) ⦄ := by
  have g := hr.grid_val
  have od := Row.odd hr.1 he
  obtain ⟨l1, l2, -, -, em, -, eh, -⟩ := Row.group_facts od
  have hb := (Row.h_bounds hr.1).2.1
  have hd : (UScalar.cast .U16 x.grid).val = ρ.L := by rw [UScalar.cast_val_eq, g, Nat.mod_eq_of_lt (by show _ < 2 ^ 16; omega)]
  unfold digits.put
  simp only [lift, bind_tc_ok, high_eq]
  refine spec_bind (digit_bits_spec hr he) fun n hn => spec_bind (bits_new_spec n) fun b hb => ?_
  refine spec_bind (put_high _ v out (by omega) hl (by rw [hd, ← em]; exact hv) ho) fun o ho' => ?_
  refine spec_bind (put_low hr he _ hd v hl b (hn ▸ hb)) fun t ht => ?_
  have lo : o.val.length = out.val.length + 384 := by
    have := congrArg List.length ho'
    have hl : v.val.length = 768 := hl
    simpa [pack_length, hl] using this
  have room := ht.room
  have ho : out.val.length + 960 ≤ Usize.max := ho
  refine spec_mono (extend_spec o _ (by rw [deref_val]; omega)) fun r h => ?_
  rw [h, bytes_append, deref_val, ho', ht.full (by rw [groupBits_length, group_bits od]), hd, Row.enc, if_neg he, List.append_assoc]
  rfl
end Refine.Ogive
