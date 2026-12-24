import Refine.SeedEngine.Proof.Relay.Base
import Refine.SeedEngine.Proof.Relay.ShortSums
import Refine.SeedEngine.Proof.Prime.Bytes
import Refine.SeedEngine.Proof.Wide
import Refine.SeedEngine.Proof.Large
/-! # The coordinator: sums -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Relay
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Codes
open Common (Bytes)

/-- The running sum holds the vector v, in a plain ring. -/
def Sums (ring : Ring) (count : ℕ) (s : relay.Sum) (v : Vec) : Prop :=
  if ring = .Bit ∨ ring = .K then decode ring count (bytes s.bytes.val) = some v
  else s.values.val.length = (if ring = .F then 11 * count else count) ∧ Red s.values.val ∧ v = ofWords (ring = .F) count (nats s.values.val)

/-- A loop that changes place i at turn i. -/
theorem each_loop {T : Type} [Inhabited T] (body : Span × Slice T → Result (ControlFlow (Span × Slice T) (Slice T))) (Q : ℕ → T → Prop)
    (b : Usize) (s : Slice T) (hb : b.val = s.val.length)
    (hs : ∀ (i : Usize) it it' (x : Slice T) (h : i.val < x.val.length), nextOf it = ok (some i, it') → i.val < b.val → x.val[i.val] = s.val[i.val]! →
      body (it, x) ⦃ r => ∃ v, Q i.val v ∧ r = .cont (it', x.set i v) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ r => r.val.length = s.val.length ∧ ∀ i < s.val.length, Q i r.val[i]! ⦄ := by
  refine index_loop body (fun k x => x.val.length = s.val.length ∧ (∀ j < k, Q j x.val[j]!) ∧ ∀ j, k ≤ j → x.val[j]! = s.val[j]!) _ _ b s
    (by simp) ⟨rfl, by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h0, h1, h2⟩
    have hl : i.val < x.val.length := by omega
    refine spec_mono (hs i it it' x hl e hi (by rw [← h2 _ le_rfl, getElem!_pos])) ?_
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨_, rfl, by simpa using h0, fun j hj => ?_, fun j hj => ?_⟩
    · by_cases c : j = i.val
      · subst c; simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hl] using hv
      · have := h1 j (by omega)
        simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)] using this
    · have c : i.val ≠ j := by omega
      have := h2 j (by omega)
      simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne c] using this
  · rintro it it' x e ⟨h0, h1, -⟩
    exact spec_mono (hd it it' x e) fun _ h => ⟨x, h, h0, hb ▸ h1⟩

theorem add_bytes_spec (sum part : Slice U8) (h : sum.val.length = part.val.length) :
    relay.add_bytes sum part ⦃ r => bytes r.val = xorBytes (bytes sum.val) (bytes part.val) ⦄ := by
  unfold relay.add_bytes relay.add_bytes_loop
  refine spec_mono (each_loop _ (fun i v => v = sum.val[i]! ^^^ part.val[i]!) _ sum (by simp [h]) ?_ ?_) ?_
  · intro i it it' x hx e hi ex
    have hi : i.val < part.val.length := by simpa using hi
    simp only [relay.add_bytes_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    simp only [lift, bind_tc_ok]
    refine spec_bind (Slice.update_spec x i _ hx) fun y hy => (spec_ok _).2 ?_
    rw [hy, ha, hb, ex, getElem!_pos part.val _ hi]
  · intro it it' x e
    simp only [relay.add_bytes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rintro r ⟨h1, h2⟩
    refine List.ext_getElem (by simp [xorBytes, h1, h]) fun i a b => ?_
    have a : i < r.val.length := by simpa using a
    have := h2 i (h1 ▸ a)
    rw [getElem!_pos r.val _ a, getElem!_pos sum.val _ (h1 ▸ a), getElem!_pos part.val _ (h ▸ h1 ▸ a)] at this
    refine Fin.ext ?_
    have lt : (sum.val[i]'(h1 ▸ a)).val ^^^ (part.val[i]'(h ▸ h1 ▸ a)).val < 2 ^ 8 := Nat.xor_lt_two_pow (byte _).isLt (byte _).isLt
    simp only [bytes, xorBytes, List.getElem_map, List.getElem_zipWith, byte_val, this, UScalar.val_xor, Fin.val_ofNat]
    exact (Nat.mod_eq_of_lt lt).symm
theorem add_residues_spec (sum values : Slice U32) (h : sum.val.length = values.val.length) (h1 : Red sum.val) (h2 : Red values.val) :
    relay.add_residues sum values ⦃ r => Red r.val ∧ nats r.val = addWords (nats sum.val) (nats values.val) ⦄ := by
  unfold relay.add_residues relay.add_residues_loop
  refine spec_mono (each_loop _ (fun i v => v.val = ((sum.val[i]!).val + (values.val[i]!).val) % q) _ sum (by simp [h]) ?_ ?_) ?_
  · intro i it it' x hx e hi ex
    have hi : i.val < values.val.length := by simpa using hi
    simp only [relay.add_residues_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have ea : a = sum.val[i.val]! := by rw [ha, ex]
    have eb : b = values.val[i.val]! := by rw [hb, getElem!_pos values.val _ hi]
    step with addQ_spec a b (Residue.isQ_self (ea ▸ Residue.red_get h1 _)) (Residue.isQ_self (eb ▸ Residue.red_get h2 _)) as ⟨c, hc⟩
    obtain ⟨c1, c2⟩ := hc
    refine spec_bind (Slice.update_spec x i _ hx) fun y hy => (spec_ok _).2 ?_
    refine ⟨c, ?_, by rw [hy]⟩
    rw [← ea, ← eb, ← Nat.mod_eq_of_lt c1]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 (by push_cast; exact c2)
  · intro it it' x e
    simp only [relay.add_residues_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rintro r ⟨l, hq⟩
    refine ⟨Residue.red_of fun i hi => (hq i (l ▸ hi)) ▸ Nat.mod_lt _ (by norm_num), ?_⟩
    refine List.ext_getElem (by simp [addWords, l, h]) fun i a b => ?_
    have a : i < r.val.length := by simpa using a
    have := hq i (l ▸ a)
    rw [getElem!_pos r.val _ a, getElem!_pos sum.val _ (l ▸ a), getElem!_pos values.val _ (h ▸ l ▸ a)] at this
    simp only [nats, addWords, List.getElem_map, List.getElem_zipWith, this]
/-- The test on the fill bits of the last byte. -/
theorem fill_clear {b : List U8} {c : ℕ} (hl : b.length = (c + 7) / 8) :
    number (bytes b) < 2 ^ c ↔ c % 8 = 0 ∨ (b[c / 8]!).val >>> (c % 8) = 0 := by
  have lt := Take.number_lt' b
  by_cases h : c % 8 = 0
  · simp only [h, true_or, iff_true]
    rwa [show 8 * b.length = c by omega] at lt
  · have hi : c / 8 < b.length := by omega
    have top : number (bytes b) / 2 ^ (8 * (c / 8)) < 2 ^ 8 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
      rwa [show 8 * b.length = 8 + 8 * (c / 8) by omega] at lt
    rw [getElem!_pos b _ hi, Take.byte_digit b _ hi, Nat.mod_eq_of_lt top, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add,
      show 8 * (c / 8) + c % 8 = c by omega, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]
    simp [h]
theorem red_nats {l : List U32} : Red l ↔ ∀ x ∈ nats l, x < q := by simp [Red, nats]
variable (W : Words64) {ring : Ring} (hr : PlainRing ring)
include W hr
theorem new_spec (count : Usize) (hc : count.val < cap) : relay.Sum.new ring count ⦃ s => Sums ring count.val s (.zero ring count.val) ⦄ := by
  have M := umax W
  rw [cap_eq] at hc
  have z (n : ℕ) : bytes (List.replicate n 0#u8) = List.replicate n 0 := by rw [bytes, List.map_replicate]; rfl
  have z' (n : ℕ) : nats (List.replicate n 0#u32) = List.replicate n 0 := by simp [nats]
  have red (n : ℕ) : Red (List.replicate n 0#u32) := fun x hx => by rw [List.eq_of_mem_replicate hx]; decide
  unfold relay.Sum.new
  rcases hr with rfl | rfl | rfl | rfl <;> dsimp only
  · step with ringBytes_spec W .Bit count okBit (by omega) as ⟨n, hn⟩
    step with fromElem_spec core.clone.CloneU8 0#u8 rfl as ⟨v, hv⟩
    simp only [Sums, true_or, if_true, hv, z, hn]
    exact decode_zeros (.inl rfl) _
  · step with fromElem_spec core.clone.CloneU32 0#u32 rfl as ⟨v, hv⟩
    simp only [Sums, reduceCtorEq, or_self, if_false, hv, z', List.length_replicate, true_and, decide_false]
    exact ⟨red _, (ofWords_zeros false _).symm⟩
  · step with ringBytes_spec W .K count okK (by omega) as ⟨n, hn⟩
    step with fromElem_spec core.clone.CloneU8 0#u8 rfl as ⟨v, hv⟩
    simp only [Sums, or_true, if_true, hv, z, hn]
    exact decode_zeros (.inr rfl) _
  · step as ⟨n, hn⟩
    step with fromElem_spec core.clone.CloneU32 0#u32 rfl as ⟨v, hv⟩
    simp only [Sums, reduceCtorEq, or_self, if_false, if_true, hv, z', List.length_replicate, hn, true_and, decide_true]
    exact ⟨red _, (ofWords_zeros true _).symm⟩
omit hr in
theorem add_words (s : relay.Sum) (whole : Bool) (count : Usize) (part : Slice U8) (hc : count.val < cap)
    (h1 : s.values.val.length = if whole then 11 * count.val else count.val) (h2 : Red s.values.val) :
    (do let (s0, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut s.values)
        let r ← wire.take_ring part whole count
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let s1 := alloc.vec.Vec.deref val
          let s2 ← relay.add_residues s0 s1
          let v := deref_mut_back s2
          ok (core.result.Result.Ok (), { s with values := v })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Abort) residual
          let v := deref_mut_back s0
          ok (r1, { s with values := v })) ⦃ (r : core.result.Result Unit Abort) (s' : relay.Sum) =>
      (r = .Err .Malformed ∧ unpackRing whole count.val (bytes part.val) = none) ∨
      ∃ l, r = .Ok () ∧ unpackRing whole count.val (bytes part.val) = some l ∧ s'.values.val.length = s.values.val.length ∧ Red s'.values.val ∧
        ofWords whole count.val (nats s'.values.val) = (ofWords whole count.val (nats s.values.val)).add (ofWords whole count.val l) ⦄ := by
  rw [cap_eq] at hc
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  step with take_ring_spec W part whole count (by omega) as ⟨r, hr⟩
  rcases Take.cases hr with ⟨rfl, e⟩ | ⟨v, l, rfl, e, hv⟩
  · simp only [branch_err, bind_tc_ok, passed_on]
    exact (spec_ok _).2 (.inl ⟨rfl, e⟩)
  · have hv : nats v.val = l := hv
    obtain ⟨l1, l2, -⟩ := unpackRing_some e
    have lv : v.val.length = s.values.val.length := by rw [h1, ← l1, ← hv, nats_length]
    simp only [branch_ok, bind_tc_ok]
    refine spec_bind (add_residues_spec s.values.slice v.deref (by rw [deref_val]; exact lv.symm) h2 (by rw [deref_val, red_nats, hv]; exact l2)) ?_
    rintro y ⟨y1, y2⟩
    have y2 : nats y.val = addWords (nats s.values.val) l := by rw [y2, deref_val, hv]; rfl
    refine (spec_ok _).2 (.inr ⟨l, rfl, e, ?_, y1, ?_⟩)
    · have := congrArg List.length y2
      simpa [addWords, ← hv, lv] using this
    · rw [← ofWords_add _ _ (by rw [← hv]; simp [lv]), ← y2]; rfl
theorem add_spec (s : relay.Sum) (count : Usize) (part : Slice U8) {v : Vec} (hc : count.val < cap) (h : Sums ring count.val s v)
    (hl : part.val.length = ringBytes ring count.val) : relay.Sum.add s ring count part ⦃ r s' =>
      (r = .Err .Malformed ∧ decode ring count.val (bytes part.val) = none) ∨
      ∃ y, r = .Ok () ∧ decode ring count.val (bytes part.val) = some y ∧ Sums ring count.val s' (v.add y) ⦄ := by
  unfold relay.Sum.add
  rcases hr with rfl | rfl | rfl | rfl <;> dsimp only
  · have h : decode .Bit count.val (bytes s.bytes.val) = some v := by simpa [Sums] using h
    have ls : s.bytes.val.length = part.val.length := by rw [hl, ← length_of_decode (.inl rfl) h, bytes_length]
    simp only [ringBytes] at hl
    have fill := fill_clear hl
    have good (c : number (bytes part.val) < 2 ^ count.val) (x : Slice U8) (ex : x.val = s.bytes.val) {β : Type} (f : Slice U8 → β) (post : β → Prop)
        (hf : ∀ y z, decode .Bit count.val (bytes part.val) = some z → decode .Bit count.val (bytes y.val) = some (v.add z) → post (f y)) :
        (do let y ← relay.add_bytes x part; ok (f y)) ⦃ post ⦄ := by
      refine spec_bind (add_bytes_spec x part (by rw [ex, ls])) fun y hy => (spec_ok _).2 ?_
      have d : decode .Bit count.val (bytes part.val) = some (bitsOf count.val (number (bytes part.val))) := by
        simp [decode, unpackBits, hl, c]
      exact hf y _ d (by rw [hy, ex]; exact decode_xor (.inl rfl) h d)
    simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok, relay.add_bits, bind_assoc]
    step as ⟨b, hb⟩
    split
    · rename_i c
      simp only [bind_assoc, bind_tc_ok]
      refine good (fill.2 (.inl (by simpa [c] using hb))) _ rfl _ _ fun y z d e => .inr ⟨z, rfl, d, by simpa [Sums] using e⟩
    · rename_i c
      have c : count.val % 8 ≠ 0 := by simpa [c] using hb
      simp only [bind_assoc]
      step as ⟨i, hi⟩
      step as ⟨a, ha⟩
      step as ⟨j, hj⟩
      step as ⟨t, ht, _⟩
      have et : t.val = (part.val[count.val / 8]!).val >>> (count.val % 8) := by
        rw [ht, hj, ha, getElem!_pos part.val _ (by omega)]; simp only [hi]
      split
      · rename_i d
        have d : t.val ≠ 0 := by simpa [nums] using d
        simp only [bind_tc_ok]
        refine (spec_ok _).2 (.inl ⟨rfl, ?_⟩)
        have : ¬ number (bytes part.val) < 2 ^ count.val := fun x => (fill.1 x).elim c (et ▸ d)
        simp [decode, unpackBits, this]
      · rename_i d
        have d : t.val = 0 := by simpa [nums] using d
        simp only [bind_assoc, bind_tc_ok]
        refine good (fill.2 (.inr (et ▸ d))) _ rfl _ _ fun y z d e => .inr ⟨z, rfl, d, by simpa [Sums] using e⟩
  · simp only [Sums, reduceCtorEq, or_self, if_false, decide_false] at h ⊢
    obtain ⟨h1, h2, rfl⟩ := h
    refine spec_mono (add_words W s false count part hc h1 h2) ?_
    rintro ⟨r, s'⟩ (⟨e1, e2⟩ | ⟨l, e1, e2, e3, e4, e5⟩)
    · exact .inl ⟨e1, by rw [decode_residue, e2]; rfl⟩
    · exact .inr ⟨_, e1, by rw [decode_residue, e2]; rfl, e3.trans h1, e4, e5.symm⟩
  · have h : decode .K count.val (bytes s.bytes.val) = some v := by simpa [Sums] using h
    have ls : s.bytes.val.length = part.val.length := by rw [hl, ← length_of_decode (.inr (.inr (.inl rfl))) h, bytes_length]
    simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
    refine spec_bind (add_bytes_spec s.bytes.slice part ls) fun y hy => (spec_ok _).2 ?_
    obtain ⟨z, d⟩ : ∃ z, decode .K count.val (bytes part.val) = some z := ⟨_, by simp only [decode]; exact if_pos (by simpa [ringBytes] using hl)⟩
    refine .inr ⟨z, rfl, d, ?_⟩
    have := decode_xor (.inr rfl) h d
    have hy : bytes y.val = xorBytes (bytes s.bytes.val) (bytes part.val) := hy
    simpa [Sums, hy] using this
  · simp only [Sums, reduceCtorEq, or_self, if_false, if_true, decide_true] at h ⊢
    obtain ⟨h1, h2, rfl⟩ := h
    refine spec_mono (add_words W s true count part hc h1 h2) ?_
    rintro ⟨r, s'⟩ (⟨e1, e2⟩ | ⟨l, e1, e2, e3, e4, e5⟩)
    · exact .inl ⟨e1, by rw [decode_F, e2]; rfl⟩
    · exact .inr ⟨_, e1, by rw [decode_F, e2]; rfl, e3.trans h1, e4, e5.symm⟩
theorem encode_spec (s : relay.Sum) {count : ℕ} {v : Vec} (hc : count < cap) (h : Sums ring count s v) :
    relay.Sum.encode s ring ⦃ b => decode ring count (bytes b.val) = some v ⦄ := by
  rw [cap_eq] at hc
  unfold relay.Sum.encode
  rcases hr with rfl | rfl | rfl | rfl <;> dsimp only
  · simpa [Sums] using h
  · simp only [Sums, reduceCtorEq, or_self, if_false, decide_false] at h
    obtain ⟨h1, h2, rfl⟩ := h
    refine spec_mono (put_ring_spec W _ _ false (by simp) (by simp; omega) (by simpa using h2)) fun b hb => ?_
    rw [hb, decode_residue]
    simp [unpackRing_packRing (whole := false) (c := count) (by simpa using h1) (red_nats.1 h2)]
  · simpa [Sums] using h
  · simp only [Sums, reduceCtorEq, or_self, if_false, if_true, decide_true] at h
    obtain ⟨h1, h2, rfl⟩ := h
    refine spec_mono (put_ring_spec W _ _ true (by simp) (by simp; omega) (by simpa using h2)) fun b hb => ?_
    rw [hb, decode_F]
    simp [unpackRing_packRing (whole := true) (c := count) (by simpa using h1) (red_nats.1 h2)]
omit hr
/-- The same in all rings. -/
def Adds (ring : Ring) (count : ℕ) (s : relay.Sum) (v : Vec) : Prop := if PlainRing ring then Sums ring count s v else if ShortRing ring then
  s.values.val.length = shortLen ring count ∧ RedS s.values.val ∧ v = ofShort ring count (nats s.values.val) else
  s.wide.val.length = wideLen ring count ∧ ((ring = .P ∨ ring = .Six → RedP s.wide.val) ∧
    (ring = .Large ∨ ring = .Large6 → Large.RedP s.wide.val)) ∧ v = ofWide ring count (nats s.wide.val)
omit W in
theorem add_wide_spec {M : ℕ} {body} (sum values : Slice U64) (h : sum.val.length = values.val.length) (op : U64 → U64 → Result U64)
    (hb : ∀ it x, body (it, x) = do
      let (o, it') ← nextOf it
      match o with
      | none => ok (.done x)
      | some i => do
        let a ← Slice.index_usize x i
        let b ← Slice.index_usize values i
        let c ← op a b
        let s ← Slice.update x i c
        ok (.cont (it', s)))
    (ho : ∀ i < sum.val.length, op sum.val[i]! values.val[i]! ⦃ c => c.val = ((sum.val[i]!).val + (values.val[i]!).val) % M ⦄) :
    loop body ((⟨0#usize, values.len⟩ : Span), sum) ⦃ r => r.val.length = sum.val.length ∧ nats r.val = addMod M (nats sum.val) (nats values.val) ⦄ := by
  refine spec_mono (each_loop _ (fun i v => v.val = ((sum.val[i]!).val + (values.val[i]!).val) % M) _ sum (by simp [h]) ?_ ?_) ?_
  · intro i it it' x hx e hi ex
    have hi : i.val < values.val.length := by simpa using hi
    simp only [hb, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have ea : a = sum.val[i.val]! := by rw [ha, ex]
    have eb : b = values.val[i.val]! := by rw [hb, getElem!_pos values.val _ hi]
    rw [ea, eb]
    refine spec_bind (ho i.val (h ▸ hi)) fun c hc => spec_bind (Slice.update_spec x i _ hx) fun y hy => (spec_ok _).2 ?_
    exact ⟨c, hc, by rw [hy]⟩
  · intro it it' x e
    simp only [hb, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rintro r ⟨l, hq⟩
    refine ⟨l, List.ext_getElem (by simp [addMod, l, h]) fun i a b => ?_⟩
    have a : i < r.val.length := by simpa using a
    have := hq i (l ▸ a)
    rw [getElem!_pos r.val _ a, getElem!_pos sum.val _ (l ▸ a), getElem!_pos values.val _ (h ▸ l ▸ a)] at this
    simp only [nats, addMod, List.getElem_map, List.getElem_zipWith, this]
omit W in
theorem add_numbers_spec (sum values : Slice U64) (h : sum.val.length = values.val.length) : relay.add_numbers sum values
    ⦃ r => r.val.length = sum.val.length ∧ nats r.val = addMod (2 ^ 64) (nats sum.val) (nats values.val) ⦄ :=
  add_wide_spec sum values h (fun a b => lift (core.num.U64.wrapping_add a b)) (fun _ _ => rfl) fun _ _ =>
    (spec_ok _).2 (by simp [U64.size, U64.numBits])
omit W in
theorem add_primes_spec (sum values : Slice U64) (h : sum.val.length = values.val.length) (h1 : RedP sum.val) (h2 : RedP values.val) :
    relay.add_primes sum values ⦃ r => r.val.length = sum.val.length ∧ nats r.val = addMod wideP (nats sum.val) (nats values.val) ⦄ :=
  add_wide_spec sum values h prime.add (fun _ _ => rfl) fun i _ => Pads.prime_add _ _ (redP_get h1 i) (redP_get h2 i)
omit W in
theorem add_large_spec (sum values : Slice U64) (h : sum.val.length = values.val.length) (h1 : Large.RedP sum.val) (h2 : Large.RedP values.val) :
    relay.add_large sum values ⦃ r => r.val.length = sum.val.length ∧ nats r.val = addMod Large.P (nats sum.val) (nats values.val) ⦄ :=
  add_wide_spec sum values h large.add (fun _ _ => rfl) fun i _ => Large.prime_add _ _ (Large.redP_get h1 i) (Large.redP_get h2 i)
omit W in
theorem not_plain {ring : Ring} (h : WideRing ring) : ¬ PlainRing ring := by
  rcases h with ⟨n, rfl | rfl, -⟩ | rfl | rfl | rfl | rfl <;> simp [PlainRing]
omit W in
theorem not_short {ring : Ring} (h : WideRing ring) : ¬ ShortRing ring := by
  rcases h with ⟨n, rfl | rfl, -⟩ | rfl | rfl | rfl | rfl <;> simp [ShortRing]
omit W in
theorem short_not_plain {ring : Ring} (h : ShortRing ring) : ¬ PlainRing ring := by
  rcases h with rfl | rfl <;> simp [PlainRing]
omit W in
theorem add_short_spec (sum values : Slice U32) (h : sum.val.length = values.val.length) (h1 : RedS sum.val) (h2 : RedS values.val) :
    relay.add_short sum values ⦃ r => r.val.length = sum.val.length ∧ RedS r.val ∧ nats r.val = addMod 1021 (nats sum.val) (nats values.val) ⦄ := by
  unfold relay.add_short relay.add_short_loop
  refine spec_mono (each_loop _ (fun i v => v.val = ((sum.val[i]!).val + (values.val[i]!).val) % 1021) _ sum (by simp [h]) ?_ ?_) ?_
  · intro i it it' x hx e hi ex
    have hi : i.val < values.val.length := by simpa using hi
    simp only [relay.add_short_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have ea : a = sum.val[i.val]! := by rw [ha, ex]
    have eb : b = values.val[i.val]! := by rw [hb, getElem!_pos values.val _ hi]
    refine spec_bind (Pads.fp_add a b (ea ▸ redS_get h1 _) (eb ▸ redS_get h2 _)) fun c hc => ?_
    refine spec_bind (Slice.update_spec x i _ hx) fun y hy => (spec_ok _).2 ?_
    exact ⟨c, by rw [← ea, ← eb]; exact hc, by rw [hy]⟩
  · intro it it' x e
    simp only [relay.add_short_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rintro r ⟨l, hq⟩
    refine ⟨l, redS_of fun i hi => (hq i (l ▸ hi)) ▸ Nat.mod_lt _ (by norm_num), ?_⟩
    refine List.ext_getElem (by simp [addMod, l, h]) fun i a b => ?_
    have a : i < r.val.length := by simpa using a
    have := hq i (l ▸ a)
    rw [getElem!_pos r.val _ a, getElem!_pos sum.val _ (l ▸ a), getElem!_pos values.val _ (h ▸ l ▸ a)] at this
    simp only [nats, addMod, List.getElem_map, List.getElem_zipWith, this]
theorem add_shorts (s : relay.Sum) (part : Slice U8) (hs : s.values.val.length < 2 ^ 56) (h2 : RedS s.values.val) :
    (do let r ← fp.take part (alloc.vec.Vec.len s.values)
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (s0, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut s.values)
          let s1 := alloc.vec.Vec.deref val
          let s2 ← relay.add_short s0 s1
          let v := deref_mut_back s2
          ok (core.result.Result.Ok (), { s with values := v })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Abort) residual
          ok (r1, s)) ⦃ (r : core.result.Result Unit Abort) (s' : relay.Sum) =>
      (r = .Err .Malformed ∧ unpackS s.values.val.length (bytes part.val) = none) ∨
      ∃ l, r = .Ok () ∧ unpackS s.values.val.length (bytes part.val) = some l ∧ l.length = s.values.val.length ∧
        s'.values.val.length = s.values.val.length ∧ RedS s'.values.val ∧ nats s'.values.val = addMod 1021 (nats s.values.val) l ⦄ := by
  refine spec_bind (fp.take_spec W part _ (by simpa using hs)) fun r hr => ?_
  rw [vec_len_val] at hr
  rcases Take.cases hr with ⟨rfl, e⟩ | ⟨v, l, rfl, e, hv⟩
  · simp only [branch_err, bind_tc_ok, passed_on]
    exact (spec_ok _).2 (.inl ⟨rfl, e⟩)
  · have hv : nats v.val = l := hv
    obtain ⟨ll, l2⟩ := unpackS_facts e
    simp only [branch_ok, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (add_short_spec s.values.slice v.deref (by rw [deref_val, ← nats_length v.val, hv]; exact ll.symm) h2
      (by rw [deref_val, redS_nats, hv]; exact l2)) ?_
    rintro y ⟨y1, y3, y2⟩
    exact (spec_ok _).2 (.inr ⟨l, rfl, e, ll, y1, y3, by rw [deref_val, hv] at y2; exact y2⟩)
theorem news_spec (hr : RingOk ring) (count : Usize) (hc : count.val < cap) :
    relay.Sum.new ring count ⦃ s => Adds ring count.val s (.zero ring count.val) ⦄ := by
  rcases hr with hr | hr | hr
  · simpa only [Adds, if_pos hr] using new_spec W hr count hc
  swap
  · have M := umax W
    rw [cap_eq] at hc
    have done (v : alloc.vec.Vec U32) (hv : v.val = List.replicate (shortLen ring count.val) 0#u32) (a b) :
        Adds ring count.val ⟨a, v, b⟩ (.zero ring count.val) := by
      rw [Adds, if_neg (short_not_plain hr), if_pos hr]
      refine ⟨by simp [hv], fun x hx => by rw [hv] at hx; rw [List.eq_of_mem_replicate hx]; decide, ?_⟩
      rw [← ofShort_zeros hr, hv]; simp [nats]
    unfold relay.Sum.new
    rcases hr with rfl | rfl <;> dsimp only
    · step with fromElem_spec core.clone.CloneU32 0#u32 rfl as ⟨v, hv⟩
      exact done v hv _ _
    · step as ⟨k, hk⟩
      step with fromElem_spec core.clone.CloneU32 0#u32 rfl as ⟨v, hv⟩
      exact done v (by rw [hv, hk]; rfl) _ _
  have M := umax W
  rw [cap_eq] at hc
  have done (v : alloc.vec.Vec U64) (hv : v.val = List.replicate (wideLen ring count.val) 0#u64) (a b) :
      Adds ring count.val ⟨a, b, v⟩ (.zero ring count.val) := by
    rw [Adds, if_neg (not_plain hr), if_neg (not_short hr)]
    refine ⟨by simp [hv], ⟨fun _ x hx => by rw [hv] at hx; rw [List.eq_of_mem_replicate hx]; exact wideP_pos,
      fun _ x hx => by rw [hv] at hx; rw [List.eq_of_mem_replicate hx]; exact Large.P_pos⟩, ?_⟩
    rw [← ofWide_zeros hr, hv]; simp [nats]
  unfold relay.Sum.new
  rcases hr with ⟨n, rfl | rfl, -⟩ | rfl | rfl | rfl | rfl <;> dsimp only
  · step with fromElem_spec core.clone.CloneU64 0#u64 rfl as ⟨v, hv⟩
    exact done v hv _ _
  · step as ⟨k, hk⟩
    step with fromElem_spec core.clone.CloneU64 0#u64 rfl as ⟨v, hv⟩
    exact done v (by rw [hv, hk]; rfl) _ _
  · step with fromElem_spec core.clone.CloneU64 0#u64 rfl as ⟨v, hv⟩
    exact done v hv _ _
  · step as ⟨k, hk⟩
    step with fromElem_spec core.clone.CloneU64 0#u64 rfl as ⟨v, hv⟩
    exact done v (by rw [hv, hk]; rfl) _ _
  · step with fromElem_spec core.clone.CloneU64 0#u64 rfl as ⟨v, hv⟩
    exact done v hv _ _
  · step as ⟨k, hk⟩
    step with fromElem_spec core.clone.CloneU64 0#u64 rfl as ⟨v, hv⟩
    exact done v (by rw [hv, hk]; rfl) _ _
theorem add_bits_wide (s : relay.Sum) (n : Usize) (part : Slice U8) (hn : n.val ≤ 41) (hs : s.wide.val.length < 2 ^ 56) :
    (do let r ← wire.take_wide part (alloc.vec.Vec.len s.wide) n
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (s0, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut s.wide)
          let s1 := alloc.vec.Vec.deref val
          let s2 ← relay.add_numbers s0 s1
          let v := deref_mut_back s2
          ok (core.result.Result.Ok (), { s with wide := v })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Abort) residual
          ok (r1, s)) ⦃ (r : core.result.Result Unit Abort) (s' : relay.Sum) =>
      (r = .Err .Malformed ∧ unpack n.val s.wide.val.length (bytes part.val) = none) ∨
      ∃ l, r = .Ok () ∧ unpack n.val s.wide.val.length (bytes part.val) = some l ∧ l.length = s.wide.val.length ∧
        s'.wide.val.length = s.wide.val.length ∧ nats s'.wide.val = addMod (2 ^ 64) (nats s.wide.val) l ⦄ := by
  refine spec_bind (take_wide_spec W part _ n (by simpa using hs) (by omega)) fun r hr => ?_
  rw [vec_len_val] at hr
  rcases Take.cases hr with ⟨rfl, e⟩ | ⟨v, l, rfl, e, hv⟩
  · simp only [branch_err, bind_tc_ok, passed_on]
    exact (spec_ok _).2 (.inl ⟨rfl, e⟩)
  · have hv : nats v.val = l := hv
    have ll := (unpack_some e).2.1
    simp only [branch_ok, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (add_numbers_spec s.wide.slice v.deref (by rw [deref_val, ← nats_length v.val, hv]; exact ll.symm)) ?_
    rintro y ⟨y1, y2⟩
    exact (spec_ok _).2 (.inr ⟨l, rfl, e, ll, y1, by rw [deref_val, hv] at y2; exact y2⟩)
theorem add_primes_wide (s : relay.Sum) (whole : Bool) (count : Usize) (part : Slice U8) (hc : count.val < cap)
    (h1 : s.wide.val.length = if whole then 6 * count.val else count.val) (h2 : RedP s.wide.val) :
    (do let (s0, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut s.wide)
        let r ← prime.take_ring part whole count
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let s1 := alloc.vec.Vec.deref val
          let s2 ← relay.add_primes s0 s1
          let v := deref_mut_back s2
          ok (core.result.Result.Ok (), { s with wide := v })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Abort) residual
          let v := deref_mut_back s0
          ok (r1, { s with wide := v })) ⦃ (r : core.result.Result Unit Abort) (s' : relay.Sum) =>
      (r = .Err .Malformed ∧ unpackPrimes whole count.val (bytes part.val) = none) ∨
      ∃ l, r = .Ok () ∧ unpackPrimes whole count.val (bytes part.val) = some l ∧ l.length = s.wide.val.length ∧
        s'.wide.val.length = s.wide.val.length ∧ RedP s'.wide.val ∧ nats s'.wide.val = addMod wideP (nats s.wide.val) l ⦄ := by
  rw [cap_eq] at hc
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  refine spec_bind (take_ringP_spec W part whole count (by omega)) fun r hr => ?_
  rcases Take.cases hr with ⟨rfl, e⟩ | ⟨v, l, rfl, e, hv⟩
  · simp only [branch_err, bind_tc_ok, passed_on]
    exact (spec_ok _).2 (.inl ⟨rfl, e⟩)
  · have hv : nats v.val = l := hv
    obtain ⟨-, l1, l2, -⟩ := unpackPrimes_some e
    have ll : l.length = s.wide.val.length := l1.trans h1.symm
    simp only [branch_ok, bind_tc_ok]
    refine spec_bind (add_primes_spec s.wide.slice v.deref (by rw [deref_val, ← nats_length v.val, hv]; exact ll.symm) h2
      (by rw [deref_val]; exact redP_of_nats (hv ▸ l2))) ?_
    rintro y ⟨y1, y2⟩
    have y2 : nats y.val = addMod wideP (nats s.wide.val) l := by rw [deref_val, hv] at y2; exact y2
    refine (spec_ok _).2 (.inr ⟨l, rfl, e, ll, y1, redP_of_nats fun x hx => ?_, y2⟩)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (show x ∈ addMod wideP (nats s.wide.val) l from y2 ▸ hx)
    simp only [addMod, List.getElem_zipWith]
    exact Nat.mod_lt _ wideP_pos
theorem add_large_wide (s : relay.Sum) (part : Slice U8) (hs : s.wide.val.length < 2 ^ 56) (h2 : Large.RedP s.wide.val) :
    (do let r ← large.take part (alloc.vec.Vec.len s.wide)
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (s0, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut s.wide)
          let s1 := alloc.vec.Vec.deref val
          let s2 ← relay.add_large s0 s1
          let v := deref_mut_back s2
          ok (core.result.Result.Ok (), { s with wide := v })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Abort) residual
          ok (r1, s)) ⦃ (r : core.result.Result Unit Abort) (s' : relay.Sum) =>
      (r = .Err .Malformed ∧ Large.unpackP s.wide.val.length (bytes part.val) = none) ∨
      ∃ l, r = .Ok () ∧ Large.unpackP s.wide.val.length (bytes part.val) = some l ∧ l.length = s.wide.val.length ∧
        s'.wide.val.length = s.wide.val.length ∧ Large.RedP s'.wide.val ∧ nats s'.wide.val = addMod Large.P (nats s.wide.val) l ⦄ := by
  refine spec_bind (Large.takeP_spec W part _ (by simpa using hs)) fun r hr => ?_
  rw [vec_len_val] at hr
  rcases Take.cases hr with ⟨rfl, e⟩ | ⟨v, l, rfl, e, hv⟩
  · simp only [branch_err, bind_tc_ok, passed_on]
    exact (spec_ok _).2 (.inl ⟨rfl, e⟩)
  · have hv : nats v.val = l := hv
    obtain ⟨-, ll, l2, -⟩ := unpackLarge_some e
    simp only [branch_ok, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (add_large_spec s.wide.slice v.deref (by rw [deref_val, ← nats_length v.val, hv]; exact ll.symm) h2
      (by rw [deref_val]; exact Large.redP_of_nats (hv ▸ l2))) ?_
    rintro y ⟨y1, y2⟩
    have y2 : nats y.val = addMod Large.P (nats s.wide.val) l := by rw [deref_val, hv] at y2; exact y2
    refine (spec_ok _).2 (.inr ⟨l, rfl, e, ll, y1, Large.redP_of_nats fun x hx => ?_, y2⟩)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (show x ∈ addMod Large.P (nats s.wide.val) l from y2 ▸ hx)
    simp only [addMod, List.getElem_zipWith]
    exact Nat.mod_lt _ Large.P_pos
theorem adds_spec (hr : RingOk ring) (s : relay.Sum) (count : Usize) (part : Slice U8) {v : Vec} (hc : count.val < cap)
    (h : Adds ring count.val s v) (hl : part.val.length = ringBytes ring count.val) : relay.Sum.add s ring count part ⦃ r s' =>
      (r = .Err .Malformed ∧ decode ring count.val (bytes part.val) = none) ∨
      ∃ y, r = .Ok () ∧ decode ring count.val (bytes part.val) = some y ∧ Adds ring count.val s' (v.add y) ⦄ := by
  rcases hr with hr | hr | hr
  · simp only [Adds, if_pos hr] at h ⊢
    exact add_spec W hr s count part hc h hl
  swap
  · simp only [Adds, if_neg (short_not_plain hr), if_pos hr] at h ⊢
    obtain ⟨h1, h2, rfl⟩ := h
    have c := cap_eq ▸ hc
    have key := add_shorts W s part (by have := shortLen_le ring count.val; omega) h2
    rw [decode_short hr, ← h1]
    unfold relay.Sum.add
    have add := @ofShort_add ring hr count.val
    rcases hr with rfl | rfl <;> refine spec_mono key ?_ <;> rintro ⟨r, s'⟩ (⟨e1, e2⟩ | ⟨l, e1, e2, e3, e4, e5, e6⟩)
    all_goals first
      | exact .inl ⟨e1, by rw [e2]; rfl⟩
      | exact .inr ⟨_, e1, by rw [e2]; rfl, e4, e5, by rw [e6, add (by simp [e3])]⟩
  simp only [Adds, if_neg (not_plain hr), if_neg (not_short hr)] at h ⊢
  obtain ⟨h1, ⟨h2, h3⟩, rfl⟩ := h
  have c := cap_eq ▸ hc
  unfold relay.Sum.add
  rcases hr with ⟨n, rfl | rfl, -, hn⟩ | rfl | rfl | rfl | rfl <;> dsimp only <;> simp only [wideLen] at h1
  · refine spec_mono (add_bits_wide W s n part hn (by omega)) ?_
    rintro ⟨r, s'⟩ (⟨e1, e2⟩ | ⟨l, e1, e2, e3, e4, e5⟩)
    · exact .inl ⟨e1, by rw [decode_Z, ← h1, e2]; rfl⟩
    · exact .inr ⟨_, e1, by rw [decode_Z, ← h1, e2]; rfl, e4.trans h1, by simp, by rw [e5, ofZ_add n (by omega), h1]⟩
  · refine spec_mono (add_bits_wide W s n part hn (by omega)) ?_
    rintro ⟨r, s'⟩ (⟨e1, e2⟩ | ⟨l, e1, e2, e3, e4, e5⟩)
    · exact .inl ⟨e1, by rw [decode_L, ← h1, e2]; rfl⟩
    · exact .inr ⟨_, e1, by rw [decode_L, ← h1, e2]; rfl, e4.trans h1, by simp, by rw [e5, ofL_add n (by omega) _ (by simp [e3])]⟩
  · refine spec_mono (add_primes_wide W s false count part hc h1 (h2 (.inl rfl))) ?_
    rintro ⟨r, s'⟩ (⟨e1, e2⟩ | ⟨l, e1, e2, e3, e4, e5, e6⟩)
    · exact .inl ⟨e1, by rw [decode_P', e2]; rfl⟩
    · exact .inr ⟨_, e1, by rw [decode_P', e2]; rfl, e4.trans h1, ⟨fun _ => e5, by simp⟩, by rw [e6, ofP_add]⟩
  · refine spec_mono (add_primes_wide W s true count part hc h1 (h2 (.inr rfl))) ?_
    rintro ⟨r, s'⟩ (⟨e1, e2⟩ | ⟨l, e1, e2, e3, e4, e5, e6⟩)
    · exact .inl ⟨e1, by rw [decode_Six, e2]; rfl⟩
    · exact .inr ⟨_, e1, by rw [decode_Six, e2]; rfl, e4.trans h1, ⟨fun _ => e5, by simp⟩, by rw [e6, ofSix_add _ (by simp [e3])]⟩
  · refine spec_mono (add_large_wide W s part (by omega) (h3 (.inl rfl))) ?_
    rintro ⟨r, s'⟩ (⟨e1, e2⟩ | ⟨l, e1, e2, e3, e4, e5, e6⟩)
    · exact .inl ⟨e1, by rw [decode_Large', ← h1, e2]; rfl⟩
    · exact .inr ⟨_, e1, by rw [decode_Large', ← h1, e2]; rfl, e4.trans h1, ⟨by simp, fun _ => e5⟩, by rw [e6, ofLarge_add, h1]⟩
  · refine spec_mono (add_large_wide W s part (by omega) (h3 (.inr rfl))) ?_
    rintro ⟨r, s'⟩ (⟨e1, e2⟩ | ⟨l, e1, e2, e3, e4, e5, e6⟩)
    · exact .inl ⟨e1, by rw [decode_Large6, ← h1, e2]; rfl⟩
    · exact .inr ⟨_, e1, by rw [decode_Large6, ← h1, e2]; rfl, e4.trans h1, ⟨by simp, fun _ => e5⟩, by rw [e6, ofLarge6_add _ (by simp [e3])]⟩
theorem encodes_spec (hr : RingOk ring) (s : relay.Sum) {count : ℕ} {v : Vec} (hc : count < cap) (h : Adds ring count s v) :
    relay.Sum.encode s ring ⦃ b => decode ring count (bytes b.val) = some v ⦄ := by
  rcases hr with hr | hr | hr
  · simp only [Adds, if_pos hr] at h
    exact encode_spec W hr s hc h
  swap
  · simp only [Adds, if_neg (short_not_plain hr), if_pos hr] at h
    obtain ⟨h1, h2, rfl⟩ := h
    rw [cap_eq] at hc
    have key : wire.put_values (alloc.vec.Vec.new U8) s.values.deref 10#usize ⦃ b =>
        decode ring count (bytes b.val) = some (ofShort ring count (nats s.values.val)) ⦄ := by
      refine spec_mono (put_values_spec W _ _ _ (by simp) (by have := shortLen_le ring count; rw [deref_val]; omega) (by simp) fun w hw =>
        (h2 w (by simpa using hw)).trans (by show _ < 2 ^ 10; norm_num)) fun b hb => ?_
      have := unpackS_pack (redS_nats.1 h2)
      rw [nats_length, h1] at this
      rw [hb, deref_val, decode_short hr]; simp [this]
    unfold relay.Sum.encode
    rcases hr with rfl | rfl <;> exact key
  simp only [Adds, if_neg (not_plain hr), if_neg (not_short hr)] at h
  obtain ⟨h1, ⟨h2, h3⟩, rfl⟩ := h
  rw [cap_eq] at hc
  have ln : (nats s.wide.val).length = wideLen ring count := by simpa using h1
  unfold relay.Sum.encode
  rcases hr with ⟨n, rfl | rfl, -, hn⟩ | rfl | rfl | rfl | rfl <;> dsimp only <;> simp only [wideLen] at h1 ln
  · refine spec_mono (put_wide_spec W _ _ n (by simp) (by rw [deref_val]; omega) (by omega)) fun b hb => ?_
    have := unpack_pack (mods_lt n.val (nats s.wide.val))
    rw [List.length_map, ln] at this
    rw [hb, deref_val, decode_Z, ← ofZ_mod]; simp [this]
  · refine spec_mono (put_wide_spec W _ _ n (by simp) (by rw [deref_val]; omega) (by omega)) fun b hb => ?_
    have := unpack_pack (mods_lt n.val (nats s.wide.val))
    rw [List.length_map, ln] at this
    rw [hb, deref_val, decode_L, ← ofL_mod]; simp [this]
  · refine spec_mono (put_ringP_spec W _ _ false (by simp) (by rw [deref_val]; omega) (by rw [deref_val]; exact h2 (.inl rfl))) fun b hb => ?_
    rw [hb, deref_val, decode_P']
    simp [unpackPrimes_pack (whole := false) (c := count) ln (natsP_lt (h2 (.inl rfl)))]
  · refine spec_mono (put_ringP_spec W _ _ true (by simp) (by rw [deref_val]; omega) (by rw [deref_val]; exact h2 (.inr rfl))) fun b hb => ?_
    rw [hb, deref_val, decode_Six]
    simp [unpackPrimes_pack (whole := true) (c := count) ln (natsP_lt (h2 (.inr rfl)))]
  · refine spec_mono (Large.putP_spec W _ _ (by simp) (by rw [deref_val]; omega) (by rw [deref_val]; exact h3 (.inl rfl))) fun b hb => ?_
    have := unpackLarge_pack (Large.natsP_lt (h3 (.inl rfl)))
    rw [ln] at this
    rw [hb, deref_val, decode_Large']; simp [this]
  · refine spec_mono (Large.putP_spec W _ _ (by simp) (by rw [deref_val]; omega) (by rw [deref_val]; exact h3 (.inr rfl))) fun b hb => ?_
    have := unpackLarge_pack (Large.natsP_lt (h3 (.inr rfl)))
    rw [ln] at this
    rw [hb, deref_val, decode_Large6]; simp [this]
theorem summed_spec (s : Step) (m : Messages) (parts : Slice (Usize × Usize)) (h : Sized s) (hs : sent s = ringBytes s.ring s.count.val)
    (hl : Lie m parts.val (sent s)) : relay.summed s m parts ⦃ r => Matches (fun a v => decode s.ring s.count.val (bytes a.val) = some v) r
      (orElse .Malformed (sumOf s.ring s.count.val ((lifted m parts.val (sent s)).map (·.2)))) ⦄ := by
  have M := umax W
  unfold relay.summed
  step with stepSent_spec W s h as ⟨len, e0⟩
  step with news_spec W h.ring s.count h.count as ⟨sum, h0⟩
  unfold relay.summed_loop
  generalize eL : (lifted m parts.val (sent s)).map (·.2) = L
  have lL : L.length = parts.val.length := by simp [← eL, lifted]
  refine span_loop stepsSize _ (fun k x => ∃ l, (L.take k).mapM (decode s.ring s.count.val) = some l ∧
    Adds s.ring s.count.val x (l.foldl Vec.add (.zero s.ring s.count.val))) _ _ _ _ ⟨[], rfl, h0⟩ ?_ ?_
  · rintro k it it' x - hk e ⟨l, h1, h2⟩
    have hk : k.val < parts.val.length := by simpa using hk
    obtain ⟨g1, g2⟩ := hl _ (List.getElem_mem hk)
    rw [owned_at g1, bytes_length] at g2
    have eP : L[k.val]'(lL ▸ hk) = piece (bytes (m.val[(parts.val[k.val]).1.val]).val) (parts.val[k.val]).2.val (sent s) := by
      simp only [← eL, lifted, List.getElem_map, owned_at g1]
    simp only [relay.summed_loop.body, e, bind_tc_ok]
    step as ⟨j, a', hj⟩
    step as ⟨j', a, ha⟩
    have ej : j = (parts.val[k.val]).1 := congrArg Prod.fst hj
    have ea : a = (parts.val[k.val]).2 := congrArg Prod.snd ha
    subst ej ea
    step as ⟨v, hv⟩
    have := v.property
    subst hv
    step as ⟨z, hz⟩
    step with range_spec _ _ z (len := sent s) (by omega) g2 as ⟨y, y1, y2⟩
    step with adds_spec W h.ring x s.count y h.count h2 (y2.trans hs) as ⟨r, x', hx⟩
    rw [y1, ← eP] at hx
    rcases hx with ⟨rfl, d⟩ | ⟨z, rfl, d, hx⟩
    · simp only [branch_err, bind_tc_ok, passed_on]
      refine (spec_ok _).2 (.inr ⟨_, rfl, Take.refuse ?_⟩)
      rw [sumOf, Take.mapM_none _ _ (List.getElem_mem _) d]; rfl
    · simp only [branch_ok, bind_tc_ok]
      exact (spec_ok _).2 (.inl ⟨_, rfl, l ++ [z], mapM_take_succ (lL ▸ hk) h1 d, by simpa using hx⟩)
  · rintro it it' x e ⟨l, h1, h2⟩
    simp only [relay.summed_loop.body, e, bind_tc_ok]
    refine spec_bind (encodes_spec W h.ring x h.count h2) fun b hb => (spec_ok _).2 ⟨_, rfl, Take.accept ?_ hb⟩
    rw [List.take_of_length_le (by simp [lL])] at h1
    rw [sumOf, h1]; rfl

end Refine.SeedEngine.Batch.Proof.Relay
