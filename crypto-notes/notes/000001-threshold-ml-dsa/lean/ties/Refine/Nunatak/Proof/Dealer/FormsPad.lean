import Refine.Nunatak.Proof.Dealer.FormsBase
import Refine.Nunatak.Proof.Gf
import Refine.Nunatak.Proof.Wipe
import Refine.Nunatak.Proof.Fill
import Refine.Mldsa.Proof.Keccak
/-! # Pads, seals, labels and field elements as bytes -/
noncomputable section
namespace Refine.Nunatak.Engine
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical

theorem pad_loop_spec (x : Slice U8) (p : alloc.vec.Vec U8) (h : p.val.length = x.val.length) :
    nunatak.engine.pad_loop ⟨0#usize, x.len⟩ x p ⦃ y => bytes y.val = xorWith (bytes x.val) (bytes p.val) ⦄ := by
  unfold nunatak.engine.pad_loop
  refine index_loop (fun y : Span × Slice U8 => nunatak.engine.pad_loop.body p y.1 y.2)
    (fun i s => s.val.length = x.val.length ∧ ∀ j, (s.val[j]!).val =
      if j < i then (x.val[j]!).val ^^^ (p.val[j]!).val else (x.val[j]!).val) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' s hi en ⟨l, hs⟩
    have hi : i.val < x.val.length := by simpa using hi
    simp only [nunatak.engine.pad_loop.body, en, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨s', hs'⟩
    refine ⟨_, rfl, by simp [hs', l], fun j => ?_⟩
    rw [hs', Slice.set_val_eq, set_at _ _ _ _ (by omega)]
    by_cases e : j = i.val
    · subst e
      have := hs i.val
      rw [if_neg (lt_irrefl _), getElem!_pos s.val _ (by omega), ← hb] at this
      rw [if_pos rfl, if_pos (Nat.lt_succ_self _), hc, UScalar.val_xor, this, ha, getElem!_pos p.val _ (by omega)]
    · rw [if_neg e, hs j]; exact if_congr (by omega) rfl rfl
  · rintro it it' s en ⟨l, hs⟩
    simp only [nunatak.engine.pad_loop.body, en, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [xorWith, l, h]) fun j h1 h2 => Fin.ext ?_⟩
    have hj : j < x.val.length := by simpa [l] using h1
    have := hs j
    rw [if_pos (by simpa using hj), getElem!_pos s.val _ (by omega), getElem!_pos x.val _ hj,
      getElem!_pos p.val _ (by omega)] at this
    have lt : (x.val[j]).val ^^^ (p.val[j]'(by omega)).val < 2 ^ 8 := Nat.xor_lt_two_pow (by scalar_tac) (by scalar_tac)
    simp only [bytes, xorWith, List.getElem_map, List.getElem_zipWith, byte_val, this, Fin.ofNat]
    exact (Nat.mod_eq_of_lt lt).symm
variable [nunatak.Ext]
theorem pad_spec (k sid) (l : Slice U8) (n) (x : Slice U8) {P : (ℕ → Fin 256) → Prop}
    (h : nunatak.hash.stream k sid l n ⦃ st => ∃ f, Mldsa.Gives st f 0 ∧ P f ⦄) : nunatak.engine.pad k sid l n x ⦃ y =>
      ∃ f, P f ∧ bytes y.val = xorWith (bytes x.val) (Mldsa.read f 0 x.val.length) ⦄ := by
  unfold nunatak.engine.pad
  refine WP.spec_bind h fun st ⟨f, g, hP⟩ => ?_
  step with zeros core.clone.CloneU8 (fun _ => rfl) 0#u8 x.len as ⟨p, hp⟩
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  step with Mldsa.squeeze_spec st _ g as ⟨t, y, e1, e2, e3⟩
  have lp : p.val.length = x.val.length := by simp [hp]
  refine WP.spec_bind (pad_loop_spec x _ (e1.trans lp)) fun z hz => WP.spec_bind (vec_zeroize_spec _ _) fun _ _ =>
    (WP.spec_ok _).2 ⟨f, hP, ?_⟩
  rw [hz, ← lp]; exact congrArg _ e2
/-- The key of the MAC on a part. -/
theorem link_key_spec {k sid s seed} (K : Keyed k sid s seed) :
    nunatak.engine.link_key k sid ⦃ z => bytes z.val.val = b32Bytes (seed s).linkMac ⦄ := by
  unfold nunatak.engine.link_key
  simp only [Std.lift, bind_tc_ok]
  refine WP.spec_bind (K.seed.linkMac s k sid _ 0#u32 rfl K.named ?_ rfl) fun st ⟨f, g, e⟩ => ?_
  · decide
  simp only [Array.to_slice_mut]
  step with Mldsa.squeeze_spec st _ g as ⟨t, y, e1, e2, e3⟩
  have ly : y.val.length = 32 := by simpa using e1
  refine (WP.spec_ok _).2 ?_
  rw [Array.from_slice_val _ _ ly, e2, ← e, ← e1, ly]
/-- A part is padded and followed by the MAC that m gives on the padded bytes. -/
theorem seal_spec {k sid s seed} (K : Keyed k sid s seed) (l : Slice U8) (n) (x : Slice U8) {P : (ℕ → Fin 256) → Prop}
    (h : nunatak.hash.stream k sid l n ⦃ st => ∃ f, Mldsa.Gives st f 0 ∧ P f ⦄) (m : Bytes → Bytes) (hx : x.val.length < 2 ^ 30)
    (hm : ∀ k' (y : Slice U8), bytes k'.val = b32Bytes (seed s).linkMac → y.val.length = x.val.length →
      nunatak.hash.mac k' l y ⦃ t => bytes t.val = m (bytes y.val) ⦄) :
    nunatak.engine.seal k sid l n x ⦃ y => ∃ f, P f ∧ let z := xorWith (bytes x.val) (Mldsa.read f 0 x.val.length)
      bytes y.val = z ++ m z ⦄ := by
  unfold nunatak.engine.seal
  have := usize_big
  step as ⟨i, hi⟩
  refine WP.spec_bind (extend_spec _ _ (by simp)) fun o ho => ?_
  rw [with_capacity_val, List.nil_append] at ho
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine WP.spec_bind (pad_spec k sid l n _ h) fun z ⟨f, hP, hz⟩ => ?_
  rw [show o.slice.val = x.val from ho] at hz
  refine WP.spec_bind (link_key_spec K) fun key e => ?_
  have lz : z.val.length = x.val.length := by simpa [xorWith, Mldsa.read] using congrArg List.length hz
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  refine WP.spec_bind (hm _ _ e (by simpa using lz)) fun tag ht => ?_
  refine WP.spec_mono (extend_spec _ _ (by simp; omega)) fun w hw => ?_
  exact ⟨f, hP, by simp only [hw, bytes_append]; rw [← hz]; simpa using ht⟩
theorem unseal_spec {k sid s seed} (K : Keyed k sid s seed) (l : Slice U8) (n) (x : Slice U8) {P : (ℕ → Fin 256) → Prop}
    (h : nunatak.hash.stream k sid l n ⦃ st => ∃ f, Mldsa.Gives st f 0 ∧ P f ⦄) (m : Bytes → Bytes)
    (hm : ∀ k' (y : Slice U8), bytes k'.val = b32Bytes (seed s).linkMac → y.val.length + 32 = x.val.length →
      nunatak.hash.mac k' l y ⦃ t => bytes t.val = m (bytes y.val) ⦄) :
    nunatak.engine.unseal k sid l n x ⦃ r => let z := (bytes x.val).take (x.val.length - 32)
      if x.val.length < 32 then r = .Err .Malformed else if (bytes x.val).drop (x.val.length - 32) ≠ m z then r = .Err .Mac
      else ∃ y f, r = .Ok y ∧ P f ∧ bytes y.val.val = xorWith z (Mldsa.read f 0 z.length) ⦄ := by
  unfold nunatak.engine.unseal
  by_cases c : x.val.length < 32
  · simp only
    rw [if_pos (by scalar_tac)]
    exact (WP.spec_ok _).2 (by simp only [if_pos c])
  simp only [if_neg c]
  rw [if_neg (by scalar_tac)]
  step as ⟨i, hi⟩
  step as ⟨body, tag, hb1, hb2, hb3, hb4⟩
  have eb : body.val = x.val.take (x.val.length - 32) ∧ tag.val = x.val.drop (x.val.length - 32) := by
    rw [hb3, hb4, hi]; exact ⟨rfl, rfl⟩
  refine WP.spec_bind (link_key_spec K) fun key e => ?_
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Std.lift, bind_tc_ok]
  refine WP.spec_bind (hm _ body e (by rw [eb.1]; simp; omega)) fun a ha => ?_
  rw [eb.1, bytes_take] at ha
  simp only [equal_decide, ct.open, bind_tc_ok, Array.val_to_slice, eb.2, ← ha, ← bytes_drop, ne_eq, bytes_inj]
  by_cases q : a.val = x.val.drop (x.val.length - 32)
  · simp only [q, decide_true, if_true, not_true_eq_false, if_false, to_vec_eq, bind_tc_ok, alloc.vec.Vec.deref_mut,
      zeroize.Zeroizing.new]
    refine WP.spec_bind (pad_spec k sid l n body h) fun z ⟨f, hP, hz⟩ => ?_
    exact (WP.spec_ok _).2 ⟨_, f, rfl, hP, by rw [← bytes_take, ← eb.1, bytes_length]; exact hz⟩
  · simp [q, Ne.symm q]
omit [nunatak.Ext] in
theorem put_spec (out : alloc.vec.Vec U8) (e) (h : out.val.length + 32 ≤ Usize.max) :
    nunatak.engine.put out e ⦃ y => bytes y.val = bytes out.val ++ fieldBytes (gf e) ⦄ := by
  unfold nunatak.engine.put
  step as ⟨s, back, es, eb⟩
  step with Gf.gf_to_bytes_spec e s (by rw [es]; simp) as ⟨s1, e1⟩
  step as ⟨s2, e2⟩
  step as ⟨y, hy⟩
  rw [hy, bytes_append, e2, Array.val_to_slice, eb, Array.from_slice_val _ _ (by simpa using congrArg List.length e1), e1,
    fieldBytes, Gf.gfCode_gf]
omit [nunatak.Ext] in
theorem final_bytes_spec (u v) (t : Slice nunatak.field.Gf256) (h : t.val.length ≤ 2 ^ 20) :
    nunatak.engine.final_bytes (u, v) t ⦃ y =>
      bytes y.val.val = fieldBytes (gf u) ++ fieldBytes (gf v) ++ (t.val.map gf).flatMap fieldBytes ⦄ := by
  unfold nunatak.engine.final_bytes nunatak.engine.final_bytes_loop
  have := usize_big
  have f : nunatak.engine.FIELD.val = 32 := by simp [global_simps]
  step as ⟨j, hj⟩
  step as ⟨j', hj'⟩
  step with put_spec (alloc.vec.Vec.with_capacity U8 j') u (by simp; omega) as ⟨o₁, h₁⟩
  have l₁ : o₁.val.length = 32 := by simpa [fieldBytes] using congrArg List.length h₁
  step with put_spec o₁ v (by omega) as ⟨o₂, h₂⟩
  refine WP.spec_bind (index_loop (fun y : Span × alloc.vec.Vec U8 => nunatak.engine.final_bytes_loop.body t y.1 y.2)
    (fun i o => o.val.length = 64 + 32 * i ∧
      bytes o.val = fieldBytes (gf u) ++ fieldBytes (gf v) ++ ((t.val.take i).map gf).flatMap fieldBytes)
    (fun o => bytes o.val = fieldBytes (gf u) ++ fieldBytes (gf v) ++ (t.val.map gf).flatMap fieldBytes) _ _ _ (by simp)
    ⟨by simpa [fieldBytes, l₁] using congrArg List.length h₂, by simp [h₂, h₁]⟩ ?_ ?_) fun o ho => (WP.spec_ok _).2 ho
  · rintro i it it' o hi en ⟨l, ho⟩
    have hi : i.val < t.val.length := by simpa using hi
    simp only [nunatak.engine.final_bytes_loop.body, en, bind_tc_ok]
    step as ⟨g, hg⟩
    step with put_spec o g (by omega) as ⟨o', ho'⟩
    refine ⟨_, rfl, by have := congrArg List.length ho'; simp [fieldBytes] at this; omega, ?_⟩
    rw [ho', ho, List.take_succ_eq_append_getElem hi, hg]
    simp only [List.map_append, List.flatMap_append, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc]
  · rintro it it' o en ⟨-, ho⟩
    simp only [nunatak.engine.final_bytes_loop.body, en, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by simpa using ho⟩
omit [nunatak.Ext] in
/-- The label of a purpose for the first or the second signer. -/
theorem label_spec (s : String) (first : Bool) (h : bytes (Rust.toStr s).val = ascii s) (hl : s.toList.length ≤ 64) :
    nunatak.engine.label (Rust.toStr s) first ⦃ y => bytes y.val = labelOf s (if first then 0 else 1) ⦄ := by
  unfold nunatak.engine.label
  have := usize_big
  have ls : (Rust.toStr s).val.length ≤ 64 := by
    have := congrArg List.length h; simp only [ascii, bytes_length, List.length_map] at this; omega
  simp only [to_vec_eq, Std.lift, bind_tc_ok, core.str.Str.as_bytes]
  erw [bind_tc_ok]
  refine WP.spec_bind (extend_spec _ _ ?_) fun o ho => ?_
  · simp [Array.make]; omega
  have lo : o.val.length ≤ 72 := by rw [ho]; simp [Array.make]; omega
  cases first
  all_goals
    simp only [Bool.false_eq_true, if_false, if_true]
    step as ⟨y, hy⟩
    rw [hy, ho, bytes_append, bytes_append, h]
    simp only [labelOf, String.toList_append, List.map_append]
    rfl
omit [nunatak.Ext] in
theorem label_names : bytes (Rust.toStr "coins").val = ascii "coins" ∧ bytes (Rust.toStr "proof").val = ascii "proof" ∧
    bytes (Rust.toStr "coin-keys").val = ascii "coin-keys" ∧ bytes (Rust.toStr "pad").val = ascii "pad" ∧
    bytes (Rust.toStr "end").val = ascii "end" ∧ bytes (Rust.toStr "body").val = ascii "body" ∧
    bytes (Rust.toStr "request").val = ascii "request" := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [toStr_bytes _ (by decide)] <;> decide
omit [nunatak.Ext] in
theorem slots_spec (sh : nunatak.proof.Shape) (h : (nats sh.products.val).sum ≤ Usize.max) :
    nunatak.proof.Shape.slots sh ⦃ n => n.val = (nats sh.products.val).sum ⦄ := by
  unfold nunatak.proof.Shape.slots nunatak.proof.Shape.slots_loop
  refine index_loop (fun y : Span × Usize => nunatak.proof.Shape.slots_loop.body sh.products y.1 y.2)
    (fun i n => n.val = (nats (sh.products.val.take i)).sum) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · rintro i it it' n hi en hn
    have hi : i.val < sh.products.val.length := by simpa using hi
    have e : (nats (sh.products.val.take (i.val + 1))).sum = n.val + (sh.products.val[i.val]).val := by
      rw [List.take_succ_eq_append_getElem hi, nats_append, List.sum_append, hn]; simp [nats]
    have b : (nats (sh.products.val.take (i.val + 1))).sum ≤ (nats sh.products.val).sum :=
      ((List.take_sublist _ _).map _).sum_le_sum fun _ _ => Nat.zero_le _
    simp only [nunatak.proof.Shape.slots_loop.body, en, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨c, hc⟩
    have ec : c.val = (sh.products.val[i.val]).val := by rw [hc, ha]; scalar_tac
    step as ⟨n', hn'⟩
    exact ⟨_, rfl, by omega⟩
  · rintro it it' n en hn
    simp only [nunatak.proof.Shape.slots_loop.body, en, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by simpa using hn⟩
omit [nunatak.Ext] in
/-- The bytes of each level, where proof.sent gives these counts at the shape's slots. -/
theorem level_bytes_spec (sh : nunatak.proof.Shape) (counts : List ℕ) (h : (nats sh.products.val).sum ≤ Usize.max)
    (sent : ∀ n : Usize, n.val = (nats sh.products.val).sum → nunatak.proof.sent n ⦃ l => nats l.val = counts ⦄)
    (small : counts.length ≤ 2 ^ 20 ∧ ∀ c ∈ counts, c ≤ 2 ^ 20) :
    nunatak.engine.level_bytes sh ⦃ l => nats l.val = counts.map (32 * ·) ⦄ := by
  unfold nunatak.engine.level_bytes nunatak.engine.level_bytes_loop
  have := usize_big
  step with slots_spec sh h as ⟨n, hn⟩
  step with sent n hn as ⟨v, hv⟩
  subst hv
  refine index_loop (fun y : Span × alloc.vec.Vec Usize => nunatak.engine.level_bytes_loop.body v y.1 y.2)
    (fun i o => nats o.val = (nats (v.val.take i)).map (32 * ·)) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · rintro i it it' o hi en ho
    have hi : i.val < v.val.length := by simpa using hi
    have f : nunatak.engine.FIELD.val = 32 := by simp [global_simps]
    have b := small.2 _ (List.mem_map_of_mem (List.getElem_mem hi))
    have lo : o.val.length ≤ 2 ^ 20 := by
      have := congrArg List.length ho; have := small.1; simp at *; omega
    simp only [nunatak.engine.level_bytes_loop.body, en, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨c, hc⟩
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, ?_⟩
    rw [ho', nats_append, ho, List.take_succ_eq_append_getElem hi, nats_append, List.map_append]
    simp [nats, hc, ha, f, mul_comm]
  · rintro it it' o en ho
    simp only [nunatak.engine.level_bytes_loop.body, en, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by simpa using ho⟩

end Refine.Nunatak.Engine
