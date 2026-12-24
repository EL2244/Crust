import Refine.Handshake.Proof.Hashes
import Rust.Std.Spec
/-! The small functions: wiping, joining, cutting, and the composite KEM. -/
namespace Refine.Handshake
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Common Consensus Channels chain_handshake

theorem each_ok (l : List U8) : ∃ m, zeroize.each (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes).zeroize l = ok m := by
  induction l with
  | nil => exact ⟨_, rfl⟩
  | cons x l ih =>
    obtain ⟨m, hm⟩ := ih
    simp [zeroize.each, hm, zeroize.Zeroize.Blanket.zeroize]
@[step] theorem wipe_array {N : Usize} (a : Array U8 N) :
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) a ⦃ _ => True ⦄ := by
  obtain ⟨m, hm⟩ := each_ok a.val
  simp [Array.Insts.ZeroizeZeroize.zeroize, hm]
@[step] theorem wipe_vec (a : alloc.vec.Vec U8) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) a ⦃ _ => True ⦄ := by
  obtain ⟨m, hm⟩ := each_ok a.val
  simp [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, hm]

@[step] theorem part_spec (N : Usize) (s : Slice U8) (i : Usize) (h : i.val + N.val ≤ s.val.length) :
    composite.part N s i ⦃ r => r.val = (s.val.drop i.val).take N.val ⦄ := by
  unfold composite.part composite.part_loop
  refine spec_mono (fill_loop _ (fun j v => v = s.val[i.val + j]!) 0#usize N _ (by simp) le_rfl ?_ ?_) ?_
  · intro j it it' x _ hj e _ _
    simp only [composite.part_loop.body, e]
    have := s.property
    step*
    have : i.val + j.val < s.val.length := by omega
    simp [*]
  · intro it it' x e
    simp [composite.part_loop.body, e]
  · rintro r ⟨h1, -⟩
    have hr := r.property
    refine List.ext_getElem (by simp; omega) fun j a b => ?_
    have := h1 j (by simp) (by omega)
    simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem a,
      List.getElem?_eq_getElem (show i.val + j < s.val.length by omega)] using this

@[step] theorem join_spec (a b : Slice U8) (h : a.val.length + b.val.length ≤ Usize.max) :
    steps.join a b ⦃ r => r.val = a.val ++ b.val ⦄ := by
  unfold steps.join
  step*
  all_goals simp_all

@[step] theorem ek_spec : composite.EK ⦃ r => r.val = 1701 ⦄ := by
  unfold composite.EK composite.MLKEM_EK; step*
@[step] theorem ct_spec : composite.CT ⦃ r => r.val = 1701 ⦄ := by
  unfold composite.CT composite.MLKEM_CT; step*
@[step] theorem syn_spec : steps.SYN ⦃ r => r.val = 1701 ⦄ := by
  unfold steps.SYN; exact ek_spec
@[step] theorem syn_ack_len_spec (n : Usize) (h : n.val ≤ 2 ^ 16) : steps.syn_ack_len n ⦃ r => r.val = 1701 + n.val + 32 ⦄ := by
  unfold steps.syn_ack_len steps.KEY
  have := usize_big
  step*
@[step] theorem ack_len_spec (n : Usize) (h : n.val ≤ 2 ^ 16) : steps.ack_len n ⦃ r => r.val = n.val + 32 ⦄ := by
  unfold steps.ack_len steps.KEY
  have := usize_big
  step*

@[step] theorem body_spec (l d : Slice U8) (ek : Array U8 1701#usize) (ct : Array U8 1701#usize)
    (h : l.val.length ≤ 2 ^ 16) (h' : d.val.length ≤ 2 ^ 16) :
    steps.body l d ek ct ⦃ r => r.val = l.val ++ d.val ++ ek.val ++ ct.val ⦄ := by
  unfold steps.body
  have := usize_big
  have : ek.val.length = 1701 := ek.property
  have : ct.val.length = 1701 := ct.property
  step*
  all_goals simp only [*, with_capacity_val, List.length_append, List.nil_append, to_slice_val, List.length_nil]
  all_goals scalar_tac

theorem be_eq (n k : ℕ) : be n k = (le n k).reverse := by
  induction n generalizing k with
  | zero => simp [be, le]
  | succ n ih => rw [be, le_succ, ih]; simp
theorem u64_to_be (x : Std.U64) : bytes (x.bv.toBEBytes.map (@UScalar.mk .U8)) = be 8 x.val := by
  rw [be_eq, ← u64_to_le]
  simp [core.num.U64.to_le_bytes, BitVec.toBEBytes, bytes]
theorem halves (z a b : List U8) (n : ℕ) (ha : a.length = n) (hz : z.length = n + b.length) :
    (z.setSlice! 0 a).setSlice! n b = a ++ b := by
  simp [List.setSlice!, ha, hz, List.take_left', List.take_of_length_le]
@[step] theorem draw_input_spec (d : steps.Draw) (peer syn ns : Slice U8) (h1 : peer.val.length ≤ 2 ^ 16)
    (h2 : syn.val.length ≤ 2 ^ 16) (h3 : ns.val.length ≤ 2 ^ 16) :
    steps.draw_input d peer syn ns ⦃ r => bytes r.val = aux d ++ bytes peer.val ++ bytes syn.val ++ bytes ns.val ⦄ := by
  unfold steps.draw_input
  have := usize_big
  have : d.hedge.val.length = 32 := d.hedge.property
  have : (core.num.U64.to_be_bytes d.time).val.length = 8 := (core.num.U64.to_be_bytes d.time).property
  step*
  all_goals simp only [*, with_capacity_val, List.length_append, List.nil_append, to_slice_val, List.length_nil,
    bytes_append, aux, u64_to_be]
  all_goals scalar_tac

theorem cut {a : List U8} {y : Keys} (h : bytes a = flat y) :
    bytes (a.take 32) = y.1.1 ∧ bytes ((a.drop 32).take 32) = y.2.1.1 ∧ bytes ((a.drop 64).take 32) = y.2.2.1 := by
  simp only [bytes_take, bytes_drop, h, flat]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.append_assoc, List.take_left' (by simp)]
  · rw [List.append_assoc, List.drop_left' (by simp), List.take_left' (by simp)]
  · rw [List.drop_left' (by simp), List.take_of_length_le (by simp)]

theorem keys_spec (k : Array U8 32#usize) (ns body : Slice U8) (h : body.val.length + ns.val.length ≤ Usize.max) :
    steps.keys k ns body ⦃ r => keys r = derive (key k) (bytes body.val ++ bytes ns.val) ⦄ := by
  unfold steps.keys steps.KEY
  step as ⟨v, hv⟩
  refine spec_bind (keys_hash _ _) fun out ho => ?_
  have : out.val.length = 96 := out.property
  step*
  obtain ⟨b1, b2, b3⟩ := cut ho
  simp only [deref_val, hv, bytes_append] at b1 b2 b3
  refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) <;> simp_all [keys, key]

variable [X : Ext] {P : Parts} (R : Outside X P)
include R

theorem combine_spec (a : Array U8 32#usize) (b : Array U8 66#usize) (c d : Array U8 133#usize) :
    composite.combine a b c d ⦃ r => key r = P.combine (key a) (Parts.rest (bytes b.val) (bytes c.val) (bytes d.val)) ⦄ := by
  unfold composite.combine
  have := usize_big
  have : a.val.length = 32 := a.property
  have : b.val.length = 66 := b.property
  have : c.val.length = 133 := c.property
  have : d.val.length = 133 := d.property
  have hl : composite.LABEL.val.length = 14 := composite.LABEL.property
  have hb : bytes composite.LABEL.val = compositeLabel := by unfold composite.LABEL; rfl
  step*
  any_goals (simp only [*, with_capacity_val, List.length_append, List.nil_append, to_slice_val, List.length_nil]; scalar_tac)
  refine spec_bind (combine_hash _) fun r hr => ?_
  step*
  refine Subtype.ext ?_
  rw [R.combine]
  refine hr.trans (congrArg _ ?_)
  simp [*, key, Parts.rest]

theorem generate_spec (seed : Array U8 32#usize) : composite.generate seed ⦃ r => IsSecret P r.1 (seedOf (stretch (key seed))) ∧
    bytes r.2.val = (Channels.composite P).pub (seedOf (stretch (key seed))) ⦄ := by
  unfold composite.generate ext.mlkem_public ext.p521_base composite.MLKEM_EK
  refine spec_bind (expand_spec seed) fun e he => ?_
  generalize stretch (key seed) = y at he ⊢
  have hl : e.val.length = 162 := e.property
  step*
  refine spec_bind (R.pub _) fun pk hpk => ?_
  refine spec_bind (R.base _) fun pt hpt => ?_
  have : pk.val.length = 1568 := pk.property
  have : pt.val.length = 133 := pt.property
  step*
  have e1 : bytes mlkem.val = (seedOf y).take 64 := by simp [*, bytes_take]
  have e2 : bytes scalar.val = (seedOf y).drop 64 := by
    simp only [*, bytes_take, bytes_drop, to_slice_val]
    exact List.take_of_length_le (by simp [seedOf])
  refine ⟨⟨e1, e2, e2 ▸ hpt⟩, ?_⟩
  have l1 : s4.val.length = 1568 := by rw [s4_post, s3_post, to_slice_val]; exact pk.property
  have l2 : s7.val.length = 133 := by rw [s7_post, s6_post, to_slice_val]; exact pt.property
  rw [s5_post2, s2_post2, halves _ _ _ _ l1 (by rw [l2]; exact (Array.repeat 1701#usize 0#u8).property), bytes_append]
  simp only [s4_post, s3_post, s7_post, s6_post, to_slice_val, hpk, e1, Channels.composite, ← e2, ← hpt]
  rfl

theorem encapsulate_spec (ek : Array U8 1701#usize) (c : Array U8 130#usize) :
    composite.encapsulate ek c ⦃ r => match r with
      | some x => (Channels.composite P).valid (bytes ek.val) ∧
          (bytes x.1.val, key x.2) = (Channels.composite P).enc (bytes ek.val) (bytes c.val)
      | none => ¬ (Channels.composite P).valid (bytes ek.val) ⦄ := by
  unfold composite.encapsulate ext.p521_valid ext.mlkem_encaps ext.p521_base ext.p521 composite.MLKEM_EK composite.MLKEM_CT
  have h1 : ek.val.length = 1701 := ek.property
  have h2 : c.val.length = 130 := c.property
  step as ⟨s0, hs0⟩
  step as ⟨pkm, hpkm⟩
  step as ⟨s1, hs1⟩
  step as ⟨pkx, hpkx⟩
  have e1 : bytes pkm.val = (bytes ek.val).take P.inner.ekLen := by simp [*, bytes_take, R.ekLen]
  have e2 : bytes pkx.val = (bytes ek.val).drop P.inner.ekLen := by
    simp only [*, bytes_take, bytes_drop, to_slice_val, R.ekLen]
    exact List.take_of_length_le (by simp [h1])
  refine spec_bind (R.point _) fun b hb => ?_
  rw [e2] at hb
  split
  swap
  · rename_i w
    exact (spec_ok _).2 fun v => w (hb.2 v.1)
  rename_i w
  replace w := hb.1 w
  clear hb
  step as ⟨s2, hs2⟩
  step as ⟨m, hm⟩
  have e3 : bytes m.val = (bytes c.val).take 32 := by simp [*, bytes_take]
  refine spec_bind (R.enc _ _) fun o ho => ?_
  step
  cases o with
  | none =>
    have no : ¬ (Channels.composite P).valid (bytes ek.val) := fun v => ho (by rw [e1]; exact v.2)
    simpa using no
  | some x =>
    obtain ⟨ctm, km⟩ := x
    simp only [branch_some, bind_tc_ok]
    step as ⟨s3, hs3⟩
    step as ⟨y, hy⟩
    have e4 : bytes y.val = (bytes c.val).drop 32 := by
      simp only [*, bytes_take, bytes_drop, to_slice_val]
      exact List.take_of_length_le (by simp [h2])
    refine spec_bind (R.base _) fun cx hcx => ?_
    refine spec_bind (R.dh _ _ (by rw [e2]; exact w)) fun ox hox => ?_
    obtain ⟨sx, rfl, hsx⟩ := Option.map_eq_some_iff.1 hox
    clear hox
    refine spec_bind (combine_spec R _ _ _ _) fun k hk => ?_
    have : ctm.val.length = 1568 := ctm.property
    have : cx.val.length = 133 := cx.property
    step*
    obtain ⟨v, ho⟩ := ho
    refine ⟨⟨w, by rw [← e1]; exact v⟩, ?_⟩
    simp only [Channels.composite, ← e1, ← e2, ← e3, ← e4, ← ho, ← hcx, ← hsx, hk]
    have l1 : s6.val.length = 1568 := by rw [s6_post, s5_post, to_slice_val]; exact ctm.property
    have l2 : s9.val.length = 133 := by rw [s9_post, s8_post, to_slice_val]; exact cx.property
    rw [s7_post2, s4_post2, halves _ _ _ _ l1 (by rw [l2]; exact (Array.repeat 1701#usize 0#u8).property), bytes_append,
      s6_post, s5_post, s9_post, s8_post, to_slice_val, to_slice_val]
    rfl

theorem decapsulate_spec (s : composite.Secret) (seed : Bytes) (ct : Array U8 1701#usize) (h : IsSecret P s seed) :
    composite.decapsulate s ct ⦃ r => match r with
      | some k => (Channels.composite P).opens (bytes ct.val) ∧ key k = (Channels.composite P).dec seed (bytes ct.val)
      | none => ¬ (Channels.composite P).opens (bytes ct.val) ⦄ := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold composite.decapsulate ext.p521_valid ext.mlkem_decaps ext.p521 composite.MLKEM_CT
  have h0 : ct.val.length = 1701 := ct.property
  step as ⟨s0, hs0⟩
  step as ⟨cm, hcm⟩
  step as ⟨s1, hs1⟩
  step as ⟨cx, hcx⟩
  have e1 : bytes cm.val = (bytes ct.val).take P.inner.ctLen := by simp [*, bytes_take, R.ctLen]
  have e2 : bytes cx.val = (bytes ct.val).drop P.inner.ctLen := by
    simp only [*, bytes_take, bytes_drop, to_slice_val, R.ctLen]
    exact List.take_of_length_le (by simp [h0])
  refine spec_bind (R.point _) fun b hb => ?_
  rw [e2] at hb
  split
  swap
  · rename_i w
    exact (spec_ok _).2 fun v => w (hb.2 v)
  rename_i w
  replace w := hb.1 w
  clear hb
  refine spec_bind (R.dh _ _ (by rw [e2]; exact w)) fun ox hox => ?_
  obtain ⟨sx, rfl, hsx⟩ := Option.map_eq_some_iff.1 hox
  clear hox
  simp only [branch_some, bind_tc_ok]
  refine spec_bind (R.dec _ _) fun km hkm => ?_
  refine spec_bind (combine_spec R _ _ _ _) fun k hk => ?_
  step*
  refine ⟨w, ?_⟩
  simp only [Channels.composite, ← e1, ← e2, ← h1, ← h3, ← hkm, hk]
  rw [← h2, ← hsx]
  rfl

theorem encapsulate_refuses (f : Exchange) (ek : Array U8 1701#usize) (c : Array U8 130#usize)
    (hf : ∀ x y, x.val = c.val.drop 32 → y.val = ek.val.drop 1568 → f x y = ok none) :
    @composite.encapsulate { X with ext_p521 := f } ek c ⦃ r => r = none ⦄ := by
  unfold composite.encapsulate ext.p521_valid ext.mlkem_encaps ext.p521_base ext.p521 composite.MLKEM_EK composite.MLKEM_CT
  have h1 : ek.val.length = 1701 := ek.property
  have h2 : c.val.length = 130 := c.property
  step as ⟨s0, hs0⟩
  step as ⟨pkm, hpkm⟩
  step as ⟨s1, hs1⟩
  step as ⟨pkx, hpkx⟩
  refine spec_bind (R.point _) fun b _ => ?_
  split
  swap
  · exact (spec_ok _).2 rfl
  step as ⟨s2, hs2⟩
  step as ⟨m, hm⟩
  refine spec_bind (R.enc _ _) fun o _ => ?_
  step
  cases o with
  | none => simp
  | some x =>
    obtain ⟨ctm, km⟩ := x
    simp only [branch_some, bind_tc_ok]
    step as ⟨s3, hs3⟩
    step as ⟨y, hy⟩
    refine spec_bind (R.base _) fun cx _ => ?_
    have no : f y pkx = ok none := by
      refine hf _ _ ?_ ?_ <;> simp only [*, to_slice_val] <;> exact List.take_of_length_le (by simp [h1, h2])
    simp only [no, bind_tc_ok]
    refine spec_bind (wipe_array _) fun _ _ => ?_
    refine spec_bind (wipe_array _) fun _ _ => ?_
    exact (spec_ok _).2 rfl

theorem decapsulate_refuses (f : Exchange) (s : composite.Secret) (ct : Array U8 1701#usize)
    (hf : ∀ y, y.val = ct.val.drop 1568 → f s.scalar y = ok none) :
    @composite.decapsulate { X with ext_p521 := f } s ct ⦃ r => r = none ⦄ := by
  unfold composite.decapsulate ext.p521_valid ext.mlkem_decaps ext.p521 composite.MLKEM_CT
  have h0 : ct.val.length = 1701 := ct.property
  step as ⟨s0, hs0⟩
  step as ⟨cm, hcm⟩
  step as ⟨s1, hs1⟩
  step as ⟨cx, hcx⟩
  refine spec_bind (R.point _) fun b _ => ?_
  have no : f s.scalar cx = ok none := by
    refine hf _ ?_
    simp only [hcx, hs1, to_slice_val]
    exact List.take_of_length_le (by simp [h0])
  split
  · simp [no]
  · exact (spec_ok _).2 rfl

end Refine.Handshake
