import Refine.RangeKeys.Proof.Label
/-! # shape.rs -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open Refine.Nilas (label first Within modQ modB Small intVec terms weights bodyBytes padBytes WordsK IntsL IntsK Words)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem le_mod (n k : ℕ) : le n (k % 256 ^ n) = le n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [le_succ, le_succ, pow_succ', Nat.mod_mul_right_div_self, ih]
    congr 1
    exact Fin.ext (by simp [Fin.ofNat])
theorem group_sizes (hg : g.Ok) : 4 ≤ g.n ∧ g.n ≤ 128 ∧ 1 ≤ g.f ∧ 3 * g.f < g.n ∧ g.f ≤ 42 ∧ 1 ≤ g.b ∧ g.b ≤ 23 ∧
    g.sigLen ≤ 4627 := by
  obtain ⟨⟨-, -, hn, -⟩, h4, -, -, -, -, ⟨b1, b2, -⟩, -⟩ := hg
  have : g.n ≤ 128 := hn
  refine ⟨h4, this, ?_, ?_, ?_, b1, b2, ?_⟩ <;> simp only [Group.f, Group.sigLen]
  · omega
  · omega
  · omega
  · split <;> omega
/-- The sizes that a fitting shape gives, as plain bounds. -/
theorem sizes (hg : g.Ok) {sh : Shape} (h : sh.Fits g) : 4 ≤ g.n ∧ g.n ≤ 128 ∧ 1 ≤ g.f ∧ 3 * g.f < g.n ∧ g.f ≤ 42 ∧ 1 ≤ g.b ∧
    g.b ≤ 23 ∧ 1 ≤ sh.kept g ∧ sh.kept g ≤ 8192 ∧ sh.lots g ≤ 10240 ∧ g.sigLen ≤ 4627 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := group_sizes hg
  obtain ⟨h1, h2, h3, h4⟩ := h
  have cap := hg.2.2.2.2.2.2.2
  have lo : 1 ≤ sh.kept g := by
    rw [Shape.kept, Nat.le_div_iff_mul_le (by omega)]
    have := Nat.mul_le_mul_right (g.f + 1) h1
    omega
  have hi : sh.kept g ≤ 8192 := by
    rw [Shape.kept, Nat.div_le_iff_le_mul_add_pred (by omega)]
    have := Nat.mul_le_mul (h2.trans cap) (show g.f + 1 ≤ g.n by omega)
    omega
  refine ⟨a1, a2, a3, a4, a5, a6, a7, lo, hi, ?_, a8⟩
  simp only [Shape.lots, Shape.keyLots]
  omega
@[step] theorem LOT_spec : shape.LOT ⦃ n => n.val = 1314 ⦄ := by
  unfold shape.LOT shape.SEED
  step*
@[step] theorem SEED_LEN_spec : shape.SEED_LEN ⦃ n => n.val = 51 ⦄ := by
  unfold shape.SEED_LEN shape.SEED
  step*
@[step] theorem SEAL_LEN_spec : shape.SEAL_LEN ⦃ n => n.val = 7219 ⦄ := by
  unfold shape.SEAL_LEN shape.ONCE_LEN
  step*
@[step] theorem KEY_BODY_LEN_spec : shape.KEY_BODY_LEN ⦃ n => n.val = 4416 ⦄ := by
  have hK : nilas.suite.K.val = 6 := by unfold nilas.suite.K; rfl
  have big := usize_big
  obtain ⟨-, -, -, -, -, -, -, hlen, -⟩ := nilas_vectors
  have hQ : nilas.vector.Q_BITS.val = 23 := by unfold nilas.vector.Q_BITS; rfl
  unfold shape.KEY_BODY_LEN
  exact spec_mono (hlen _ _ (by omega) (by rw [hK, hQ]; omega)) fun r hr => by rw [hr, hK, hQ]
@[step] theorem group_name_spec (h : GroupIs grp g) : shape.Group.«name» grp ⦃ r => bytes r.val = g.mark ⦄ := by
  have l1 : grp.basis.rho.val.length = 32 := grp.basis.rho.property
  have l2 : grp.list.hash.val.length = 64 := grp.list.hash.property
  unfold shape.Group.«name»
  step*
  have e : (index_mut_back1 s5).val = grp.basis.rho.val ++ grp.list.hash.val := by
    rw [s3_post2, s_post2, s5_post, s4_post, s2_post, s1_post]
    simp [List.setSlice!, l1, l2, List.take_of_length_le l1.le, List.take_of_length_le l2.le]
  rw [e, bytes_append, h.h, Group.mark, ← h.rho, ← Refine.Nilas.bytes32]
theorem put_weights_spec (v : alloc.vec.Vec U8) (w : Std.Array I32 6#usize) (h : v.val.length ≤ 2 ^ 20) :
    shape.put_weights v w ⦃ r => bytes r.val = bytes v.val ++
      ((List.ofFn (weights w)).flatMap fun x => le 4 (x % 2 ^ 32).toNat) ∧ r.val.length = v.val.length + 24 ⦄ := by
  have big := usize_big
  have lw : w.val.length = 6 := w.property
  let piece (k : ℕ) : Bytes := le 4 ((w.val[k]!).val % 2 ^ 32).toNat
  unfold shape.put_weights shape.put_weights_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val = bytes v.val ++ (List.range k).flatMap piece ∧
    o.val.length = v.val.length + 4 * k) _ _ _ _ (by simp) ⟨by simp, rfl⟩ ?_ ?_
  · rintro j it it' o hj e ⟨h1, h2⟩
    have hj' : j.val < 6 := hj
    simp only [shape.put_weights_loop.body, e, bind_tc_ok, lift]
    step as ⟨x, hx⟩
    have l4 : (core.num.U32.to_le_bytes (IScalar.hcast .U32 x)).val.length = 4 := (core.num.U32.to_le_bytes _).property
    step as ⟨o', ho⟩
    refine ⟨_, rfl, ?_, by rw [ho, List.length_append, to_slice_val, l4]; omega⟩
    rw [ho, bytes_append, h1, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc, to_slice_val,
      u32_to_le, IScalar.hcast_val_eq, hx, ← getElem!_pos w.val j.val (by omega)]
    rfl
  · rintro it it' o e h'
    simp only [shape.put_weights_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h'.1.trans (by simp [piece, weights, List.ofFn_succ, List.range_succ]), h'.2⟩
@[step] theorem group_rule_spec (h : GroupIs grp g) :
    shape.Group.rule grp ⦃ r => bytes r.val = g.rule ∧ r.val.length = 121 ⦄ := by
  have big := usize_big
  have l4 (x : U32) : (core.num.U32.to_le_bytes x).to_slice.val.length = 4 := by
    rw [to_slice_val]; exact (core.num.U32.to_le_bytes x).property
  unfold shape.Group.rule
  simp only [lift, bind_tc_ok]
  step as ⟨o, ho⟩
  have lo : o.val.length = 1 := by rw [ho]; rfl
  apply spec_bind (put_weights_spec _ _ (by omega))
  rintro o1 ⟨a1, n1⟩
  apply spec_bind (put_weights_spec _ _ (by omega))
  rintro o2 ⟨a2, n2⟩
  apply spec_bind (put_weights_spec _ _ (by omega))
  rintro o3 ⟨a3, n3⟩
  apply spec_bind (put_weights_spec _ _ (by omega))
  rintro o4 ⟨a4, n4⟩
  apply spec_bind (extend_spec _ _ (by rw [l4]; omega))
  intro o5 a5
  have n5 : o5.val.length = 101 := by rw [a5, List.length_append, l4]; omega
  apply spec_bind (extend_spec _ _ (by rw [l4]; omega))
  intro o6 a6
  have n6 : o6.val.length = 105 := by rw [a6, List.length_append, l4]; omega
  apply spec_bind (extend_spec _ _ (by rw [l4]; omega))
  intro o7 a7
  have n7 : o7.val.length = 109 := by rw [a7, List.length_append, l4]; omega
  apply spec_bind (extend_spec _ _ (by rw [l4]; omega))
  intro o8 a8
  have n8 : o8.val.length = 113 := by rw [a8, List.length_append, l4]; omega
  apply spec_bind (extend_spec _ _ (by rw [l4]; omega))
  intro o9 a9
  have n9 : o9.val.length = 117 := by rw [a9, List.length_append, l4]; omega
  refine spec_mono (extend_spec _ _ (by rw [l4]; omega)) fun r a10 => ⟨?_, by rw [a10, List.length_append, l4]; omega⟩
  have b0 : bytes o.val = [1] := by rw [ho]; unfold shape.REVISION; rfl
  have c1 : (UScalar.cast .U32 nilas.challenge.OFFSETS).val = 16 := by unfold nilas.challenge.OFFSETS; rfl
  have c2 : (UScalar.cast .U32 nilas.suite.TAU).val = 49 := by unfold nilas.suite.TAU; simp
  have c3 : (UScalar.cast .U32 nilas.suite.WORST).val = 2402 := by unfold nilas.suite.WORST; rfl
  rw [a10, a9, a8, a7, a6, a5]
  simp only [bytes_append]
  rw [a4, a3, a2, a1, b0, Group.rule, Group.b, ← h.row]
  simp only [to_slice_val, u32_to_le, c1, c2, c3, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, List.cons_append,
    List.nil_append]
@[step] theorem quorum_spec (h : GroupIs grp g) : shape.Group.quorum grp ⦃ n => n.val = g.quorum ⦄ := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := group_sizes h.ok
  have hn := h.n
  have hf := h.f
  have big := usize_big
  unfold shape.Group.quorum Group.quorum
  step*
@[step] theorem streams_spec (h : GroupIs grp g) (i l : Usize) (hi : i.val ≤ g.n) (hl : l.val ≤ g.n) :
    shape.Group.streams grp i l ⦃ b => b = true ↔ g.Streams i.val l.val ⦄ := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := group_sizes h.ok
  have hn := h.n
  have hf := h.f
  have big := usize_big
  unfold shape.Group.streams Group.Streams
  rw [if_neg (by scalar_tac), if_neg (by scalar_tac)]
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  step as ⟨z, hz⟩
  rw [← hn, ← hf, ← hx, ← hy, ← hz]
  split <;> exact (spec_ok _).2 (by simp; scalar_tac)
@[step] theorem base_spec (h : GroupIs grp g) (i : Usize) (hi : i.val ≤ g.n) :
    shape.Group.base grp i ⦃ r => nats r.val = g.base i.val ∧ Red r.val ⦄ := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := group_sizes h.ok
  have hn := h.n
  have hf := h.f
  have big := usize_big
  unfold shape.Group.base shape.Group.base_loop
  step as ⟨p, hp⟩
  refine index_loop _ (fun k (v : alloc.vec.Vec U32) =>
    nats v.val = 0 :: (List.range k).map (fun j => (i.val + j) % g.n + 1) ∧ Red v.val) _ _ _ _ (by simp)
    ⟨by simp [hp, nats], by simp [hp, Red, q]⟩ ?_ ?_
  · rintro j it it' v hj e ⟨h1, h2⟩
    have lv : v.val.length = j.val + 1 := by simpa using congrArg List.length h1
    simp only [shape.Group.base_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have : y.val < g.n := by rw [hy, hn]; exact Nat.mod_lt _ (by omega)
    step as ⟨z, hz⟩
    step as ⟨c, hc⟩
    have ec : c.val = z.val := by scalar_tac
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [hv', nats_append, h1, List.range_succ, List.map_append]
      simp [nats, ec, hz, hy, hx, hn]
    · rw [hv']
      exact h2.append fun w hw => by rw [List.mem_singleton.1 hw, ec, q_val]; omega
  · rintro it it' v e ⟨h1, h2⟩
    simp only [shape.Group.base_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h1, hf]; rfl, h2⟩
@[step] theorem header_len_spec (h : GroupIs grp g) : shape.Group.header_len grp ⦃ n => n.val = g.headerLen ⦄ := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := group_sizes h.ok
  have hn := h.n
  have hf := h.f
  have big := usize_big
  unfold shape.Group.header_len shape.DEGREE_TESTS wire.packed Group.headerLen packedLen
  step*
@[step] theorem nonce_body_len_spec (h : GroupIs grp g) : shape.Group.nonce_body_len grp ⦃ n => n.val = 192 * g.b ⦄ := by
  obtain ⟨-, -, -, -, -, a6, a7, -⟩ := group_sizes h.ok
  have hK : nilas.suite.K.val = 6 := by unfold nilas.suite.K; rfl
  have big := usize_big
  obtain ⟨-, -, -, -, -, -, -, hlen, -⟩ := nilas_vectors
  have e : grp.row.w_bits.val = g.b := by rw [h.row]; rfl
  unfold shape.Group.nonce_body_len
  exact spec_mono (hlen _ _ (by omega) (by rw [hK, e]; omega)) fun r hr => by rw [hr, hK, e]
@[step] theorem encode_spec (sh : shape.Shape) : shape.Shape.encode sh ⦃ r => bytes r.val = (shapeOf sh).bytes ⦄ := by
  have four : ∀ l : List U8, ∀ h : l.length = 4, [l[0], l[1], l[2], l[3]] = l := fun l h =>
    match l, h with | [_, _, _, _], _ => rfl
  have two : ∀ l : List U8, ∀ h : l.length = 2, [l[0], l[1]] = l := fun l h => match l, h with | [_, _], _ => rfl
  unfold shape.Shape.encode
  step*
  have e : [i3, i4, i5, i6, i7, i8, i9, i10] = a.val ++ b.val ++ c.val := by
    rw [← four a.val a.property, ← two b.val b.property, ← two c.val c.property]
    simp only [i3_post, i4_post, i5_post, i6_post, i7_post, i8_post, i9_post, i10_post]
    rfl
  have ea : bytes a.val = le 4 i.val := by rw [a_post]; exact toLE_bytes 4 i.bv
  have eb : bytes b.val = le 2 i1.val := by rw [b_post]; exact toLE_bytes 2 i1.bv
  have ec : bytes c.val = le 2 i2.val := by rw [c_post]; exact toLE_bytes 2 i2.bv
  show bytes [i3, i4, i5, i6, i7, i8, i9, i10] = _
  rw [e, bytes_append, bytes_append, ea, eb, ec, i_post, i1_post, i2_post]
  simp only [UScalar.cast_val_eq, Shape.bytes, shapeOf]
  exact congrArg₂ _ (congrArg₂ _ (le_mod 4 _) (le_mod 2 _)) (le_mod 2 _)
@[step] theorem fits_spec (h : GroupIs grp g) (sh : shape.Shape) : shape.Shape.fits sh grp ⦃ b => b = true ↔ (shapeOf sh).Fits g ⦄ := by
  unfold shape.Shape.fits Shape.Fits shapeOf
  rw [← h.row]
  simp only [lift, bind_tc_ok]
  split_ifs <;> exact (spec_ok _).2 (by simp; scalar_tac)
@[step] theorem key_lots_spec (sh : shape.Shape) (hs : sh.spare_keys.val < 1024) :
    shape.Shape.key_lots sh ⦃ n => n.val = (shapeOf sh).keyLots ⦄ := by
  unfold shape.Shape.key_lots Shape.keyLots shapeOf
  step*
@[step] theorem kept_spec (h : GroupIs grp g) (sh : shape.Shape) (hs : (shapeOf sh).Fits g) :
    shape.Shape.kept sh grp ⦃ n => n.val = (shapeOf sh).kept g ⦄ := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, -⟩ := sizes h.ok hs
  have ⟨s1, s2, s3, s4⟩ := hs
  have cap := h.ok.2.2.2.2.2.2.2
  have hn := h.n
  have hf := h.f
  have big := usize_big
  simp only [shapeOf] at s1 s2 s3 s4
  have := Nat.mul_le_mul (s2.trans cap) (show g.f + 1 ≤ 128 by omega)
  unfold shape.Shape.kept
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  have : y.val ≤ 8192 * 128 := by rw [hy, hx, hf]; exact this
  step as ⟨z, hz⟩
  step as ⟨u, hu⟩
  step as ⟨v, hv⟩
  simp only [Shape.kept, shapeOf, hv, hu, hz, hy, hx, hn, hf]
@[step] theorem lots_spec (h : GroupIs grp g) (sh : shape.Shape) (hs : (shapeOf sh).Fits g) :
    shape.Shape.lots sh grp ⦃ n => n.val = (shapeOf sh).lots g ⦄ := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, -⟩ := sizes h.ok hs
  have ⟨s1, s2, s3, s4⟩ := hs
  have cap := h.ok.2.2.2.2.2.2.2
  have hn := h.n
  have hf := h.f
  have big := usize_big
  simp only [shapeOf] at s1 s2 s3 s4
  unfold shape.Shape.lots
  step as ⟨x, hx⟩
  step with kept_spec h sh hs as ⟨y, hy⟩
  simp only [Shape.lots, shapeOf, Shape.keyLots] at *
  step*
@[step] theorem spares_len_spec (sh : shape.Shape) (h1 : sh.spare_keys.val < 1024) (h2 : sh.spare_nonces.val < 1024) :
    shape.Shape.spares sh ⦃ n => n.val = (shapeOf sh).spares ⦄ := by
  unfold shape.Shape.spares Shape.spares shapeOf
  step*
@[step] theorem values_spec (h : GroupIs grp g) (sh : shape.Shape) (hs : (shapeOf sh).Fits g) :
    shape.Shape.values sh grp ⦃ n => n.val = (shapeOf sh).values g ⦄ := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, -⟩ := sizes h.ok hs
  have ⟨s1, s2, s3, s4⟩ := hs
  have cap := h.ok.2.2.2.2.2.2.2
  have hn := h.n
  have hf := h.f
  have big := usize_big
  simp only [shapeOf] at s1 s2 s3 s4
  unfold shape.Shape.values shape.DEGREE_TESTS Shape.values
  step with lots_spec h sh hs as ⟨x, hx⟩
  step*
@[step] theorem body_at_spec (h : GroupIs grp g) (sh : shape.Shape) (hs : (shapeOf sh).Fits g) (a : Usize)
    (ha : a.val ≤ (shapeOf sh).lots g) : shape.Shape.body_at sh grp a ⦃ n => n.val = (shapeOf sh).bodyAt g a.val ⦄ := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, -⟩ := sizes h.ok hs
  have ⟨s1, s2, s3, s4⟩ := hs
  have cap := h.ok.2.2.2.2.2.2.2
  have hn := h.n
  have hf := h.f
  have big := usize_big
  simp only [shapeOf] at s1 s2 s3 s4
  have kl : (shapeOf sh).keyLots ≤ 1024 := by simp only [Shape.keyLots, shapeOf]; omega
  unfold shape.Shape.body_at Shape.bodyAt
  step as ⟨x, hx⟩
  split
  · rw [if_pos (by scalar_tac)]
    step*
  · rw [if_neg (by scalar_tac)]
    step as ⟨x1, h1⟩
    step as ⟨x2, h2⟩
    step as ⟨x3, h3⟩
    step with nonce_body_len_spec h as ⟨x4, h4⟩
    step as ⟨x5, h5⟩
    step as ⟨x6, h6⟩
    have := Nat.mul_le_mul (show x4.val ≤ 4416 by omega) (show x6.val ≤ 10240 by omega)
    step as ⟨x7, h7⟩
    step as ⟨x8, h8⟩
    rw [h8, h7, h6, h5, h4, h3, h2, h1]
@[step] theorem usable_spec (h : GroupIs grp g) (sh : shape.Shape) (hs : (shapeOf sh).Fits g) (p : Usize) (hp : p.val ≤ 256) :
    shape.Shape.usable sh grp p ⦃ n => n.val = (shapeOf sh).usable g p.val ⦄ := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, -⟩ := sizes h.ok hs
  have ⟨s1, s2, s3, s4⟩ := hs
  have cap := h.ok.2.2.2.2.2.2.2
  have hn := h.n
  have hf := h.f
  have big := usize_big
  simp only [shapeOf] at s1 s2 s3 s4
  unfold shape.Shape.usable Shape.usable
  step with kept_spec h sh hs as ⟨x, hx⟩
  have := Nat.mul_le_mul hp (show x.val ≤ 8192 by omega)
  step as ⟨y, hy⟩
  step as ⟨z, hz⟩
  step as ⟨m, hm⟩
  rw [← hx, ← hf, ← hy, ← hz, ← hm]
  split <;> exact (spec_ok _).2 (by simp only [shapeOf]; scalar_tac)
theorem pkLen_of {s : mldsa.params.Set} {k : ℕ} (h : Refine.Nilas.setNum s = k) (w : k = 65 ∨ k = 87) :
    Refine.Nilas.pkLen s = if k = 65 then 1952 else 2592 := by
  subst h
  cases s <;> simp_all [Refine.Nilas.setNum, Refine.Nilas.pkLen]
theorem groups (O : Oracles) : Groups O := by
  refine ⟨fun domain list _ hX => ?_, fun grp g h => ⟨rfl, by rw [← h.row]; rfl, (spec_ok _).2 h.rho, (spec_ok _).2 h.n,
    (spec_ok _).2 h.f, group_name_spec h, spec_mono (group_rule_spec h) fun _ => And.left⟩, fun n => (spec_ok _).2 rfl, fun grp => ?_⟩
  · have eL : bytes label.LIST.to_slice.val = label "range-keys/list" := by rw [to_slice_val]; unfold label.LIST; decide
    have eR : bytes label.RHO.to_slice.val = label "range-keys/rho" := by rw [to_slice_val]; unfold label.RHO; decide
    unfold shape.Group.new
    simp only [lift, bind_tc_ok]
    apply spec_bind (Refine.Nilas.decode_under_spec hX.nilas _ list)
    rintro (v | k) hv
    · obtain ⟨wf, h1, h2, h3, h4, h5, h6⟩ := hv
      simp only [if_neg (not_not.2 wf)]
      have ⟨_, w65, w2, wt, wn, wl⟩ := wf
      have hn : v.n.val = ((bytes list.val).getD 2 0).val := h4
      have len : Refine.Nilas.pkLen v.set = if ((bytes list.val).getD 0 0).val = 65 then 1952 else 2592 := pkLen_of h2 w65
      have lv : v.bytes.val.length = 11 + v.n.val * Refine.Nilas.pkLen v.set := by
        rw [← bytes_length, h1, wl, hn, len]
      have keys : (Refine.Nilas.listOf (bytes list.val)).1.keys = (List.range v.n.val).map fun j =>
          ((bytes v.bytes.val).drop (11 + Refine.Nilas.pkLen v.set * j)).take (Refine.Nilas.pkLen v.set) := by
        rw [h1, hn, len]; rfl
      step as ⟨m, hm⟩
      step as ⟨f, hf⟩
      simp only [← h3, ← h4, keys]
      split
      · exact (spec_ok _).2 (by rw [if_pos (Or.inl (by scalar_tac))])
      step as ⟨d, hd⟩
      split
      · exact (spec_ok _).2 (by rw [if_pos (Or.inr (Or.inl (by scalar_tac)))])
      apply spec_bind (Refine.Nilas.distinct_spec v lv)
      intro b hb
      split
      · rename_i c1 c2 c3
        have n4 : 4 ≤ v.n.val := by scalar_tac
        have ht : v.t.val = (v.n.val - 1) / 3 + 1 := by scalar_tac
        have c : ¬ (v.n.val < 4 ∨ v.t.val ≠ (v.n.val - 1) / 3 + 1 ∨ ¬ List.Nodup _) :=
          not_or.2 ⟨by omega, not_or.2 ⟨not_not.2 ht, not_not.2 (hb.1 c3)⟩⟩
        simp only [if_neg c]
        apply spec_bind (row_spec v.t)
        rintro w ⟨e, hw, hfor⟩
        apply spec_bind (Refine.Nilas.under_spec hX.nilas _ _)
        rintro y ⟨b1, b2, b3, b4⟩
        rw [eR, to_slice_val] at b1
        rw [eL, ← Refine.Nilas.bytes64] at h6
        refine (spec_ok _).2 ⟨_, rfl, e, h3 ▸ hfor (by rw [h3]; exact wt.trans wn), ⟨⟨w2, wt, wn, ?_, by simp [Refine.Nilas.listOf]⟩, n4.trans_eq h4, ?_, w65, ?_, ?_, hw⟩, h2,
          h1.trans (Refine.Nilas.encode_listOf wf).symm, h3, h4, h5, h6, rfl, h4, ?_, b1, ?_, b3, ?_⟩
        · rw [← h5]; scalar_tac
        · show _ = ((Refine.Nilas.listOf (bytes list.val)).1.n - 1) / 3 + 1
          rw [← h3, ← h4, ht]
        · intro k hk
          rw [keys] at hk
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk
          have := Nat.mul_le_mul_right (Refine.Nilas.pkLen v.set) (Nat.succ_le_of_lt (List.mem_range.1 hj))
          rw [Nat.succ_mul, Nat.mul_comm j] at this
          refine Eq.trans ?_ len
          simp only [List.length_take, List.length_drop, bytes_length]
          omega
        · simp [dig]
        · show f.val = ((Refine.Nilas.listOf (bytes list.val)).1.n - 1) / 3
          rw [← h4, hf, hm]
        · exact b1 ▸ b2
        · exact b1 ▸ b4
      · rename_i c3
        exact (spec_ok _).2 (by rw [if_pos (Or.inr (Or.inr (by rw [← hb]; exact c3)))])
    · exact (spec_ok _).2 (by rw [if_pos hv.2])
  · unfold shape.Shape.standard shape.Shape.new
    step as ⟨i, hi⟩
    step as ⟨r, hr⟩
    have er : r.val = grp.row.budget.val / 64 := by scalar_tac
    split <;> simp only [bind_tc_ok] <;> refine (spec_ok _).2 ?_ <;> simp only [shapeOf, ← er] <;> congr 1 <;> scalar_tac

end Refine.RangeKeys
