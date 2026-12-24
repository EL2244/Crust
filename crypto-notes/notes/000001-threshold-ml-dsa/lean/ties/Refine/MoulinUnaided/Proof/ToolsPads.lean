import Refine.MoulinUnaided.Proof.ToolsCoins
import Refine.MoulinUnaided.Proof.CoreMaps
/-! # The Lagrange weights of parties.rs and the pads of binding.rs -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Classical
variable [X : Ext] (w : Wide) {c : coins.Coins} {C : Coins} {n : channel.Channel} {ch : Chan} {L : channel.Landed} {l : Landed}

omit X in
theorem erase_range_succ (i j : ℕ) : (List.range (i + 1)).erase j = (List.range i).erase j ++ if i = j then [] else [i] := by
  rw [List.range_succ]
  by_cases h : j < i
  · rw [List.erase_append_left _ (List.mem_range.2 h), if_neg (by omega)]
  · rw [List.erase_append_right _ (by simpa using h), List.erase_of_not_mem (l := List.range i) (by simpa using h)]
    by_cases e : i = j <;> simp [e]
omit X in
theorem prod_div {K : Type} [_root_.Field K] (f g : ℕ → K) : ∀ l : List ℕ, (l.map fun i => f i / g i).prod = (l.map f).prod / (l.map g).prod
  | [] => by simp
  | a :: l => by simp only [List.map_cons, List.prod_cons, prod_div f g l, mul_div_mul_comm]
theorem index_spec {p ps} (h : PartiesAre p ps) {j : Usize} (hj : j.val < ps.signers.length) :
    parties.Parties.index p j ⦃ r => (UScalar.hcast .I64 r).val = (ps.signers.getD j.val 0 : ℕ) ⦄ := by
  have e := h.signers
  unfold parties.Parties.index
  refine spec_bind (is_new_spec h j) fun b hb => ?_
  rw [if_neg (by simpa [hb, Parties.IsNew] using hj), vec_at _ (e ▸ hj)]
  refine spec.ret ?_
  have := (p.signers.val[j.val]!).hBounds
  rw [UScalar.hcast_val_eq, Int.bmod_eq_of_le (by simp) (by simp at this ⊢; omega), ← h.eq]
  simp [partiesOf, nats, e ▸ hj]
theorem lagrange_spec {ty m} [Fact m.Prime] {I : moulin_core.field.Scalar (UScalar ty)} (Ls : ScalarLaws I m)
    (one : I.ONE ⦃ r => Word r (1 : ZMod m) ⦄) (inv : ∀ {a} {x : ZMod m}, Word a x → I.inv a ⦃ r => Word r x⁻¹ ⦄)
    {p ps} (h : PartiesAre p ps) {j : Usize} (hj : j.val < ps.signers.length) :
    parties.Parties.lagrange I p j ⦃ r => Word r (ps.weight (ZMod m) j) ⦄ := by
  let x (i : ℕ) : ZMod m := (ps.signers.getD i 0 : ℕ)
  simp only [parties.Parties.lagrange, plumb]
  refine spec_bind (index_spec h hj) fun a ha => spec_bind (Ls.small _) fun own ho => ?_
  rw [ha, Int.cast_natCast] at ho
  refine spec_bind one fun u hu => spec_bind one fun v hv => ?_
  refine spec_bind (Pₘ := fun y => Word y.1 (((List.range ps.signers.length).erase j).map x).prod ∧
    Word y.2 (((List.range ps.signers.length).erase j).map fun i => x i - x j).prod) ?_ ?_
  · refine index_loop _ (fun k y => Word y.1 (((List.range k).erase j).map x).prod ∧
      Word y.2 (((List.range k).erase j).map fun i => x i - x j).prod) _ _ _ _ (by simp) ⟨hu, hv⟩ ?_ ?_
    · rintro k it it' ⟨u, v⟩ hk e ⟨hu, hv⟩
      have hk : k.val < ps.signers.length := by simpa [h.signers] using hk
      simp only [parties.Parties.lagrange_loop.body, e, plumb, erase_range_succ]
      by_cases z : k.val = j.val
      · rw [if_neg (by simp [UScalar.eq_equiv, z])]
        exact spec.ret ⟨_, rfl, by simpa [z] using hu, by simpa [z] using hv⟩
      · rw [if_pos (by simp [UScalar.eq_equiv, z])]
        refine spec_bind (index_spec h hk) fun b hb => spec_bind (Ls.small _) fun t ht => ?_
        rw [hb, Int.cast_natCast] at ht
        refine spec_bind (Ls.mul hu ht) fun u' hu' => spec_bind (Ls.sub ht ho) fun d hd => spec_bind (Ls.mul hv hd) fun v' hv' => ?_
        exact spec.ret ⟨_, rfl, by simpa [z, x] using hu', by simpa [z, x] using hv'⟩
    · rintro it it' ⟨u, v⟩ e w
      simp only [parties.Parties.lagrange_loop.body, e, plumb]
      exact spec.ret ⟨_, rfl, by simpa [h.signers] using w⟩
  rintro ⟨u, v⟩ ⟨hu, hv⟩
  refine spec_bind (inv hv) fun t ht => spec_mono (Ls.mul hu ht) fun r hr => ?_
  rwa [Parties.weight, prod_div x fun i => x i - x j, div_eq_mul_inv]
theorem weight_p {p ps} (h : PartiesAre p ps) {j : Usize} (hj : j.val < ps.signers.length) :
    parties.Parties.lagrange moulin_core.field.Fp.Insts.Moulin_coreFieldScalar p j ⦃ r => Word r (ps.weight Fp j) ⦄ :=
  lagrange_spec laws_p (spec.ret (by unfold moulin_core.field.Fp.Insts.Moulin_coreFieldScalar.ONE; rfl)) fp_inv h hj
theorem weight_q {p ps} (h : PartiesAre p ps) {j : Usize} (hj : j.val < ps.signers.length) :
    parties.Parties.lagrange moulin_core.field.Fq.Insts.Moulin_coreFieldScalar p j ⦃ r => Word r (ps.weight Fq j) ⦄ :=
  lagrange_spec laws_q (spec.ret (by unfold moulin_core.field.Fq.Insts.Moulin_coreFieldScalar.ONE; rfl)) fq_inv h hj
theorem lw_spec (hn : ChannelIs n ch) : binding.lagrange_hash n ⦃ d => bytes d.val = ch.parties.lw calls ⦄ := by
  have := usize_big
  have few := hn.fine.1
  unfold binding.lagrange_hash
  refine spec_bind (Pₘ := fun y => Holding y.1.val ((ch.parties.places .signers).map (ch.parties.weight Fp)) ∧
    Holding y.2.val ((ch.parties.places .signers).map (ch.parties.weight Fq))) ?_ ?_
  · refine index_loop _ (fun k (y : alloc.vec.Vec U64 × alloc.vec.Vec U32) => Holding y.1.val ((List.range k).map (ch.parties.weight Fp)) ∧
      Holding y.2.val ((List.range k).map (ch.parties.weight Fq))) _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
    · rintro k it it' ⟨u, v⟩ hk e ⟨hu, hv⟩
      have hk : k.val < ch.parties.signers.length := by simpa [hn.are.signers] using hk
      have lu := hu.length; have lv := hv.length
      simp only [binding.lagrange_hash_loop.body, e, plumb]
      refine spec_bind (weight_p hn.are hk) fun a ha => spec_bind (alloc.vec.Vec.push_spec u a (by simp at lu; omega)) fun u' eu => ?_
      refine spec_bind (weight_q hn.are hk) fun b hb => spec_bind (alloc.vec.Vec.push_spec v b (by simp at lv; omega)) fun v' ev => ?_
      refine spec.ret ⟨_, rfl, ?_, ?_⟩ <;> rw [List.range_succ, List.map_append]
      exacts [eu ▸ hu.append (congrArg (· :: []) ha), ev ▸ hv.append (congrArg (· :: []) hb)]
    · rintro it it' ⟨u, v⟩ e w
      simp only [binding.lagrange_hash_loop.body, e, plumb]
      exact spec.ret ⟨_, rfl, by simpa [hn.are.signers, Parties.places] using w⟩
  rintro ⟨u, v⟩ ⟨hu, hv⟩
  simp only [plumb]
  refine spec_bind (write_values_p (vec_deref u ▸ hu) (by simp [Parties.places]; omega)) fun a ha => ?_
  refine spec_bind (write_values_q (vec_deref v ▸ hv) (by simp [Parties.places]; omega)) fun b hb => ?_
  refine spec_mono (answers.hash _ _) fun d hd => ?_
  rw [hd, show bytes labels.LAGRANGE.val = purpose "lagrange" by unfold labels.LAGRANGE; exact ascii_lit _ _]
  simp [Parties.lw, Calls.digest, parts, ha, hb]

include w
variable (hn : ChannelIs n ch) {x : Slice U64} {v : List Fp} (hx : Holding x.val v) (hv : v.length ≤ 2 ^ 28)
include hn
theorem lagrange_p (hs : ch.parties.signers.Nodup ∧ ∀ i ∈ ch.parties.signers, i ≤ 128) {j : Usize} (hj : j.val < ch.parties.signers.length) :
    parties.Parties.lagrange moulin_core.field.Fp.Insts.Moulin_coreFieldScalar n.parties j ⦃ r => Word r (ch.parties.weight Fp j) ⦄ := weight_p hn.are hj
theorem lagrange_q (hs : ch.parties.signers.Nodup ∧ ∀ i ∈ ch.parties.signers, i ≤ 128) {j : Usize} (hj : j.val < ch.parties.signers.length) :
    parties.Parties.lagrange moulin_core.field.Fq.Insts.Moulin_coreFieldScalar n.parties j ⦃ r => Word r (ch.parties.weight Fq j) ⦄ := weight_q hn.are hj
theorem bind_weights_spec {ws g} (h : WeightsAre ws g) : binding.bind_weights n ws ⦃ n' => ChannelIs n' (ch.bind calls g) ⦄ := by
  have := usize_big
  have len : ws.val.length = 21 := by rw [h.length_eq, List.length_finRange]
  obtain ⟨Y, eY, lY, hY⟩ : ∃ Y : Fin 21 → Bytes, (fun l => List.ofFn (g l)) = Y ∧ (∀ l, (Y l).length = 1280) ∧
      ∀ l (k : Fin 1280), (Y l)[k.val]? = some (g l k) :=
    ⟨_, rfl, fun _ => List.length_ofFn, fun l k => by rw [List.getElem?_ofFn, dif_pos k.isLt]⟩
  obtain ⟨T, eT, lT, hT⟩ : ∃ T : List Bytes, List.ofFn Y = T ∧ T.length = 21 ∧ ∀ l : Fin 21, T[l.val]? = some (Y l) :=
    ⟨_, rfl, List.length_ofFn, fun l => by rw [List.getElem?_ofFn, dif_pos l.isLt]⟩
  simp only [binding.bind_weights, plumb, to_vec_eq]
  refine spec_bind (Pₘ := fun r => owned r.val = ch.dg :: T) ?_ fun r hr => ?_
  · refine index_loop _ (fun j (r : alloc.vec.Vec _) => owned r.val = ch.dg :: T.take j) _ _ _ _
      (by simp) (by simp [owned, alloc.slice.Slice.into_vec, vec_mk, hn.dg]) ?_ ?_
    · intro j it it' r hj e hr
      have hj : j.val < 21 := by simpa [len] using hj
      have row : IntsAre ws.val[j.val]!.val (cw g ⟨j, hj⟩) := by
        have := h.get (i := j.val) (by omega) (by rwa [List.length_finRange])
        rwa [List.get_eq_getElem, List.get_eq_getElem, List.getElem_finRange, ← getElem!_pos] at this
      simp only [binding.bind_weights_loop0.body, e, plumb, vec_at ws (show j.val < _ by omega)]
      refine spec_bind (Pₘ := fun y => bytes y.val = Y ⟨j, hj⟩) ?_ fun y hy => ?_
      · refine index_loop _ (fun k (y : alloc.vec.Vec U8) => bytes y.val = (Y ⟨j, hj⟩).take k) _ _ _ _ (by simp) rfl ?_ ?_
        · intro k it it' y hk e hy
          have hk : k.val < 1280 := by simpa using hk
          have ly : y.val.length = k.val := by simpa [lY, hk.le] using congrArg List.length hy
          have lt := (g ⟨j, hj⟩ ⟨k, hk⟩).isLt
          simp only [binding.bind_weights_loop0_loop0.body, e, plumb, vec_at ws (show j.val < _ by omega)]
          refine spec_bind (Array.index_usize_spec _ k (by simpa using hk)) fun a ea => ?_
          have ea : a.val = (g ⟨j, hj⟩ ⟨k, hk⟩).val - 128 := by
            rw [ea, ← getElem!_pos]; exact row.upto.2 ⟨k, hk⟩ hk
          refine spec_bind (I16.add_spec (by simp [I16.min, I16.numBits]; omega) (by simp [I16.max, I16.numBits]; omega)) fun b eb => ?_
          have eb : b.val = (g ⟨j, hj⟩ ⟨k, hk⟩).val := by simp [ea] at eb; exact eb
          have wide : (IScalar.hcast .U16 b).val = (g ⟨j, hj⟩ ⟨k, hk⟩).val := by simp [IScalar.hcast_val_eq, eb]; omega
          rw [show massert (IScalar.hcast .U16 b < 256#u16) = ok () by simp [massert, UScalar.lt_equiv, wide], bind_tc_ok]
          refine spec_bind (alloc.vec.Vec.push_spec y _ (by omega)) fun y' ey => spec.ret ⟨_, rfl, ?_⟩
          rw [ey, List.take_add_one, hY _ ⟨k, hk⟩, ← hy]
          simp only [bytes, List.map_append, List.map_cons, List.map_nil, List.append_cancel_left_eq, List.cons.injEq, and_true,
            Option.toList_some]
          exact Fin.ext (by simp [byte, UScalar.cast_val_eq, wide])
        · intro it it' y e hy
          simp only [binding.bind_weights_loop0_loop0.body, e, plumb]
          exact spec.ret ⟨_, rfl, hy.trans (List.take_of_length_le (by simp [lY]))⟩
      have lr : r.val.length = j.val + 1 := by simpa [owned, lT, hj.le] using congrArg List.length hr
      refine spec_bind (alloc.vec.Vec.push_spec r y (by omega)) fun r' er => spec.ret ⟨_, rfl, ?_⟩
      rw [er, List.take_add_one, hT ⟨j, hj⟩, ← List.cons_append, ← hr, ← hy]
      simp [owned]
    · intro it it' r e hr
      simp only [binding.bind_weights_loop0.body, e, plumb]
      exact spec.ret ⟨_, rfl, hr.trans (by rw [List.take_of_length_le (by simp [len, lT])])⟩
  refine spec_bind (answers.owned _ _) fun d hd => spec.ret { hn with dg := ?_ }
  rw [hd, show bytes labels.WEIGHTS.val = purpose "weights" by unfold labels.WEIGHTS; exact ascii_lit _ _, vec_deref, hr,
    ← eT, ← eY]
  rfl
theorem bind_vectors_eq {vs : Slice (alloc.vec.Vec U64)} {g : List (Fin 5895 → Fp)}
    (h : List.Forall₂ (fun (a : alloc.vec.Vec U64) g => Below P a.val g) vs.val g) (six : g.length = 6) :
    binding.bind_vectors n vs ⦃ n' => ChannelIs n' (ch.tossed calls g) ∧ n' = { n with digest := n'.digest } ⦄ := by
  have := usize_big
  have len := h.length_eq
  obtain ⟨T, eT, lT, hT⟩ : ∃ T : List Bytes, (g.map fun v => packMod (List.ofFn v)) = T ∧ T.length = 6 ∧
      ∀ j (hj : j < g.length), T[j]? = some (packMod (List.ofFn g[j])) :=
    ⟨_, rfl, by rw [List.length_map, six], fun j hj => by rw [List.getElem?_map, List.getElem?_eq_getElem hj]; rfl⟩
  simp only [binding.bind_vectors, plumb, to_vec_eq]
  refine spec_bind (Pₘ := fun r => owned r.val = ch.dg :: T) ?_ fun r hr => ?_
  · refine index_loop _ (fun j (r : alloc.vec.Vec _) => owned r.val = ch.dg :: T.take j) _ _ _ _
      (by simp) (by simp [owned, alloc.slice.Slice.into_vec, vec_mk, hn.dg]) ?_ ?_
    · intro j it it' r hj e hr
      have hj : j.val < vs.val.length := by simpa using hj
      have row : Below P vs.val[j.val]!.val (g[j.val]'(by omega)) := by
        have := h.get (i := j.val) hj (by omega)
        rwa [List.get_eq_getElem, List.get_eq_getElem, ← getElem!_pos] at this
      simp only [binding.bind_vectors_loop.body, e, plumb, slice_at vs hj]
      refine spec_bind (write_values_p (v := List.ofFn (g[j.val]'(by omega))) (by
        rw [vec_deref]; unfold Holding; rw [row, List.map_ofFn]; rfl) (by rw [List.length_ofFn]; omega)) fun y hy => ?_
      have lr : r.val.length = j.val + 1 := by
        simpa [owned, lT, show j.val ≤ 6 by omega] using congrArg List.length hr
      refine spec_bind (alloc.vec.Vec.push_spec r y (by omega)) fun r' er => spec.ret ⟨_, rfl, ?_⟩
      rw [er, List.take_add_one, hT j (by omega), ← List.cons_append, ← hr, ← hy]
      simp [owned]
    · intro it it' r e hr
      simp only [binding.bind_vectors_loop.body, e, plumb]
      exact spec.ret ⟨_, rfl, hr.trans (by rw [List.take_of_length_le (by simp [len, lT, six])])⟩
  refine spec_bind (answers.owned _ _) fun d hd => spec.ret ⟨{ hn with dg := ?_ }, rfl⟩
  rw [hd, show bytes labels.VECTORS.val = purpose "vectors" by unfold labels.VECTORS; exact ascii_lit _ _, vec_deref, hr, ← eT]
  rfl
theorem bind_vectors_spec {vs : Slice (alloc.vec.Vec U64)} {g : List (Fin 5895 → Fp)}
    (h : List.Forall₂ (fun (a : alloc.vec.Vec U64) g => Below P a.val g) vs.val g) (six : g.length = 6) :
    binding.bind_vectors n vs ⦃ n' => ChannelIs n' (ch.tossed calls g) ⦄ := spec_mono (bind_vectors_eq w hn h six) fun _ h => h.1
theorem key_pad_spec {E ε ω} {I : engine.Engine E} {En : Engine ε ω} {σ Ly} (B : Box I Ly En σ) (hp : ch.party)
    (old : ch.place < ch.parties.signers.length) : pads.key_pad n ⦃ p => B.Pad p ((ch.parties.others .signers ch.place).map fun j =>
      (ch.shared calls "prep" [le 2 ch.next, ch.dg] j, decide (j < ch.place))) ⦄ := by
  have lab : bytes labels.PREP.val = purpose "prep" := by unfold labels.PREP; exact ascii_lit _ _
  simp only [pads.key_pad, channel.Channel.round, plumb, to_vec_eq]
  refine spec_bind B.zero fun p hp0 => ?_
  refine index_loop _ (fun k p => B.Pad p (((List.range k).erase ch.place).map fun j =>
    (ch.shared calls "prep" [le 2 ch.next, ch.dg] j, decide (j < ch.place)))) _ _ _ _ (by simp) hp0 ?_ ?_
  · intro k it it' p hk e h
    have hk : k.val < ch.parties.signers.length := by simpa [hn.are.signers] using hk
    simp only [pads.key_pad_loop.body, e, plumb, erase_range_succ]
    by_cases z : k.val = ch.place
    · rw [if_neg (by simp [UScalar.eq_equiv, z, hn.place])]
      exact spec.ret ⟨_, rfl, by simpa [z] using h⟩
    · rw [if_pos (by simp [UScalar.eq_equiv, z, hn.place]), pads.add_key_pad,
        zero_stream_spec w answers hn lab (by simp) hp (mem_others.2 ⟨z, by simp [Parties.places]; omega⟩)]
      simp only [plumb, LawfulMonad.bind_assoc]
      refine spec_bind (B.add p _ _ _ _ _ _ h (yields_opened _)) ?_
      rintro ⟨p', _⟩ h'
      simp only [plumb]
      refine spec.ret ⟨_, rfl, ?_⟩
      simpa [z, Chan.shared, owned, vec_mk, u16_le, hn.next, hn.dg, hn.place] using h'
  · intro it it' p e h
    simp only [pads.key_pad_loop.body, e, plumb]
    exact spec.ret ⟨_, rfl, by simpa [hn.are.signers, Parties.others, Parties.places] using h⟩
theorem pad_key_share_spec (hs : ch.parties.signers.Nodup ∧ ∀ i ∈ ch.parties.signers, i ≤ 128) {y : Slice U32} {u : List Fq}
    (hy : Holding y.val u) (hu : u.length ≤ 2 ^ 28) :
    binding.pad_key_share n y ⦃ z => Holding z.val (ch.pad calls "share" [ch.dg, ch.parties.lw calls] u) ⦄ := by
  simp only [binding.pad_key_share, plumb, to_vec_eq]
  refine spec_bind (lw_spec hn) fun d hd => spec_mono (add_zero_q w answers hn (s := "share")
    (by unfold labels.SHARE; exact ascii_lit _ _) (by simp) hy (by omega)) fun z hz => ?_
  simpa [owned, vec_mk, hn.dg, hd] using hz
include hx hv
theorem pad_openings_spec : pads.pad_openings n x ⦃ z => Holding z.val (Prep.pending calls ch v) ⦄ := by
  simp only [pads.pad_openings, channel.Channel.round, plumb, to_vec_eq]
  refine spec_mono (add_zero_p w answers hn (s := "prep") (by unfold labels.PREP; exact ascii_lit _ _) (by simp) hx (by omega))
    fun z hz => ?_
  simpa [owned, vec_mk, hn.dg, hn.next, u16_le, Prep.pending] using hz
theorem pad_one {s : String} {label : Str} (hs : bytes label.val = purpose s) :
    channel.Channel.add_zero moulin_core.field.Fp.Insts.Moulin_coreFieldScalar n label
      (Array.make 1#usize [(⟨n.digest.to_slice⟩ : alloc.vec.Vec U8)]).to_slice x ⦃ z => Holding z.val (ch.pad calls s [ch.dg] v) ⦄ :=
  spec_mono (add_zero_p w answers hn hs (by simp) hx (by omega)) fun z hz => by simpa [owned, vec_mk, hn.dg] using hz
theorem pad_conversion_spec : binding.pad_conversion n x ⦃ z => Holding z.val (ch.pad calls "load" [ch.dg] v) ⦄ := by
  simp only [binding.pad_conversion, plumb, to_vec_eq]
  exact pad_one w hn hx hv (by unfold labels.LOAD; exact ascii_lit _ _)
theorem pad_reveal_spec : pads.pad_reveal n x ⦃ z => Holding z.val (ch.pad calls "reveal" [ch.dg] v) ⦄ := by
  simp only [pads.pad_reveal, plumb, to_vec_eq]
  exact pad_one w hn hx hv (by unfold labels.REVEAL; exact ascii_lit _ _)
theorem pad_check_spec : pads.pad_check n x ⦃ z => Holding z.val (ch.pad calls "check" [ch.dg] v) ⦄ := by
  simp only [pads.pad_check, plumb, to_vec_eq]
  exact pad_one w hn hx hv (by unfold labels.CHECK; exact ascii_lit _ _)
theorem pad_loading_spec (hs : ch.parties.signers.Nodup ∧ ∀ i ∈ ch.parties.signers, i ≤ 128) :
    binding.pad_loading n x ⦃ z => Holding z.val (ch.pad calls "load" [ch.dg, ch.parties.lw calls] v) ⦄ := by
  simp only [binding.pad_loading, plumb, to_vec_eq]
  refine spec_bind (lw_spec hn) fun d hd => spec_mono (add_zero_p w answers hn (s := "load")
    (by unfold labels.LOAD; exact ascii_lit _ _) (by simp) hx (by omega)) fun z hz => ?_
  simpa [owned, vec_mk, hn.dg, hd] using hz
theorem pad_nonces_spec (hs : ch.parties.signers.Nodup ∧ ∀ i ∈ ch.parties.signers, i ≤ 128) :
    binding.pad_nonces n x ⦃ z => Holding z.val (ch.pad calls "nonce-pad" [ch.dg, ch.parties.lw calls] v) ⦄ := by
  simp only [binding.pad_nonces, plumb, to_vec_eq]
  refine spec_bind (lw_spec hn) fun d hd => spec_mono (add_zero_p w answers hn (s := "nonce-pad")
    (by unfold labels.NONCE_PAD; exact ascii_lit _ _) (by simp) hx (by omega)) fun z hz => ?_
  simpa [owned, vec_mk, hn.dg, hd] using hz
end Refine.MoulinUnaided.Wire
