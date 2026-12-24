import Refine.PingoHelped.Proof.Ahead.Frame
import Refine.PingoHelped.Proof.Steps.Prove.Parts
/-! # Helpers ahead: the calls under Prove -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo hiding First dig Stage pairs Block nodeOf Named blocking folding Pick Roots Masked Weighs Pool
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead
open Refine.Pingo.Signer (entryWidths)
open Refine.Pingo.Pv hiding half_spec widths_eq widths_sum write_spec masked_all_spec frame later_free later_small
variable {Γ : Family}

theorem mask_is {T f : ℕ} (i : Fin T) (b : Fin 13 → Sets T f → Bool) (s : Std.Array U16 13#usize) (h : nats s.val = ofFn fun l => Coin.bitSum i (b l)) :
    seeds.mask_of s ⦃ r => r.val = Coin.mask i b ⦄ := by
  refine spec_mono (Sd.mask_of_spec s) fun r hr => ?_
  rw [hr, Finset.sum_range, Coin.mask]
  refine Finset.sum_congr rfl fun l _ => ?_
  have := List.getElem_of_eq h (i := l.val) (by simp)
  simp only [nats, List.getElem_map, List.getElem_ofFn] at this
  rw [getElem!_pos _ _ (by simp), this]; rfl
theorem halves_spec (s : Std.Array U16 13#usize) (g : Fin 13 → ℕ) (h : nats s.val = ofFn g) (v : Slice I128) {x : List ℤ} (hv : ints v.val = x) (lx : x.length = 311) :
    blocks.halves s v ⦃ r => ints r.val = x.mapIdx fun e y => if h : 278 ≤ e ∧ e < 291 then ((g ⟨e - 278, by omega⟩ / 2 : ℕ) : ℤ) else y ⦄ := by
  have big := @usize_big
  have n : params.SCORE_BITS.val = 13 := by simp [params.SCORE_BITS]
  have a : params.at.HALVES.val = 278 := by simp [params.at.HALVES]
  unfold blocks.halves blocks.halves_loop
  refine index_loop _ (fun k (w : Slice I128) => ints w.val = x.mapIdx fun e y =>
    if h : 278 ≤ e ∧ e < 291 then if e < 278 + k then ((g ⟨e - 278, by omega⟩ / 2 : ℕ) : ℤ) else y else y) _ _ _ _ (by simp) ?_ ?_ ?_
  · rw [hv]; exact List.ext_getElem (by simp) fun i _ _ => by simp; omega
  · intro i it it' w hi e hw
    have hi : i.val < 13 := n ▸ hi
    have lw : w.val.length = 311 := by simpa [lx] using congrArg List.length hw
    simp only [blocks.halves_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨u, hu⟩
    step as ⟨t, ht⟩
    step as ⟨j, hj⟩
    step as ⟨w', hw'⟩
    refine ⟨_, rfl, ?_⟩
    have eu := List.getElem_of_eq h (i := i.val) (by simp; omega)
    simp only [nats, List.getElem_map, List.getElem_ofFn] at eu
    have et : (UScalar.hcast .I128 t).val = (g ⟨i.val, hi⟩ / 2 : ℕ) := by
      rw [← eu, ← hu, UScalar.hcast_val_eq, ht, Nat.shiftRight_eq_div_pow, Int.bmod_eq_of_le (by simp; omega) (by have := u.hBounds; simp at this ⊢; omega)]
    rw [hw', Slice.set_val_eq, ints, List.map_set, ← ints, hw, et]
    refine List.ext_getElem (by simp) fun k _ _ => ?_
    rw [List.getElem_set]
    simp only [List.getElem_mapIdx]
    split
    · rw [dif_pos (by omega), if_pos (by omega), show (⟨k - 278, _⟩ : Fin 13) = ⟨i.val, hi⟩ from Fin.ext (by dsimp only; omega)]
    · split
      · congr 1; simp; omega
      · rfl
  · intro it it' w e hw
    simp only [blocks.halves_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, hw.trans (List.ext_getElem (by simp) fun k _ _ => ?_)⟩
    simp only [List.getElem_mapIdx]
    split
    · rw [if_pos (by omega)]
    · rfl
theorem lifted_spec (k : Std.Array I64 128#usize) (κ : Fin 128 → ℤ) (hk : IntsAre k.val κ) (s : Std.Array U16 13#usize) (g : Fin 13 → ℕ) (h : nats s.val = ofFn g) :
    blocks.lifted k s ⦃ r => Holds r.val.val (ofFn (fun t => (κ t : F)) ++ ofFn fun l => (g l : F)) ⦄ := by
  have big := @usize_big
  have n : params.SCORE_BITS.val = 13 := by simp [params.SCORE_BITS]
  have m := KAPPA_val
  unfold blocks.lifted blocks.lifted_loop0 blocks.lifted_loop1
  step as ⟨i, hi⟩
  step as ⟨o, ho⟩
  refine spec_bind (index_loop _ (fun i (w : zeroize.Zeroizing (alloc.vec.Vec field.Fe)) => Holds w.val.val ((ofFn fun t => (κ t : F)).take i))
    (fun w : zeroize.Zeroizing (alloc.vec.Vec field.Fe) => Holds w.val.val (ofFn fun t => (κ t : F))) _ _ _ (by simp) (by rw [ho]; exact ⟨by simp, rfl⟩) ?_ ?_) fun w hw => ?_
  · intro i it it' w hi e hw
    have hi : i.val < 128 := m ▸ hi
    have lw : w.val.val.length = i.val := by rw [hw.length, List.length_take, List.length_ofFn]; omega
    simp only [blocks.lifted_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨u, hu⟩
    step with signed_spec as ⟨f, hf⟩
    step as ⟨v, hv⟩
    refine ⟨_, rfl, ?_⟩
    have eu := List.getElem_of_eq hk (i := i.val) (by rw [ints_length, show k.val.length = 128 from k.property]; omega)
    simp only [ints, List.getElem_map, List.getElem_ofFn] at eu
    rw [List.take_succ_eq_append_getElem (by rwa [List.length_ofFn]), List.getElem_ofFn, ← eu, ← hu]
    exact hv ▸ hw.snoc (by simpa using hf)
  · intro it it' w e hw
    simp only [blocks.lifted_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by rw [List.length_ofFn, m])] at hw⟩
  refine index_loop _ (fun i (w : zeroize.Zeroizing (alloc.vec.Vec field.Fe)) =>
    Holds w.val.val (ofFn (fun t => (κ t : F)) ++ (ofFn fun l => (g l : F)).take i)) _ _ _ _ (by simp) (by rwa [show (0#usize).val = 0 from rfl, List.take_zero, List.append_nil]) ?_ ?_
  · intro i it it' w hi e hw
    have hi : i.val < 13 := n ▸ hi
    have lw : w.val.val.length = 128 + i.val := by rw [hw.length, List.length_append, List.length_take, List.length_ofFn, List.length_ofFn]; omega
    simp only [blocks.lifted_loop1.body, e, bind_tc_ok, uncurry_apply_pair, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨u, hu⟩
    step with Refine.Pingo.small_spec as ⟨f, hf⟩
    step as ⟨v, hv⟩
    refine ⟨_, rfl, ?_⟩
    have eu := List.getElem_of_eq h (i := i.val) (by simp; omega)
    simp only [nats, List.getElem_map, List.getElem_ofFn] at eu
    rw [List.take_succ_eq_append_getElem (by simpa using hi), List.getElem_ofFn, ← eu, ← hu, ← List.append_assoc]
    exact hv ▸ hw.snoc (by simpa using hf)
  · intro it it' w e hw
    simp only [blocks.lifted_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [n])] at hw⟩
theorem add_path_spec (hw : Words64) (p : Slice Digest) (hp : p.length ≤ 32) (v : alloc.vec.Vec U8) (hv : v.length < 2 ^ 60) :
    blocks.add_path p v ⦃ r => bytes r.val = bytes v.val ++ (p.val.map dig).flatMap ofFn ⦄ := by
  unfold blocks.add_path blocks.add_path_loop
  refine spec_mono (append_loop hw p.val (fun a => bytes a.val) (fun a => by simp) _ _ v (by simp) (by scalar_tac) hv ?_ ?_) fun r hr => ?_
  · intro i it it' v h e hl
    simp only [blocks.add_path_loop.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    step with extend_spec v a.to_slice (by simp; scalar_tac) as ⟨w, hw⟩
    exact ⟨_, rfl, by rw [hw, ha]; simp⟩
  · intro it it' v e; simp [blocks.add_path_loop.body, e]
  · rw [hr, List.flatMap_map]; simp only [ofFn_dig]
theorem holds_stretch {l v} (h : Holds l v) (a n : ℕ) : Holds ((l.drop a).take n) ((v.drop a).take n) :=
  ⟨fun x hx => h.1 x (List.mem_of_mem_drop (List.mem_of_mem_take hx)), by rw [List.map_take, List.map_drop, h.2]⟩
theorem halved_short (μ : List F) (m : ℕ) : ∀ (n l : ℕ) X Y h, 2 * (l + n) ≤ m → halved (μ.take m) n l X Y h = halved μ n l X Y h
  | 0, _, _, _, _, _ => rfl
  | n + 1, l, X, Y, h, hm => by
    have e (i) (hi : i < m) : (μ.take m)[i]! = μ[i]! := by simp [hi]
    simp only [halved, e (2 * l) (by omega), e (2 * l + 1) (by omega), halved_short μ m n (l + 1) _ _ _ (by omega)]
theorem halved_count (μ : List F) : ∀ (n l : ℕ) X Y h, (halved μ n l X Y h).length = 2 * n + 1
  | 0, _, _, _, _ => rfl
  | n + 1, l, X, Y, h => by simp only [halved, List.length_cons, halved_count μ n]; omega
theorem first_part_spec (hw : Words64) {d : params.Derived} (hd : OnRow d Γ.row) {Z z} (hz : IsSizes z Γ Z) (b) (hb : Z.coin = true → IsBasis b) {c t} (hc : IsClaim c t)
    (h : Digest) (m : Slice field.Fe) {μ} (hm : Holds m.val μ) (hl : μ.length = Z.folds) : blocks.folded z b c h m ⦃ v rest =>
      Holds v.val (if Z.coin then firstPart t μ else halved μ 9 0 t.X t.Y (bytes h.val)) ∧
      (Z.coin = true → ∃ w, rest = some (c, w) ∧ Holds w.val.val ((μ.drop 30).take 10)) ⦄ := by
  have lm := hm.length
  have p : fold.POINTS.val = 30 := by simp [fold.POINTS]
  unfold blocks.folded
  step with (sizes_spec hw hd hz).1 as ⟨i, hi⟩
  rw [hz.1]
  unfold Form.folds at hi hl
  cases e : Z.coin <;> simp only [e, Bool.false_eq_true, if_false, if_true, false_imp_iff, and_true, true_imp_iff] at hi hl ⊢
  · step as ⟨j, hj⟩
    step as ⟨s, hs, _⟩
    step with halve_spec hw hc h s (μ := μ.take 18) (by rw [hs, show j.val = 18 by omega]; simpa [List.slice] using holds_stretch hm 0 18) (by simp; omega) as ⟨v, hv⟩
    rwa [halved_short _ _ _ _ _ _ _ (by omega)] at hv
  · step as ⟨j, hj⟩
    step with values_spec hw (hb e) hc m hm (by omega) as ⟨v, hv⟩
    step as ⟨s, hs, _⟩
    step with alloc.slice.Slice.to_vec_spec field.Fe.Insts.CoreCloneClone s (fun _ _ => rfl) as ⟨w, hw'⟩
    step as ⟨y, hy⟩
    refine ⟨hv, y, rfl, ?_⟩
    have : y.val.val = (m.val.drop 30).take 10 := by rw [hy, show w.val = s.val from hw' ▸ rfl]; simp [hs, List.slice, p, show j.val = 40 by omega]
    exact this ▸ holds_stretch hm 30 10

section
variable [glaze_helped.Ext] {key : glaze_helped.key.Key} {K : Signer Γ} {O : Outside} {live} (c : PingoHelped.Ctx key K O live)
include c
theorem late_spec (pid : Digest) (s n : Usize) (hn : n.val < 2 ^ 16) : values.late_known (partsOf key) pid s n ⦃
    KnownIs K "pingo/late" (input (bytes pid.val) [s.val, K.party K.j]) (sizes.drop 258) n.val ⦄ := by
  have hw := c.words
  have o := get_of_map c.isKey.set.2.2.1
  have pl := c.isKey.set.2.2.2
  have := K.j.isLt
  have : key.place.val < key.order.deref.val.length := by rw [deref_val]; omega
  unfold values.late_known
  simp only [partsOf, lift, bind_tc_ok]
  step as ⟨i, hi⟩
  have ei : i.val = K.party K.j := by rw [hi, ← o.2 K.j (by omega)]; simp [pl]
  step with input_spec hw pid as ⟨v, hv⟩
  have hv : bytes (alloc.vec.Vec.deref v).val = input (bytes pid.val) [s.val, K.party K.j] := by simpa [nats, ei] using hv
  have lv : (alloc.vec.Vec.deref v).length = 68 := by simpa [input_length] using congrArg List.length hv
  step with sizes_eq as ⟨a, ha⟩
  have lf := LEAF_val
  have l311 : a.to_slice.length = 311 := by simp
  have st : ({ start := params.LEAF } : core.ops.range.RangeFrom Usize).start.val ≤ a.to_slice.length := by rw [l311]; show params.LEAF.val ≤ _; omega
  step as ⟨t, ht, lt⟩
  have n8 : nats t.val = sizes.drop 258 := by rw [ht, ← ha, lf]; simp [nats, List.map_drop]
  have nl : Named values.LATE "pingo/late" := by unfold values.LATE; exact named' _ (by simp)
  rw [← hv, ← n8]
  exact known_is c nl _ t n (by omega) (fun u hu => sizes_small _ (List.mem_of_mem_drop (i := 258) (by rw [← n8]; exact List.mem_map_of_mem hu))) (by scalar_tac) hn
theorem masked_all_on {n : ℕ} (x : latent.Fixed) (hx : FixedIn x) (pid : Bytes) (b : ℕ) (early late) (nm : Bytes) (v : Slice I128) (y : Relation.Entry → ℤ)
    (he : KnownIs K "pingo/early" (input pid [b, K.party K.j]) (sizes.take 258) 0 early)
    (hl : KnownIs K "pingo/late" nm (sizes.drop 258) n late) (hv : ints v.val = order y) (small : ∀ e, |y (.inr e)| ≤ 2 ^ 120) :
    glaze_helped.session.masked_all x early v late ⦃ r => ints r.val.val =
      order (Sum.elim (fun e => Signer.leafOf x e - e.centre + value (without K.j (K.leafPieces pid b K.j e))) fun e => y (.inr e) - e.centre +
        value (without K.j fun U => piece (K.ofSet "pingo/late" nm U) (sizes.drop 258) (e.index - 258))) ⦄ := by
  set G := order (Sum.elim (fun e => Signer.leafOf x e - e.centre + value (without K.j (K.leafPieces pid b K.j e))) fun e => y (.inr e) - e.centre +
        value (without K.j fun U => piece (K.ofSet "pingo/late" nm U) (sizes.drop 258) (e.index - 258))) with hG
  have lG : G.length = 311 := order_length _
  have side : ∀ e : Relation.Entry, (e.index < 258 ↔ e.isLeft) ∧ |e.centre| ≤ 2 ^ 31 := by decide +kernel
  have lv : v.val.length = 311 := by simpa [order_length] using congrArg List.length hv
  have l53 : (sizes.drop 258).length = 53 := by simp [sizes_length]
  have ll : late.ints.val.length = 53 := by
    have := congrArg List.length hl.1
    rwa [ints_length, List.length_map, List.length_range, l53] at this
  have big := @usize_big
  unfold glaze_helped.session.masked_all glaze_helped.session.masked_all_loop
  step with masked_leaf_spec c x hx pid b early he as ⟨m0, h0⟩
  step with sizes_eq as ⟨a, _⟩
  simp only [lift, bind_tc_ok]
  have lf := LEAF_val
  refine index_loop _ (fun k (w : zeroize.Zeroizing (alloc.vec.Vec I128)) => 258 ≤ k ∧ ints w.val.val = G.take k) _ _ _ _ (by simp [lf]) ⟨lf.ge, ?_⟩ ?_ ?_
  · rw [h0, lf]
    refine List.ext_getElem (by simp [order_length, lG]) fun i h1 h2 => ?_
    have hi : i < 258 := by simpa [lG] using h2
    obtain ⟨e, rfl⟩ := index_onto i (by omega)
    rw [List.getElem_take, List.getElem_take, ← getElem!_pos, ← getElem!_pos, hG, order_get, order_get]
    rcases e with e | e
    · rfl
    · exact absurd ((side _).1.1 hi) (by simp)
  · intro i it it' w hi e ⟨h1, hw⟩
    have hi : i.val < 311 := by simpa using hi
    have wl : w.val.val.length = i.val := by simpa [lG, hi.le] using congrArg List.length hw
    obtain ⟨en, hen⟩ := index_onto i.val hi
    rcases en with en | en
    · exact absurd ((side (.inl en)).1.2 rfl) (by omega)
    simp only [glaze_helped.session.masked_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨p, hp⟩
    have ep : p.val = y (.inr en) := by rw [← order_get y, ← hv, hen, ints_get _ _ (by omega), hp]
    step with tabled.2.1 (.inr en) i hen.symm as ⟨q, hq⟩
    have := abs_le.1 (small en)
    have := abs_le.1 (side (.inr en)).2
    step as ⟨t, ht⟩
    step as ⟨j, hj⟩
    step as ⟨u, hu⟩
    have eu := List.getElem_of_eq hl.1 (i := j.val) (by rw [ints_length]; omega)
    simp only [ints, List.getElem_map, List.getElem_range] at eu
    have := abs_lt.1 (mask_small c "pingo/late" nm (sizes.drop 258) (fun k h => sizes_small k (List.mem_of_mem_drop h)) j.val (by omega))
    rw [← eu, ← hu] at this
    step as ⟨t1, ht1⟩
    step as ⟨v1, hv1⟩
    refine ⟨_, rfl, by omega, ?_⟩
    have g : G[i.val]'(by omega) = t1.val := by
      have ej : j.val = en.index - 258 := by
        have : en.index = i.val := hen
        omega
      rw [← getElem!_pos G i.val (by omega), ← hen, hG, order_get, ht1, ht, ep, hq, hu, eu, ej]
      simp only [Sum.elim_inr, Relation.Entry.centre]
    rw [List.take_succ_eq_append_getElem (by omega), ← hw, g, hv1]
    simp [ints]
  · intro it it' w e ⟨_, hw⟩
    simp only [glaze_helped.session.masked_all_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rw [hw, List.take_of_length_le (by simp [lG])]⟩

end

end Refine.PingoHelped.Ahead
