import Refine.Pingo.Proof.Bound.Take
import Refine.Pingo.Proof.Bound.Prove.Loose
import Refine.Pingo.Proof.Bound.Prove.Sealed
/-! # The calls under Prove in the bound form -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Refine.Pingo.Signer (sizes entryWidths)
open Pingo.Pv
namespace Bound.Pv
variable {Γ : Family}

theorem named2 (l : String) (h : l ∈ ["pingo/pass", "pingo/seal"]) : Named (Rust.toStr l) l := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> exact ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
theorem sizes_spec : names.bound.sizes false ⦃ v n => nats v.val = sizes ∧ n.val = 258 ⦄ := by
  unfold names.bound.sizes
  simp only [Bool.false_eq_true, if_false, lift, bind_tc_ok]
  step with sizes_eq as ⟨a, ha⟩
  step as ⟨v, hv⟩
  exact ⟨by rw [hv, to_slice_val, ha], LEAF_val⟩
theorem concat_spec (hw : Words64) (s : Slice Digest) (hs : s.length ≤ 32) :
    alloc.slice.Slice.concat (Slice.Insts.AllocSliceConcatTVec core.clone.CloneU8 (Array.Insts.CoreBorrowBorrowSlice U8 64#usize)) s ⦃ v =>
      bytes v.val = (s.val.map dig).flatMap List.ofFn ∧ v.length = 64 * s.length ⦄ := by
  have j : ∀ l : List Digest, alloc.slice.joined core.clone.CloneU8 (Array.Insts.CoreBorrowBorrowSlice U8 64#usize) l = ok (l.flatMap (·.val)) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      obtain ⟨t, e, ht⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := a.to_slice) (fun _ _ => rfl))
      simp only [alloc.slice.joined, _root_.Array.Insts.CoreBorrowBorrowSlice.borrow, bind_tc_ok, e, ih, ← ht, to_slice_val, List.flatMap_cons]
  have l : (s.val.flatMap (·.val)).length = 64 * s.length := by
    rw [List.length_flatMap, List.map_congr_left (g := fun _ => 64) (by simp)]; simp [mul_comm]
  have := hw.max
  simp only [alloc.slice.Slice.concat, _root_.Slice.Insts.AllocSliceConcatTVec.concat, j, bind_tc_ok]
  rw [dif_pos (by omega), spec_ok]
  refine ⟨?_, by simpa using l⟩
  simp only [List.flatMap_map, ofFn_dig]
  simp [bytes, List.map_flatMap]
theorem seal_spec (hx : Laws) (ct : Digest) (k party : Usize) (sent : Slice U8) (good : U8) (t : Slice U8) (hs : sent.length = 2) (ht : t.length < 2 ^ 32) :
    names.bound.seal ct k party sent good t ⦃ r =>
      Gives r (stream cshake "pingo/seal" [bytes ct.val, two k.val, two party.val, bytes sent.val, [byte good], bytes t.val]) 0 ⦄ := by
  unfold names.bound.seal
  simp only [lift, bind_tc_ok]
  step as ⟨u, hu⟩
  step as ⟨v, hv⟩
  refine spec_mono (hx.xof _ _ (named2 _ (by simp)) _ (by simp; scalar_tac)) fun r hr => ?_
  simpa [Rust.parts, hu, hv, show bytes [good] = [byte good] from rfl] using hr
/-- The proof, or zeros, and its bytes under the seal. -/
theorem cover_spec (hw : Words64) (out : alloc.vec.Vec U8) (g : U8) (z : alloc.vec.Vec U8) (s f) (hs : Gives s f 0) (good : Bool)
    (hg : g.val = if good then 255 else 0) (lo : out.length < 2 ^ 32) (lz : z.length < 2 ^ 32) :
    session.bound.Pool.prove_loop2 ⟨0#usize, z.len⟩ out ⟨g⟩ ⟨z⟩ s ⦃ o y => let p := if good then bytes z.val else .replicate z.length 0
      bytes y.val.val = p ∧ bytes o.val = bytes out.val ++ xor p (read f 0 p.length) ⦄ := by
  have mx := hw.max
  set p : Bytes := if good then bytes z.val else .replicate z.length 0 with hp
  have lp : p.length = z.val.length := by rw [hp]; split <;> simp
  unfold session.bound.Pool.prove_loop2
  refine index_loop _ (fun k (y : alloc.vec.Vec U8 × zeroize.Zeroizing (alloc.vec.Vec U8) × mldsa.keccak.Stream) => Gives y.2.2 f k ∧
    bytes y.2.1.val.val = p.take k ++ (bytes z.val).drop k ∧ bytes y.1.val = bytes out.val ++ xor (p.take k) (read f 0 k)) _ _ _ _ (by simp)
    ⟨hs, by simp, by simp [xor]⟩ ?_ ?_
  · rintro i it it' ⟨o, y, t⟩ hi e ⟨h1, h2, h3⟩
    have hi : i.val < z.val.length := by simpa using hi
    dsimp only at h1 h2 h3
    have ly : y.val.val.length = z.val.length := by simpa [lp, hi.le] using congrArg List.length h2
    have lo' : o.val.length = out.val.length + i.val := by simpa [xor, lp, hi.le, Mldsa.read] using congrArg List.length h3
    simp only [session.bound.Pool.prove_loop2.body, e, bind_tc_ok, lift, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨a, back, ha, hb⟩
    subst hb
    step as ⟨a', ha'⟩
    have ea : byte a' = p[i.val]'(by omega) := by
      have e1 : byte a = (bytes z.val)[i.val]'(by simpa using hi) := by
        have := List.getElem_of_eq h2 (i := i.val) (by simpa [ly] using hi)
        rw [List.getElem_append_right (by simp)] at this
        simpa [bytes, ← ha, lp, hi.le] using this
      have e2 : a' = a &&& g := by rw [ha']; simp
      cases good
      · obtain rfl : g = 0#u8 := UScalar.eq_of_val_eq hg
        simp only [hp, e2, Bool.false_eq_true, if_false, List.getElem_replicate]
        exact Fin.ext (by simp [byte])
      · obtain rfl : g = 255#u8 := UScalar.eq_of_val_eq hg
        simp only [hp, e2, if_true, ← e1]
        refine Fin.ext ?_
        have : a.val < 2 ^ 8 := a.hBounds
        simp only [byte, UScalar.val_and]
        exact (Nat.and_two_pow_sub_one_eq_mod a.val 8).trans (Nat.mod_eq_of_lt this)
    step with Mldsa.byte_spec t h1 as ⟨u, t', hu, ht⟩
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, ht, ?_, ?_⟩
    · have : bytes (y.val.set i (a &&& g)).val = (bytes y.val.val).set i.val (byte a') := by rw [ha']; simp [bytes, List.map_set]
      rw [this, h2, ea, List.set_append_right _ _ (by simp), List.drop_eq_getElem_cons (l := bytes z.val) (by simpa using hi),
        List.take_succ_eq_append_getElem (l := p) (by omega), List.append_assoc, List.length_take, Nat.min_eq_left (by omega), Nat.sub_self]
      rfl
    · have rs : read f 0 (i.val + 1) = read f 0 i.val ++ [f i.val] := by simp [Mldsa.read, List.ofFn_succ_last, -List.ofFn_succ]
      have bx : byte (a' ^^^ u) = byte a' ^^^ byte u := Fin.ext (by rw [Fin.xor_val_of_two_pow (w := 8)]; simp [byte])
      rw [ho', bytes_append, h3, List.take_succ_eq_append_getElem (l := p) (by omega), rs, xor, xor, List.zipWith_append (by simp [Mldsa.read]; omega), ← ea, ← hu]
      simp [bytes, bx]
  · rintro it it' ⟨o, y, t⟩ e ⟨-, h2, h3⟩
    simp only [session.bound.Pool.prove_loop2.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, ← lp, List.take_length] at h2 h3
    exact ⟨by rw [h2, List.drop_of_length_le (by simp [lp]), List.append_nil], h3⟩
theorem fold_bytes (hw : Words64) (f : Std.Array field.Fe 19#usize) (y) (hf : Holds f.val y) (v : alloc.vec.Vec U8) (lv : v.length < 2 ^ 60) :
    session.bound.Pool.prove_loop0 ⟨0#usize, params.FOLD⟩ ⟨f⟩ ⟨v⟩ ⦃ r => bytes r.val.val = bytes v.val ++ y.flatMap putF ⦄ := by
  have mx := hw.max
  have f19 : params.FOLD.val = 19 := by simp [params.FOLD]
  unfold session.bound.Pool.prove_loop0
  refine index_loop _ (fun k (w : zeroize.Zeroizing (alloc.vec.Vec U8)) => bytes w.val.val = bytes v.val ++ (f.val.take k).flatMap (fun a => putF (fe a)) ∧
    w.val.length = v.length + 32 * k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' w hi e ⟨h1, h2⟩
    have hi : i.val < 19 := by omega
    simp only [session.bound.Pool.prove_loop0.body, e, bind_tc_ok, lift, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨x, hx⟩
    step with encode_spec x (hf.1 _ (hx ▸ List.getElem_mem _)) as ⟨b, hb⟩
    step with extend_spec w.val b.to_slice (by simp; scalar_tac) as ⟨u, hu⟩
    exact ⟨_, rfl, by rw [hu, List.take_succ_eq_append_getElem (by simpa using hi), List.flatMap_append, ← List.append_assoc, ← h1, ← hx]; simp [hb],
      by simp only [alloc.vec.Vec.length, hu] at *; simp; omega⟩
  · intro it it' w e ⟨h1, _⟩
    simp only [session.bound.Pool.prove_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rw [h1, List.take_of_length_le (by simp [f19]), ← hf.2, List.flatMap_map]⟩

variable [Keys] {key : key.Key} {K : Signer Γ} {O : Outside} {live} (c : Ctx key K O live)
include c

/-- A loop over a list of places that appends 32 bytes for each place but the own one. -/
theorem skip_loop {σ : Type} (l : List (Place Γ)) (g : Place Γ → Bytes) (get : σ → List U8) (body) (n : Usize) (s : σ) (hn : n.val = l.length)
    (hl : l.length ≤ 17) (h0 : (get s).length < 2 ^ 32)
    (hs : ∀ (i : Usize) it it' v (h : i.val < l.length), nextOf it = ok (some i, it') → (get v).length < 2 ^ 33 → body (it, v) ⦃ r => ∃ v', r = .cont (it', v') ∧
      if l[i.val] = K.j then v' = v else bytes (get v') = bytes (get v) ++ g l[i.val] ∧ (get v').length = (get v).length + 32 ⦄)
    (hd : ∀ it it' v, nextOf it = ok (none, it') → body (it, v) = ok (.done v)) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => bytes (get r) = bytes (get s) ++ (l.filter (· ≠ K.j)).flatMap g ∧ (get r).length ≤ (get s).length + 32 * 17 ⦄ := by
  refine index_loop body (fun k v => bytes (get v) = bytes (get s) ++ ((l.take k).filter (· ≠ K.j)).flatMap g ∧ (get v).length ≤ (get s).length + 32 * k)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' v hi e ⟨h1, h2⟩
    refine spec_mono (hs i it it' v (by omega) e (by omega)) ?_
    rintro _ ⟨v', rfl, h⟩
    refine ⟨v', rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by omega), List.filter_append, List.flatMap_append]
    split_ifs at h with q
    · subst h; exact ⟨by simp [h1, q], by omega⟩
    · exact ⟨by simp [h.1, h1, q], by omega⟩
  · intro it it' v e ⟨h1, h2⟩
    rw [hd it it' v e]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h1, hn, List.take_length], by omega⟩
theorem passes_spec (b k : Usize) (ct : Digest) (out : alloc.vec.Vec U8) (ho : out.val = []) :
    session.bound.passes key b ct k out ⦃ r => bytes r.val = (actives K b.val).flatMap (fun p => pass K p (bytes ct.val) k.val K.j p) ∧ r.length < 2 ^ 32 ⦄ := by
  have mx := c.words.max
  have fc := c.facts
  have pos := c.turns.1
  unfold session.bound.passes session.bound.passes_loop
  simp only [arc, bind_tc_ok]
  step with (Ctx.turns_spec c) as ⟨n, hn⟩
  step as ⟨t, ht⟩
  step with ((seats Γ K.j _ c.row).2.1 t (by rw [ht, hn]; exact Nat.mod_lt _ pos)).1 as ⟨act, ha⟩
  simp only [ht, hn, seat_mod] at ha
  obtain ⟨la, ga⟩ := get_of_map ha
  refine spec_mono (skip_loop c ((List.finRange _).map (Γ.seat K.j b.val)) (fun p => pass K p (bytes ct.val) k.val K.j p) (·.val) _ _ out
    (by simp [la]) (by simp; omega) (by simp [ho]) ?_ ?_) fun r hr => ⟨by simpa [ho, actives] using hr.1, by have := hr.2; simp [ho] at this; scalar_tac⟩
  · intro i it it' v hi e lv
    have hi : i.val < Γ.row.active := by simpa using hi
    simp only [session.bound.passes_loop.body, e, bind_tc_ok, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    step as ⟨u, hu⟩
    have eu : u.val = (Γ.seat K.j b.val ⟨i.val, hi⟩).val := hu ▸ ga ⟨i.val, hi⟩ (by omega)
    have pl := c.isKey.set.2
    split
    · rename_i q
      have q : Γ.seat K.j b.val ⟨i.val, hi⟩ ≠ K.j := fun g => by rw [g] at eu; scalar_tac
      step as ⟨u1, hu1⟩
      step with c.set_spec K.j key.place pl as ⟨w, hw⟩
      step as ⟨u2, hu2⟩
      step with c.set_spec _ u2 (hu2 ▸ hu ▸ eu) as ⟨w2, hw2⟩
      step with pass_spec c _ K.j _ u1 k w w2 ct (hu1 ▸ hu ▸ eu) hw hw2 as ⟨y, hy⟩
      simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Nm.full_index, bind_tc_ok]
      step with extend_spec v y.val.to_slice (by simp; scalar_tac) as ⟨v1, hv⟩
      exact ⟨_, rfl, by rw [if_neg q]; exact ⟨by simp [hv, hy], by simp [hv]⟩⟩
    · rename_i q
      exact (spec_ok _).2 ⟨_, rfl, by rw [if_pos (Fin.ext (by scalar_tac))]⟩
  · intro it it' v e; simp [session.bound.passes_loop.body, e]
theorem toward_spec (party k : Usize) (hp : party.val = K.party K.j) (ct : Digest) (out : alloc.vec.Vec U8) (ho : out.val = []) :
    session.bound.Pool.prove_loop1 ⟨0#usize, key.group.val.d.row.t⟩ key.group key.set key.place key.seeds key.pairs key.turns party ct k ⟨out⟩ ⦃ r =>
      bytes r.val.val = (others K).flatMap (fun p => pass K p (bytes ct.val) k.val p K.j) ∧ r.val.length < 2 ^ 32 ⦄ := by
  have mx := c.words.max
  have fc := c.facts
  unfold session.bound.Pool.prove_loop1
  refine spec_mono (skip_loop c (List.finRange _) (fun p => pass K p (bytes ct.val) k.val p K.j) (fun z : zeroize.Zeroizing (alloc.vec.Vec U8) => z.val.val)
    _ _ ⟨out⟩ (by simp [c.row.1.T]) (by simp; omega) (by simp [ho]) ?_ ?_) fun r hr =>
      ⟨by simpa [ho, others] using hr.1, by have := hr.2; simp [ho] at this; scalar_tac⟩
  · intro i it it' v hi e lv
    have hi : i.val < Γ.row.T := by simpa using hi
    have pl := c.isKey.set.2
    simp only [session.bound.Pool.prove_loop1.body, e, bind_tc_ok, List.getElem_finRange, Fin.cast_mk, uncurry_apply_pair,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    split
    · rename_i q
      have q : (⟨i.val, hi⟩ : Place Γ) ≠ K.j := fun g => by rw [← g] at pl; scalar_tac
      step with c.set_spec ⟨i.val, hi⟩ i rfl as ⟨w, hw⟩
      step with pass_spec c ⟨i.val, hi⟩ _ K.j i k w party ct rfl hw hp as ⟨y, hy⟩
      simp only [Nm.full_index, bind_tc_ok]
      step with extend_spec v.val y.val.to_slice (by simp; scalar_tac) as ⟨v1, hv⟩
      exact ⟨_, rfl, by rw [if_neg q]; exact ⟨by simp [hv, hy], by simp [hv]⟩⟩
    · rename_i q
      exact (spec_ok _).2 ⟨_, rfl, by rw [if_pos (Fin.ext (by scalar_tac))]⟩
  · intro it it' v e; simp [session.bound.Pool.prove_loop1.body, e]
theorem widths_eq' (v : Slice U8) (h : nats v.val = sizes) :
    widths v.val key.group.val.d.extra = entryWidths Γ ∧ Narrow v.val key.group.val.d.extra ∧ v.length = 311 := by
  obtain ⟨a, -, ha⟩ := spec_imp_exists sizes_eq
  have e : v.val = a.to_slice.val := by
    rw [to_slice_val]; exact List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) (h.trans ha.symm)
  have := widths_eq c a ha
  rw [← e] at this
  exact ⟨this.1, this.2, by simpa [sizes_length] using congrArg List.length h⟩
theorem proof_len_spec {ℓ} (hl : IsLayout K ℓ) : names.bound.proof_len key.group.val.d ℓ false ⦃ r => r.val < 2 ^ 32 ⦄ := by
  have mx := c.words.max
  have ws := widths_sum c
  have top : Nat.clog 2 ℓ.attempts.val ≤ 16 := (Nat.clog_le_iff_le_pow (by norm_num)).2 (by rw [hl.2]; exact c.size.le)
  unfold names.bound.proof_len
  step with depth_spec c.words ℓ.attempts (by have := c.size; have := hl.2; omega) as ⟨i, hi⟩
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step with sizes_spec as ⟨v, n, hv, _⟩
  obtain ⟨w1, w2, w3⟩ := widths_eq' c (alloc.vec.Vec.deref v) (by rw [deref_val]; exact hv)
  step with masked_len_spec c.words _ _ (by omega) w2 as ⟨u, hu⟩
  rw [w1] at hu
  have f : params.FOLD.val = 19 := by simp [params.FOLD]
  step as ⟨e, he⟩
  step as ⟨g, hg⟩
  step as ⟨r, hr⟩
  omega
theorem late_spec (x : Slice U8) (hx : x.length ≤ 95) :
    session.bound.late_known key x false ⦃ KnownIs K "pingo/late" (bytes x.val) (sizes.drop 258) 19 ⦄ := by
  unfold session.bound.late_known
  step with sizes_spec as ⟨v, n, hv, hn⟩
  have lv : v.val.length = 311 := by simpa [sizes_length] using congrArg List.length hv
  step as ⟨s, hs, ls⟩
  have n8 : nats s.val = sizes.drop 258 := by rw [hs, ← hv, hn]; simp [nats, List.map_drop]
  have f19 : params.FOLD.val = 19 := by simp [params.FOLD]
  have nl : Named session.LATE "pingo/late" := by unfold session.LATE; exact named' _ (by simp)
  rw [← n8, ← f19]
  exact known_is c nl _ s params.FOLD hx
    (fun u hu => sizes_small _ (List.mem_of_mem_drop (i := 258) (by rw [← n8]; exact List.mem_map_of_mem hu))) (by scalar_tac) (by omega)

end Bound.Pv
end Refine.Pingo
