import Refine.MoulinHelpedSealed.Layer.Proof.Base
/-! # Sealing a message -/
noncomputable section
namespace Refine.HelpedLayer
open Rust hiding le span_loop slice_eq array_eq
open MoulinHelped hiding inner
open Classical Common MoulinMajority Refine.Moulin Refine.Helped Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} {R : Reading G} {i : Party G} {keys : Party G → Dig} {hedge : Dig} {ch : channel.Channel} {olds news : List (Party G)}

theorem asks_close (w v s last m) : R.asks i keys hedge (.close w v s last m) =
    let due (j) := R.point (.keyed (keys j) (.mark w j i v))
    ((others s i).map fun j => R.point (.keyed (keys j) (.mark w i j v)), if last then (others s i).map fun j => R.point (.markHash v j i (due j)) else [],
      HelpedLayer.under (R.point (.cover w (total ((others s i).map due)) v i)) (List.replicate 48 0 ++ m)) := by
  have pt (x : Point G) : value R.oracle (at' x) = R.point x := rfl
  have zp {α β γ : Type} (l : List α) (f : α → β) (g : α × β → γ) : (l.zip (l.map f)).map g = l.map fun a => g (a, f a) := by induction l <;> simp_all
  have vp {α : Type} (a : α) : value R.oracle (pure a) = a := rfl
  unfold Reading.asks
  rw [Want.real]
  cases last <;> simp only [value_bind, value_mapM, Bool.false_eq_true, if_false, if_true, pt, zp, vp] <;> rw [value_mapM] <;> rfl
theorem total_snoc (l : List Mark) (a : Mark) : total (l ++ [a]) = fun k => total l k ^^^ a k := by
  induction l with
  | nil => funext k; simp [total]; exact (Fin.ext (by rw [Fin.xor_val_of_two_pow (w := 8)]; simp))
  | cons b l ih =>
    funext k
    show b k ^^^ total (l ++ [a]) k = (b k ^^^ total l k) ^^^ a k
    rw [ih]; exact Fin.ext (by simp only [Fin.xor_val_of_two_pow (w := 8), Nat.xor_assoc])
theorem cover_eq (w sum v) : R.point (.cover w sum v i) = R.X.gOf (coverLabel w) [List.ofFn sum, List.ofFn v, R.num i] :=
  funext fun k => by simp only [Reading.point, Reading.input, Reading.bytesAt, nth, k.isLt, dif_pos]; rfl
theorem full_index {N : Usize} (a : Array U8 N) : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) a ()
    ⦃ r => r.val = a.val ⦄ := (spec_ok _).2 (Array.val_to_slice _)
theorem close_spec (h : Seated R ch olds news i keys) {a b : Str} {w : Label} (ha : Labels a (markLabel w)) (hb : Labels b (coverLabel w)) (on)
    {among : Slice Usize} {s} (p : Places (olds ++ news) among.val s) (last : Bool) (m : Slice U8) (hm : 48 + m.val.length ≤ 2 ^ 25) :
    sealed.close (X := R.X.ext) ch a b on among last m ⦃ r => bytes r.1.val = closedBytes (R.asks i keys hedge (.close w (digest on) s last (bytes m.val))) ∧
      bytes (show Octets from r.2).val = List.ofFn (total ((others s i).map fun j => R.point (.keyed (keys j) (.mark w j i (digest on))))) ⦄ := by
  have v1 := mark_val; have v2 := hash_val; have v3 := zeros_val; have few := h.few
  have mx : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  rw [asks_close]
  unfold sealed.close
  refine spec_bind (p.without h) fun o ho => ?_
  generalize eO : others s i = O at ho ⊢
  have lo : o.val.length = O.length := by simpa using congrArg List.length ho
  have at_ (k) (hk : k < o.val.length) : (olds ++ news)[o.val[k].val]? = some O[k] := by
    have := List.getElem_of_eq ho (i := k) (by simpa)
    rwa [List.getElem_map, List.getElem_map] at this
  have ne (k) (hk : k < O.length) : O[k] ≠ i := fun c => by
    have : O[k] ∈ others s i := eO ▸ List.getElem_mem hk
    simp [others, c] at this
  have lO : O.length ≤ 256 := (List.Nodup.subperm (eO ▸ Finset.sort_nodup _ _) fun x hx => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx; exact List.mem_of_getElem? (at_ k (lo ▸ hk))).length_le.trans few
  step as ⟨z, z1, z2⟩
  simp only [secret_new, secret_deref, bind_tc_ok, Std.lift]
  step as ⟨n1, e1⟩; step as ⟨n2, e2⟩; step as ⟨n3, e3⟩; step as ⟨n4, e4⟩
  set give : Party G → Mark := fun j => R.point (.keyed (keys j) (.mark w i j (digest on)))
  set due : Party G → Mark := fun j => R.point (.keyed (keys j) (.mark w j i (digest on)))
  set hashes : Party G → Dig := fun j => R.point (.markHash (digest on) j i (due j))
  have fl {n : ℕ} (f : Party G → Fin n → Fin 256) (l : List (Party G)) : (l.flatMap fun j => List.ofFn (f j)).length = n * l.length := by
    simp [List.length_flatMap, mul_comm]
  refine spec_bind (Pₘ := fun r : Octets => bytes r.val = O.flatMap fun j => List.ofFn (give j)) ?_ fun o1 h1 => ?_
  · unfold sealed.close_loop0
    refine index_loop _ (fun k (r : Octets) => bytes r.val = (O.take k).flatMap fun j => List.ofFn (give j)) _ 0#usize o.len _ (by simp)
      (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
    · intro k it it' r hk e h2
      have hk' : k.val < o.val.length := by simpa using hk
      have lr : r.val.length ≤ 48 * 256 := by have := congrArg List.length h2; rw [fl] at this; simp at this; omega
      simp only [sealed.close_loop0.body, e, bind_tc_ok, secret_deref]
      step as ⟨q, hq⟩
      refine spec_bind (tag_to h ha on (p := q) (hq ▸ at_ _ hk')) fun t ht => ?_
      refine spec_bind (full_index (show Array U8 48#usize from t)) fun u hu => ?_
      step as ⟨r', hr'⟩
      exact ⟨_, rfl, by rw [hr', bytes_append, h2, List.take_add_one, List.getElem?_eq_getElem (lo ▸ hk'), List.flatMap_append, hu]; simpa using ht⟩
    · intro it it' r e h2
      simp only [sealed.close_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [h2, List.take_of_length_le (by simp [lo])]⟩
  refine spec_bind (Pₘ := fun r : Octets × Octets => bytes r.1.val = List.ofFn (total (O.map due)) ∧
    bytes r.2.val = bytes o1.val ++ if last then O.flatMap fun j => List.ofFn (hashes j) else []) ?_ ?_
  · unfold sealed.close_loop1
    refine index_loop _ (fun k (r : Bool × Octets × Octets) => r.1 = last ∧ bytes r.2.1.val = List.ofFn (total ((O.take k).map due)) ∧
      bytes r.2.2.val = bytes o1.val ++ if last then (O.take k).flatMap fun j => List.ofFn (hashes j) else []) _ 0#usize o.len _ (by simp)
      ⟨rfl, by rw [z1, v1]; rfl, by simp⟩ ?_ ?_
    · rintro k it it' ⟨l, sum, r⟩ hk e ⟨rfl, h2, h3⟩
      dsimp only at h2 h3
      have hk' : k.val < o.val.length := by simpa using hk
      have ls : sum.val.length = 48 := by simpa using congrArg List.length h2
      have lr : r.val.length ≤ 112 * 256 := by
        have := congrArg List.length h3; rw [h1, List.length_append, fl] at this
        split at this <;> [rw [fl] at this; skip] <;> simp at this <;> omega
      simp only [sealed.close_loop1.body, e, bind_tc_ok, secret_deref, secret_deref_mut, Std.lift, uncurry_apply_pair, alloc.vec.Vec.deref_mut]
      step as ⟨q, hq⟩
      refine spec_bind (tag_from h ha on (p := q) (hq ▸ at_ _ hk') (ne _ (lo ▸ hk'))) fun t ht => ?_
      refine spec_bind (full_index (show Array U8 48#usize from t)) fun u hu => ?_
      have eu : bytes u.val = List.ofFn (due O[k.val]) := by rw [hu]; simpa using ht
      refine spec_bind (add_spec _ u (by have := congrArg List.length eu; rw [bytes_length, List.length_ofFn] at this; exact (ls.trans this.symm).le)) fun v hv => ?_
      have ev : bytes v.val = List.ofFn (total ((O.take (k.val + 1)).map due)) := by
        rw [hv, eu, List.take_add_one, List.getElem?_eq_getElem (lo ▸ hk'), List.map_append, Option.toList_some, List.map_singleton, total_snoc, show bytes sum.slice.val = _ from h2]
        refine List.ext_getElem (by simp only [List.length_mapIdx, List.length_ofFn]) fun x a b => ?_
        rw [List.getElem_mapIdx, List.getElem_ofFn, List.getElem_ofFn, List.getD_eq_getElem _ _ (by simpa using b), List.getElem_ofFn]
      split
      · next c =>
        step as ⟨q', hq'⟩
        refine spec_bind (h.grouped.number_spec (p := q') (hq' ▸ at_ _ hk')) fun x hx => spec_bind (h.grouped.number_spec h.me) fun y hy => ?_
        refine spec_bind (full_index (show Array U8 48#usize from t)) fun u' hu' => ?_
        refine spec_bind (tag_hash_spec R.X on x y u') fun f hf => ?_
        step as ⟨r', hr'⟩
        refine ⟨_, rfl, c.symm, by simpa using ev, ?_⟩
        rw [hr', bytes_append, h3, if_pos c, List.take_add_one, List.getElem?_eq_getElem (lo ▸ hk'), List.flatMap_append, List.append_assoc, Array.val_to_slice, hf,
          hx, hy, hu', ← hu, eu, ← digest_bytes]
        simp only [Option.toList_some, List.flatMap_singleton]; rfl
      · next c => exact (spec_ok _).2 ⟨_, rfl, (Bool.eq_false_iff.2 c).symm, by simpa using ev, by rw [h3, if_neg c]⟩
    · rintro it it' ⟨l, sum, r⟩ e ⟨-, h2, h3⟩
      simp only [sealed.close_loop1.body, e, bind_tc_ok]
      rw [List.take_of_length_le (by simp [lo])] at h2 h3
      exact (spec_ok _).2 ⟨_, rfl, h2, h3⟩
  rintro ⟨sum, o2⟩ ⟨h2, h3⟩
  dsimp only at h2 h3
  have l2 : o2.val.length ≤ 112 * 256 := by
    have := congrArg List.length h3; rw [h1, List.length_append, fl] at this
    split at this <;> [rw [fl] at this; skip] <;> simp at this <;> omega
  simp only [uncurry_apply_pair]
  step as ⟨o3, h4⟩
  have l3 : o3.val.length ≤ 113 * 256 := by rw [h4]; simp; omega
  step as ⟨o4, h5⟩
  refine spec_bind (h.grouped.number_spec h.me) fun x hx => ?_
  step as ⟨t, back, t1, t2, t3⟩
  have et : bytes t.val = List.replicate 48 0 ++ bytes m.val := by
    rw [t1, h5, h4, List.append_assoc, alloc.vec.Vec.len_val, List.drop_left]; simp; rfl
  refine spec_bind (stream_spec R.X hb _ on x t (by have := congrArg List.length et; simp at this; omega)) fun u hu => (spec_ok _).2 ⟨?_, h2⟩
  have lu : u.val.length = t.val.length := by simpa [HelpedLayer.under] using congrArg List.length hu
  have lt : o2.val.length + t.val.length = o4.val.length := by have := congrArg List.length t1; simp [h5, h4] at this ⊢; omega
  show bytes (back u).val = _
  rw [t3, List.setSlice!, alloc.vec.Vec.len_val, List.take_of_length_le (l := u.val) (by simp; omega), List.drop_of_length_le (by simp; omega), List.append_nil,
    h5, h4, List.append_assoc, List.take_left, bytes_append, hu, et, h3, h1, show sum.deref.val = sum.val from Slice.from_val .., h2, hx, cover_eq, digest_bytes, closedBytes]
  cases last <;> simp only [List.flatMap_map, Bool.false_eq_true, if_false, if_true, List.flatMap_nil]
theorem layer_close (h : Seated R ch olds news i keys) {y due} (hy : Waits y due) (last) (m : Octets) (hm : 48 + m.val.length ≤ 2 ^ 25) :
    sealed.party.Layer.close (X := R.X.ext) y ch last m ⦃ r => Seals R i keys hedge ch olds news last (bytes m.val) (bytes r.1.val) y r.2 ⦄ := by
  unfold sealed.party.Layer.close
  refine spec_bind (taggers_spec h) fun a ha => ?_
  simp only [secret_new, secret_deref, bind_tc_ok]
  refine spec_bind (close_spec (hedge := hedge) h label_view_tag label_view_stream ch.view (among := a.deref) (by simpa [alloc.vec.Vec.deref] using ha) last m.deref
    (by simpa [alloc.vec.Vec.deref] using hm)) ?_
  rintro ⟨o, d⟩ ⟨e1, e2⟩
  exact (spec_ok _).2 ⟨(show m.deref.val = m.val from Slice.from_val ..) ▸ e1, ⟨hy.1, e2⟩, rfl⟩
end Refine.HelpedLayer
