import Refine.MoulinHelpedSealed.Layer.Proof.Take
import Refine.MoulinHelped.Proof.Rounding.Dither
import Refine.MoulinHelped.Core.Proof.Encode.Encode
/-! # The calls of the layer -/
noncomputable section
namespace Refine.HelpedLayer
open Rust hiding le span_loop slice_eq array_eq
open MoulinHelped hiding inner
open Classical Common MoulinMajority Refine.Moulin Refine.Helped Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} {R : Reading G} {i : Party G} {keys : Party G → Dig} {hedge : Dig} {ch : channel.Channel} {olds news : List (Party G)}

theorem key64 : committee.KEY.val = 64 := key_val
theorem make_val {T : Type} (n : Usize) (l : List T) (h) : (Array.make n l h).val = l := by simp [Array.make]
theorem ofFn_len {n m : ℕ} (e : n = m) (g : ℕ → Fin 256) : (List.ofFn fun k : Fin n => g k) = List.ofFn fun k : Fin m => g k := by subst e; rfl
theorem full_vec (v : Octets) : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) v () = ok (alloc.vec.Vec.deref v) := by
  simp [alloc.vec.Vec.index, alloc.vec.Vec.deref]; exact Slice.ext _ _ (by simp; rfl)
theorem send_spec {y due} (last) (m : Octets) (h : Fits R i keys ch olds news m) (hy : Waits y due) : sealed.party.Layer.send (X := R.X.ext) y ch last m ⦃ r =>
    Leaves R i keys hedge ch olds news last (bytes m.val) (bytes r.1.val) y r.2 ⦄ := by
  unfold sealed.party.Layer.send Leaves
  rw [if_pos hy.1]
  by_cases c : 3 ≤ ch.round.val
  · rw [if_pos (by scalar_tac)]; simp only [if_pos c]; exact layer_close (h c).1 hy last m (h c).2
  · rw [if_neg (by scalar_tac)]; simp only [if_neg c]; exact (spec_ok _).2 ⟨rfl, rfl⟩
theorem asks_view (th r list) : R.asks i keys hedge (.hash (.view th r list)) =
    R.X.hashOf "view" [List.ofFn th, R.common r, R.listed.flatMap fun j => List.ofFn (list j)] := funext fun k => by
  show nth (R.X.hashOf _ _) k = _
  simp [nth]
theorem chains_view {v : Array U8 64#usize} {c : Slice U8} {t : Octets} {r list} (hc : bytes c.val = R.common r)
    (ht : bytes t.val = R.listed.flatMap fun j => List.ofFn (list j)) (ne : R.listed ≠ []) :
    channel.chained (X := R.X.ext) v c (alloc.vec.Vec.deref t) ⦃ a => digest a = R.asks i keys hedge (.hash (.view (digest v) r list)) ⦄ := by
  refine spec_mono (chained_tail R.X v c _ fun e => ne ?_) fun a ea => by rw [ea, asks_view, digest_bytes, hc, deref_val, ht]
  have := congrArg List.length ht
  rw [flat_length, bytes_length, ← deref_val, e] at this
  exact List.length_eq_zero_iff.1 (by simpa using this.symm)
theorem is_empty_eq (v : Octets) : alloc.vec.Vec.is_empty Global v = ok (decide (v.val = [])) := by
  unfold alloc.vec.Vec.is_empty; cases v.val <;> simp
theorem Waits.empty {y due} (h : Waits y due) : (show Octets from y.due).val = [] ↔ due = none := by
  have := congrArg List.length h.2
  rw [← List.length_eq_zero_iff]; cases due <;> simp_all
theorem waits_none {y : sealed.party.Layer} (h : y.on = true) : Waits { y with due := alloc.vec.Vec.new U8 } none := ⟨h, rfl⟩

theorem idle_spec (hw : System.Platform.numBits = 64) (h : Seated R ch olds news i keys) (hl : R.listed = olds ++ news) {y due} (hy : Waits y (some due)) (last)
    (hr : ch.round.val < 2 ^ 32) (incoming : Slice U8) {inner list} (T : Tested R i keys hedge (some due) (bytes incoming.val) (.inr (inner, list))) :
    sealed.party.Layer.idle (X := R.X.ext) y ch last incoming ⦃ r => ∃ out, r.1 = .Ok out ∧ r.2.2 = { ch with tail := r.2.2.tail, view := r.2.2.view, round := r.2.2.round } ∧
      bytes r.2.2.tail.val = list ∧ r.2.2.round.val = ch.round.val + 1 ∧ digest r.2.2.view = R.X.hashOf "view" [bytes ch.view.val, (unframe inner).1, list] ∧
      Seals R i keys hedge r.2.2 olds news last [] (bytes out.val) y r.2.1 ⦄ := by
  have mx := wide_max hw
  have pre : inner <+: bytes incoming.val ∧ list ≠ [] := by
    generalize e : (Sum.inr (inner, list) : Abort ⊕ _) = o at T
    cases T with
    | short => cases e
    | long W _ =>
      split_ifs at e
      cases e
      refine ⟨by rw [W.whole, List.append_assoc]; exact List.prefix_append _ _, fun c => ?_⟩
      have := congrArg List.length c
      have := (List.getElem?_eq_some_iff.1 h.me).1
      rw [flat_length, hl] at *; simp only [List.length_nil] at *; omega
  have ln := pre.1.length_le
  rw [bytes_length] at ln
  unfold sealed.party.Layer.idle
  simp only [secret_deref, bind_tc_ok, is_empty_eq, decide_eq_false (mt hy.empty.1 nofun), Bool.false_eq_true, not_false_eq_true, decide_true, req_true, try_ok]
  refine spec_bind (take_spec hw h hl hy incoming T) ?_
  rintro ⟨_, _, _⟩ ⟨rfl, n, tail, rfl, hn, rfl, ht⟩
  simp only [uncurry_apply_pair, try_ok, bind_tc_ok]
  step as ⟨s, s1, s2⟩
  have bs : bytes s.val = inner := by rw [s1, List.slice_zero_j, bytes_take, hn, ← List.prefix_iff_eq_take.1 pre.1]
  refine spec_bind (parts_cut hw s) fun a ⟨p0, p1, ea, c0, c1, c2, _⟩ => ?_
  have lS : s.val.length = inner.length := by rw [← bs, bytes_length]
  step as ⟨a0, e0⟩
  step as ⟨a1, e1⟩
  obtain rfl : a0 = p0 := by simp [e0, ea]
  obtain rfl : a1 = p1 := by simp [e1, ea]
  step as ⟨c, q1, _⟩
  have bc : bytes c.val = (unframe inner).1 := by
    obtain ⟨z, ez⟩ := pre.1
    rw [q1, bytes_slice, ← ez, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega), ← bs, c2]
  refine spec_bind (chained_tail R.X _ c _ (by rw [deref_val]; exact fun e => pre.2 (by rw [← ht, e]; rfl))) fun v ev => ?_
  step as ⟨r1, er⟩
  refine spec_bind (layer_close (hedge := hedge) (ch := { ch with tail := tail, view := v, round := r1 }) ⟨h.rising, h.few, h.old, h.new, h.number, h.me, h.keys⟩
    (waits_none hy.1) last _ (by simp)) fun r hr => (spec_ok _).2 ⟨_, rfl, rfl, ht, er, by rw [ev, bc, deref_val, ht], hr⟩
theorem idle_fails (hw : System.Platform.numBits = 64) (h : Seated R ch olds news i keys) (hl : R.listed = olds ++ news) {y due} (hy : Waits y (some due)) (last)
    (incoming : Slice U8) {a} (T : Tested R i keys hedge (some due) (bytes incoming.val) (.inl a)) :
    sealed.party.Layer.idle (X := R.X.ext) y ch last incoming ⦃ r => r.1 = .Err a ∧ r.2.2 = closed ch ∧ Waits r.2.1 none ⦄ := by
  unfold sealed.party.Layer.idle
  simp only [secret_deref, bind_tc_ok, is_empty_eq, decide_eq_false (mt hy.empty.1 nofun), Bool.false_eq_true, not_false_eq_true, decide_true, req_true, try_ok]
  refine spec_bind (take_spec hw h hl hy incoming T) ?_
  rintro ⟨_, _, _⟩ ⟨rfl, rfl, rfl⟩
  simp only [uncurry_apply_pair, try_err, try_back, bind_tc_ok]
  exact (spec_ok _).2 ⟨rfl, rfl, waits_none hy.1⟩

theorem name_bytes : bytes sealed.NAME.val = text "sealed" := by unfold sealed.NAME; decide +kernel
theorem task_spec (y : Slice U8) : sealed.inner_task y ⦃ r => match r with
    | .Ok t => bytes y.val = bytes t.val ++ encode [text "sealed"] | .Err a => a = .Task ∧ ¬ encode [text "sealed"] <:+ bytes y.val ⦄ := by
  unfold sealed.inner_task
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (encode_spec _ (by simp only [parts, Array.val_to_slice, make_val, List.map_cons, List.map_nil, name_bytes]; decide +kernel)) fun last e => ?_
  replace e : bytes (alloc.vec.Vec.val last) = encode [text "sealed"] := by simpa only [parts, Array.val_to_slice, make_val, List.map_cons, List.map_nil, name_bytes] using e
  rw [← e]
  simp only [secret_deref, bind_tc_ok, full_vec]
  by_cases c : y.len ≥ alloc.vec.Vec.len last
  · rw [if_pos c]
    simp only [LawfulMonad.bind_assoc]
    step as ⟨n, hn⟩
    step as ⟨s, s1, _⟩
    simp only [Rust.slice_eq, bind_tc_ok, deref_val]
    by_cases d : s.val = alloc.vec.Vec.val last
    · simp only [d, decide_true, req_true, try_ok, bind_tc_ok]
      step as ⟨n', hn'⟩
      step as ⟨t, t1, _⟩
      rw [t1, List.slice_zero_j, ← d, s1, ← bytes_append, show n'.val = n.val by omega, List.take_append_drop]
    · simp only [d, decide_false, req_false, try_err, try_back, bind_tc_ok, spec_ok, true_and]
      intro u
      refine d (bytes_inj.1 ?_)
      rw [s1, bytes_drop, List.suffix_iff_eq_drop.1 u]; congr 1; simp; scalar_tac
  · simp only [if_neg c, bind_tc_ok, req_false, try_err, try_back, spec_ok, true_and]
    intro u
    have := u.length_le
    simp only [bytes_length] at this; scalar_tac
theorem asks_expects (v j y) : R.asks i keys hedge (.expects v j y) = decide (y = R.point (.keyed (keys j) (.mark .view j i v))) := value_map _ _ _
theorem find_zip {α : Type} (f : α → Bool) : ∀ l : List α, ((l.zip (l.map f)).find? (!·.2)).map (·.1) = l.find? (!f ·)
  | [] => rfl
  | a :: l => by cases e : f a <;> simp [List.find?, e, find_zip f l]
theorem handed_spec (h : Seated R ch olds news i keys) {y due} (hy : Waits y due) (tags : Slice U8) :
    sealed.party.Layer.handed (X := R.X.ext) y ch tags ⦃ r => let l := others (olds ++ news).toFinset i
      (due = none ∨ tags.val.length ≠ 48 * l.length → r = .OutOfTurn) ∧ ∀ marks : Party G → Mark, due ≠ none → bytes tags.val = l.flatMap (fun j => List.ofFn (marks j)) →
        Names r ((l.find? fun j => !decide (marks j = R.point (.keyed (keys j) (.mark .view j i (digest ch.view))))).elim .nothing .complaint) ⦄ := by
  have few := h.few; have mv := mark_val
  generalize hl : others (olds ++ news).toFinset i = l
  have ne (j) (hj : j ∈ l) : j ≠ i := by rw [← hl, others, Finset.mem_sort] at hj; exact (Finset.mem_erase.1 hj).1
  unfold sealed.party.Layer.handed
  refine spec_bind h.grouped.size_spec fun n hn => spec_bind (span_spec _ _ (by simp)) fun v ev => ?_
  refine spec_bind (Places.without h (h.grouped.all (l := (alloc.vec.Vec.deref v).val) (by rw [deref_val, ev, hn]; rfl))) fun o eo => ?_
  rw [hl] at eo
  have lo : o.val.length = l.length := by simpa using congrArg List.length eo
  have at' (k) (hk : k < o.val.length) : (olds ++ news)[(o.val[k]).val]? = some (l[k]'(lo ▸ hk)) := by
    have := congrArg (·[k]?) eo
    simpa only [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (lo ▸ hk), Option.map_some, Option.some.injEq] using this
  have ll : l.length ≤ 256 := by
    rw [← hl, others, Finset.length_sort]; exact Finset.card_erase_le.trans ((List.toFinset_card_le _).trans few)
  refine spec_bind h.grouped.size_spec fun f hf => ?_
  simp only [secret_deref, bind_tc_ok, is_empty_eq]
  by_cases c : due = none
  · rw [if_pos (decide_eq_true (hy.empty.2 c))]; exact (spec_ok _).2 ⟨fun _ => rfl, fun _ a => absurd c a⟩
  rw [if_neg (by simpa using mt hy.empty.1 c)]
  step as ⟨w, hw⟩
  by_cases d : tags.val.length = 48 * l.length
  swap
  · rw [if_pos (by simp only [bne_iff_ne, ne_eq]; scalar_tac)]
    exact (spec_ok _).2 ⟨fun _ => rfl, fun marks _ e => absurd (by rw [← bytes_length, e, flat_length]) d⟩
  rw [if_neg (by simp only [bne_iff_ne, ne_eq, not_not]; scalar_tac)]
  let bad (k : ℕ) : Prop := ∃ j ∈ l[k]?, ((bytes tags.val).drop (48 * k)).take 48 ≠ List.ofFn (R.point (.keyed (keys j) (.mark .view j i (digest ch.view))))
  let I (k : ℕ) (z : Usize) : Prop := (z.val = (olds ++ news).length ∧ ∀ q < k, ¬ bad q) ∨ ∃ q < k, bad q ∧ (∀ q' < q, ¬ bad q') ∧ o.val[q]? = some z
  refine spec_bind (show _ ⦃ z => I l.length z ⦄ from ?_) fun z hz => spec_bind h.grouped.size_spec fun m hm => ?_
  · unfold sealed.party.Layer.handed_loop
    refine index_loop _ I _ 0#usize (alloc.vec.Vec.len o) _ (by simp) (.inl ⟨hf, by simp⟩) ?_ ?_
    · intro k it it' z hk u hI
      have hk' : k.val < o.val.length := by simpa using hk
      simp only [sealed.party.Layer.handed_loop.body, u, bind_tc_ok]
      step as ⟨p, ep⟩
      have ap := at' k.val hk'
      rw [← ep] at ap
      refine spec_bind (tag_from h label_view_tag ch.view ap (ne _ (List.getElem_mem _))) fun t et => ?_
      simp only [secret_deref, full_array, bind_tc_ok]
      step as ⟨a3, e3⟩
      step as ⟨a4, e4⟩
      step as ⟨a5, e5⟩
      step as ⟨s, s1, _⟩
      step as ⟨b, hb⟩
      have hb' : b = true ↔ ¬ bad k.val := by
        rw [hb, Array.val_to_slice, et, s1, bytes_slice, show a5.val - a3.val = 48 by rw [e5, e4, e3, mv]; omega, show a3.val = 48 * k.val by rw [e3, mv]]
        simp [bad, List.getElem?_eq_getElem (lo ▸ hk'), eq_comm]
      split
      · next c1 =>
        refine (spec_ok _).2 ⟨_, rfl, hI.imp (fun a => ⟨a.1, fun q hq => ?_⟩) fun ⟨q, a, b⟩ => ⟨q, by omega, b⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hq with x | rfl
        exacts [a.2 q x, hb'.1 c1]
      · next c1 =>
        refine spec_bind h.grouped.size_spec fun g hg => ?_
        rcases hI with a | ⟨q, a1, a2, a3', a4'⟩
        · rw [if_pos (UScalar.eq_of_val_eq (a.1.trans hg.symm))]
          step as ⟨p', ep'⟩
          exact ⟨_, rfl, .inr ⟨k.val, by omega, not_not.1 (mt hb'.2 c1), a.2, by rw [ep']; simp⟩⟩
        · obtain ⟨hq, rfl⟩ := List.getElem?_eq_some_iff.1 a4'
          have := (List.getElem?_eq_some_iff.1 (at' q hq)).1
          rw [if_neg fun e => by rw [e] at this; omega]
          exact (spec_ok _).2 ⟨_, rfl, .inr ⟨q, by omega, a2, a3', a4'⟩⟩
    · intro it it' z u hI
      simp only [sealed.party.Layer.handed_loop.body, u, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [lo] using hI⟩
  have tell (marks : Party G → Mark) (e : bytes tags.val = l.flatMap fun j => List.ofFn (marks j)) (q) (hq : q < l.length) :
      bad q ↔ marks l[q] ≠ R.point (.keyed (keys l[q]) (.mark .view l[q] i (digest ch.view))) := by
    simp only [bad, List.getElem?_eq_getElem hq, Option.mem_def, Option.some.injEq, exists_eq_left', e, flat_block marks l q (List.getElem?_eq_getElem hq), ne_eq, List.ofFn_inj]
  rcases hz with a | ⟨q, a1, a2, a3, a4⟩
  · rw [if_neg (by scalar_tac)]
    refine (spec_ok _).2 ⟨fun _ => rfl, fun marks _ e => ?_⟩
    rw [List.find?_eq_none.2 fun j hj => ?_]; · rfl
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hj
    simpa using mt (tell marks e q hq).2 (a.2 q hq)
  · obtain ⟨hq, rfl⟩ := List.getElem?_eq_some_iff.1 a4
    have := (List.getElem?_eq_some_iff.1 (at' q hq)).1
    rw [if_pos (by scalar_tac)]
    refine spec_bind (h.grouped.point_spec (at' q hq)) fun b hb => (spec_ok _).2 ⟨fun x => (x.elim c (absurd d)).elim, fun marks _ e => ?_⟩
    rw [List.find?_eq_some_iff_getElem.2 ⟨by simpa using (tell marks e q a1).1 a2, q, a1, rfl, fun q' hq' => by simpa using mt (tell marks e q' (by omega)).2 (a3 q' hq')⟩]
    exact ⟨b, rfl, hb⟩
theorem runs_handed (a : Proc G) (marks) : R.runs i keys hedge (a.handed i marks) = some (((others (taggers a.t a.depth) i).find? fun j =>
    !decide (marks j = R.point (.keyed (keys j) (.mark .view j i a.th)))).elim .nothing .complaint, { a with live := false }) := by
  simp only [Reading.runs, Proc.handed, value_bind, value_mapM]
  simp only [want, value, asks_expects, Proc.drop]
  rw [← find_zip (fun j => decide (marks j = R.point (.keyed (keys j) (.mark .view j i a.th)))), Option.elim_map]; rfl
theorem kind_byte (k : group.Kind) : byte (IScalar.hcast .U8 (read_discriminant k)) = kindByte k := by
  refine Fin.ext ?_
  cases k
  · show (IScalar.hcast .U8 1#isize).val = 1; rw [IScalar.hcast_val_eq]; simp
  · show (IScalar.hcast .U8 2#isize).val = 2; rw [IScalar.hcast_val_eq]; simp
  · show (IScalar.hcast .U8 3#isize).val = 3; rw [IScalar.hcast_val_eq]; simp
  · show (IScalar.hcast .U8 4#isize).val = 4; rw [IScalar.hcast_val_eq]; simp
theorem draw_spec {x s} (kind joins) (key : Slice U8) (hx : SourceIs x hedge s) (hk : bytes key.val = R.key i) (hp : R.purpose = [kindByte kind, if joins then 1 else 0]) :
    sealed.Source.draw (X := R.X.ext) x kind joins key ⦃ r => bytes (show Octets from r).val =
      List.ofFn (R.asks i keys hedge (.nonce s)) ++ List.ofFn (R.point (.secret (R.point (.draw hedge s)) i s.1)) ⦄ := by
  have kv := key64
  have per : bytes (core.num.U64.to_le_bytes x.period).val = le 8 s.1 := by rw [Helped.u64_to_le, hx.2.2]
  unfold sealed.Source.draw
  simp only [Std.lift, bind_tc_ok, secret_deref, secret_new, secret_deref_mut, full_vec, full_array]
  refine spec_bind (R.X.prf_spec _ label_draw' _) fun st o => spec_bind (opened_bytes o 64#usize (by simp)) ?_
  rintro ⟨a, _⟩ ea
  have ea : bytes a.val = List.ofFn (R.point (.draw hedge s)) := by
    rw [ea]; simp only [parts, Array.val_to_slice, make_val, List.map_cons, List.map_nil, deref_val, per, hx.1, hx.2.1, bytes_cons, bytes_nil, kind_byte]
    rw [show byte (UScalar.cast_fromBool .U8 joins) = if joins then 1 else 0 by cases joins <;> rfl, ← hp]; rfl
  simp only [uncurry_apply_pair]
  step as ⟨n, hn⟩
  step as ⟨v, hv⟩
  have lv : v.val.length = 128 := by rw [hv]; simp; omega
  refine spec_bind (R.X.prf_spec _ label_nonce _) fun s8 o8 => ?_
  step as ⟨s9, back, e9, l9, hb⟩
  refine spec_bind (opened_fill o8 s9 (by scalar_tac)) ?_
  rintro ⟨_, s10⟩ e10
  simp only [uncurry_apply_pair]
  refine spec_bind (R.X.prf_spec _ label_secret _) fun s14 o14 => ?_
  have l10 : s10.val.length = 64 := by rw [← bytes_length, e10]; simp; scalar_tac
  step as ⟨s15, back', e15, l15, hb'⟩
  have lb : (back s10).val.length = 128 := by rw [hb]; simp [lv]
  have l15 : s15.val.length = 64 := by rw [e15]; simp [lb, kv]
  refine spec_bind (opened_fill o14 s15 (by omega)) ?_
  rintro ⟨_, s16⟩ e16
  simp only [uncurry_apply_pair, spec_ok]
  have l9 : s9.val.length = 64 := by rw [← kv]; exact l9
  rw [ofFn_len l9] at e10; rw [ofFn_len l15] at e16
  have l16 : s16.val.length = 64 := by rw [← bytes_length, e16]; simp
  simp only [parts, Array.val_to_slice, make_val, List.map_cons, List.map_nil, per, hk, ea] at e10 e16
  have : (back' s16).val = s10.val ++ s16.val := by
    rw [hb', hb, kv]; simp [List.setSlice!, l10, l16, lv, List.take_of_length_le, List.drop_of_length_le]
  rw [this, bytes_append, e10, e16]; rfl
theorem full_mut {N : Usize} (a : Array U8 N) : core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFullSlice U8)) a () =
    ok (a.to_slice, a.from_slice) := by
  simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeFullSlice.index_mut]
theorem wide_spec (hw : System.Platform.numBits = 64) (h : Seated R ch olds news i keys) {y due sv} (inner : Slice U8) (hy : Waits y due) (hr : ch.round.val = 23)
    (hs : bytes (show Octets from y.secret).val = List.ofFn (sv : Dig)) (ht : ch.tail.val ≠ []) : sealed.party.Layer.wide_seed (X := R.X.ext) y ch inner ⦃ r =>
      r.2 = { y with secret := alloc.vec.Vec.new U8 } ∧
      digest r.1 = R.point (.seeds sv (R.X.hashOf "view" [bytes ch.view.val, (unframe (bytes inner.val)).1, bytes ch.tail.val]) i) 0 ⦄ := by
  have ls : (show Octets from y.secret).val.length = 64 := by rw [← bytes_length, hs]; simp
  unfold sealed.party.Layer.wide_seed
  simp only [secret_new, secret_deref, secret_deref_mut, bind_tc_ok, Std.lift]
  rw [if_pos (UScalar.eq_of_val_eq hr), if_pos (UScalar.eq_of_val_eq (by simpa using ls)), take_secret]
  simp only [bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (parts_cut hw inner) fun a ⟨p0, p1, ea, c0, c1, c2, _⟩ => ?_
  step as ⟨a0, e0⟩
  step as ⟨a1, e1⟩
  obtain rfl : a0 = p0 := by simp [e0, ea]
  obtain rfl : a1 = p1 := by simp [e1, ea]
  rw [if_pos hy.1]
  step as ⟨c, q1, _⟩
  refine spec_bind (chained_tail R.X _ c _ (by rwa [deref_val])) fun v ev => spec_bind (h.grouped.number_spec h.me) fun nb en => ?_
  refine spec_bind (R.X.prf_spec _ label_seeds _) fun st o => ?_
  simp only [full_mut, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (opened_fill o _ (by simp)) ?_
  rintro ⟨_, s9⟩ e9
  rw [ofFn_len (m := 64) (by simp)] at e9
  have l9 : s9.val.length = 64 := by rw [← bytes_length, e9]; simp
  refine (spec_ok _).2 ⟨rfl, List.ofFn_injective ?_⟩
  rw [digest_bytes, show (Array.from_slice _ s9).val = s9.val by simp [l9], e9, ← deref_val ch.tail, ← c2, ← bytes_slice, ← q1, ← ev]
  simp only [parts, Array.val_to_slice, make_val, List.map_cons, List.map_nil, deref_val, hs, en, ← digest_bytes]
  exact congrArg List.ofFn (funext fun k => by simp only [Reading.point, Fin.val_zero, Nat.mul_zero, Nat.zero_add]; rfl)
theorem commitments_total (X : Tables) (seeds nonce : Slice U8) (nb) (h : seeds.val.length ≤ 4096) : prepare.seed_commitments (X := X.ext) seeds nonce nb ⦃ _ => True ⦄ := by
  have kv := key64
  unfold prepare.seed_commitments prepare.seed_commitments_loop
  simp only [empty_eq, bind_tc_ok]
  step as ⟨n, hn⟩
  have hn : n.val = seeds.val.length / 64 := by rw [hn, kv]; simp
  refine index_loop _ (fun k (r : Octets) => r.val.length ≤ 192 * k) _ 0#usize n _ (by simp) (by simp) ?_ ?_
  · intro k it it' z hk u hI
    simp only [prepare.seed_commitments_loop.body, u, bind_tc_ok]
    step as ⟨a, _⟩
    step as ⟨b, _⟩
    step as ⟨c, _⟩
    step as ⟨s, _⟩
    refine spec_bind (Audit.seed_commitment_spec X _ _ _ k (by omega)) fun w _ => ?_
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (Code.secret_extend_spec _ _ (by simp; scalar_tac)) fun r e => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [e]; simp; omega
  · intro it it' z u _
    simp only [prepare.seed_commitments_loop.body, u, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, trivial⟩
theorem blocks (g : ℕ → Fin 256) : ∀ n ≤ 64, (List.ofFn fun k : Fin (64 * n) => g k) =
    ((List.finRange 64).filter fun c => c.val < n).flatMap fun c : Fin 64 => List.ofFn fun k : Fin 64 => g (64 * c.val + k.val) := by
  intro n hn
  have e : ((List.finRange 64).filter fun c => c.val < n).map Fin.val = List.range n := by revert n; decide +kernel
  rw [← List.flatMap_map Fin.val fun c : ℕ => List.ofFn fun k : Fin 64 => g (64 * c + k.val), e]
  clear e hn
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, ← ih, Nat.mul_succ, List.ofFn_add]; simp
theorem seeds_spec {P : Type} (I : prepare.Program P) (p : prepare.Prepare P) {s rounders n} (h : Seated R p.early.ch olds news i keys)
    (h1 : p.early.ch.group.rounders = .ok rounders) (h2 : rounding.candidates p.early.task = .ok n) (hn : n.val ≤ 64)
    (hd : bytes (show Octets from p.draw).val = List.ofFn (R.asks i keys hedge (.nonce s)) ++ List.ofFn (R.point (.secret (R.point (.draw hedge s)) i s.1))) :
    prepare.Prepare.draw_seeds (X := R.X.ext) I p ⦃ q => q = { p with early := { p.early with seeds := q.early.seeds }, late := q.late, draw := alloc.vec.Vec.new U8 } ∧
      bytes (show Octets from q.early.seeds).val = ((List.finRange 64).filter fun c => p.early.ch.me ∈ rounders.val ∧ c.val < n.val).flatMap fun c =>
        List.ofFn (R.asks i keys hedge (.seeds s (digest p.early.ch.view)) c) ⦄ := by
  have kv := key64
  have ld : (show Octets from p.draw).val.length = 128 := by rw [← bytes_length, hd]; simp
  unfold prepare.Prepare.draw_seeds channel.Channel.among
  rw [take_secret]
  simp only [bind_tc_ok, uncurry_apply_pair, h1, h2, secret_new, secret_deref, secret_deref_mut, Std.lift]
  refine spec_bind (h.grouped.number_spec h.me) fun nb en => spec_bind (has_spec _ _) fun b hb => ?_
  have hb : b = true ↔ p.early.ch.me ∈ rounders.val := by
    rw [hb, deref_val, nats, List.mem_map]; exact ⟨fun ⟨a, m, e⟩ => UScalar.eq_of_val_eq e ▸ m, fun m => ⟨_, m, rfl⟩⟩
  refine spec_bind (show _ ⦃ (c : Usize) => c.val = 64 * if b then n.val else 0 ⦄ from ?_) fun c hc => ?_
  · cases b
    · exact (spec_ok _).2 rfl
    · simp only [if_true]; step as ⟨c, e⟩; rw [e, kv]
  have hc' : c.val ≤ 4096 := by split at hc <;> omega
  step as ⟨v, hv⟩
  step as ⟨s3, e3, _⟩
  have b3 : bytes s3.val = List.ofFn (R.point (.secret (R.point (.draw hedge s)) i s.1)) := by rw [e3, bytes_drop, hd, kv, List.drop_left' (by simp)]
  refine spec_bind (R.X.prf_spec _ label_seeds _) fun st o => ?_
  simp only [alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  have lv : v.slice.val.length = c.val := by show v.val.length = _; simp [hv]
  refine spec_bind (opened_fill o _ (by omega)) ?_
  rintro ⟨_, s9⟩ e9
  rw [ofFn_len (m := 64 * if b then n.val else 0) (lv.trans hc), blocks _ _ (by split <;> omega)] at e9
  have l9 : s9.val.length ≤ 4096 := by
    rw [← bytes_length, e9, flat_length]; have := List.length_filter_le (fun c : Fin 64 => decide (c.val < if b then n.val else 0)) (List.finRange 64); simp at this ⊢; omega
  simp only [uncurry_apply_pair]
  step as ⟨s12, _⟩
  refine spec_bind (commitments_total R.X _ _ _ (by simpa [deref_val] using l9)) fun w _ => (spec_ok _).2 ⟨rfl, ?_⟩
  refine Eq.trans (by simp) (e9.trans ?_)
  simp only [parts, Array.val_to_slice, make_val, List.map_cons, List.map_nil, b3, en, ← digest_bytes]
  congr 1
  refine List.filter_congr fun c _ => ?_
  cases b <;> simp [← hb]

theorem layer_claim (hw : System.Platform.numBits = 64) : LayerClaim R i keys hedge where
  draw _ _ kind joins key := draw_spec kind joins key
  take _ _ _ _ _ incoming _ h hl hy := take_spec hw h hl hy incoming
  send _ _ _ _ _ last m := send_spec last m
  handed _ _ _ _ _ tags h hy := ⟨fun c => spec_mono (handed_spec h hy tags) fun _ q => q.1 c, fun a marks c e1 e2 e3 =>
    spec_mono (handed_spec h hy tags) fun _ q => ⟨_, runs_handed a marks, by rw [e1, e2]; exact q.2 marks c e3⟩⟩
  idle _ _ _ _ _ last incoming o h hl hy hr T := by
    rcases o with a | ⟨inner, list⟩
    exacts [idle_fails hw h hl hy last incoming T, idle_spec hw h hl hy last hr incoming T]
  idleEarly ch y last incoming hy := by
    unfold sealed.party.Layer.idle
    simp only [secret_deref, bind_tc_ok, is_empty_eq, decide_eq_true (hy.empty.2 rfl), not_true_eq_false, decide_false, req_false, try_err, try_back, spec_ok]
  chains ch ch' incoming landed c r list e1 e2 e3 e4 ne hr := by
    have := wide_max hw
    refine ⟨?_, fun task nonces rid e5 e6 => ?_⟩
    · unfold channel.Channel.take
      simp only [e1, e2, bind_tc_ok, uncurry_apply_pair, try_ok]
      refine spec_bind (chains_view (i := i) (keys := keys) (hedge := hedge) e3 e4 ne) fun a ea => ?_
      step as ⟨n, hn⟩
      exact ⟨hn, ea⟩
    · unfold channel.Channel.open
      simp only [e1, e2, e5, e6, bind_tc_ok, uncurry_apply_pair, try_ok]
      exact spec_bind (chains_view e3 e4 ne) fun a ea => (spec_ok _).2 ⟨rfl, rfl, ea⟩
  seeds _ I p _ _ _ _ _ := seeds_spec I p
  wide _ _ _ _ _ _ inner h := wide_spec hw h inner
  wideElse ch y inner c := by
    have z : digest (Array.repeat 64#usize 0#u8) = 0 := List.ofFn_injective (by rw [digest_bytes]; decide +kernel)
    unfold sealed.party.Layer.wide_seed
    simp only [secret_new, secret_deref, bind_tc_ok]
    by_cases c1 : ch.round = 23#usize
    · rw [if_pos c1, if_neg fun c2 => c.elim (· (by rw [c1]; rfl)) (· (by simpa using congrArg UScalar.val c2)), spec_ok]; exact ⟨z, rfl⟩
    · rw [if_neg c1, spec_ok]; exact ⟨z, rfl⟩
  source seed h period := by
    unfold sealed.Source.new
    simp only [Std.lift, bind_tc_ok, secret_new]
    exact spec_bind (to_vec' _ (fun _ => rfl) _) fun a ea => spec_bind (to_vec' _ (fun _ => rfl) _) fun b eb =>
      (spec_ok _).2 ⟨by rw [digest_bytes, eb]; simp, by rw [digest_bytes, ea]; simp, rfl⟩
  marks t ht := by
    unfold sealed.sealed_task
    refine spec_bind (to_vec' _ (fun _ => rfl) _) fun a ea => ?_
    step as ⟨v, ev⟩
    rw [ev, owned, List.map_append, List.map_singleton, ea, name_bytes]; rfl
  task := task_spec
end Refine.HelpedLayer
