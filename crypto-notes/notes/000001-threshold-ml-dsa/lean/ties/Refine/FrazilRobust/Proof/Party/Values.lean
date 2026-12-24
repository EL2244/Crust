import Refine.FrazilRobust.Proof.Party.OnList
/-! # Answers on accounts and on pairs, and their seals -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Parties
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.sources (Want Expanded)
open frazil_robust.holder (Holder)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof.Lists (mem_rising rising_sorted rising_nodup umax shl_one grown push_at deref_mut_spec mapM_take nats_at copy_eq
  try_inj bind_some pure_some pure_ok)
open Refine.Frazil.Shelf (index_eq index_eq' index_mut_eq index_mut_eq' slice_index_eq vec_ext bytes_eq ident_inj)
set_option linter.unusedSectionVars false

open frazil_robust.party (Party Approval)
open Refine.FrazilRobust.Proof.Lists

variable {P : Party} {A : Option Approval} {M : Memory}
theorem owned_at (l : List (alloc.vec.Vec U8)) {i : ℕ} (h : i < l.length) : (owned l)[i]! = bytes l[i].val := by simp [owned, h]
theorem slice_of (v : alloc.vec.Vec U8) : sliceOf (bytesOf (bytes v.val)) = v.deref := by rw [bytesOf_bytes]; rfl
theorem splitUp_length : ∀ {n b l}, splitUp n b = some l → l.length = n
  | 0, _, _, e => by unfold splitUp at e; split at e <;> cases e; rfl
  | 1, _, _, e => by cases e; rfl
  | n + 2, _, _, e => by
    obtain ⟨x, -, u⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨l, v, rfl⟩ := Option.map_eq_some_iff.1 u
    rw [List.length_cons, splitUp_length v]
theorem number_one (b : Slice U8) {a : ℕ} (h : a < b.val.length) : number (((bytes b.val).drop a).take 1) = byteIn (bytes b.val) a := by
  rw [byteIn_at b h, List.take_one, List.head?_drop, List.getElem?_eq_getElem (by simpa using h)]; simp [number, bytes]
theorem residual_spec {T : Type} {e : Abort} {Q : Res T → Prop} (h : Q (.Err e)) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame Abort) (.Err e) ⦃ Q ⦄ := by
  rw [residual_eq]; exact (spec_ok _).2 h
/-- A reply of under 2^51 bytes, or a refusal. -/
def Short (r : Res (alloc.vec.Vec U8)) (x : Except Abort Bytes) : Prop := Matches (bytes ·.val = ·) r x ∧ ∀ v, x = .ok v → v.length < 2 ^ 51

variable [X : Ext]
theorem values_on_spec {aes} (hX : Sound aes) (h : IsParty P A M) (f : FitMemory M) (parts : Slice (alloc.vec.Vec U8)) (h2 : 2 ≤ parts.val.length)
    (h34 : parts.val.length ≤ 34) : Tracks (Party.values_on P parts) Short (valuesOn aes M (owned parts.val)) := by
  have W := hX.words
  have := umax W
  obtain ⟨f1, -, f3, -⟩ := fields h
  have e0 := slice_index_eq parts 0#usize (by simp; omega)
  have text : sliceOf (bytesOf (owned parts.val)[0]!) = (parts.val[(0#usize).val]'(by simp; omega)).deref := by rw [owned_at _ (by omega), slice_of]; rfl
  have lt : ((owned parts.val).drop 2).length = parts.val.length - 2 := by simp [owned]
  have tail (i : ℕ) (hi : i < ((owned parts.val).drop 2).length) : sliceOf (bytesOf ((owned parts.val).drop 2)[i]) = (parts.val[2 + i]'(by omega)).deref := by
    rw [← slice_of]; simp [owned]
  unfold Party.values_on valuesOn party.provers party.provers_loop
  simp only [f1, text]
  refine .step (Usize.sub_spec (by simpa using h2)) fun n ⟨hn, _⟩ => ?_
  have hn : n.val = parts.val.length - 2 := by simpa using hn
  refine .both (P := fun r x => Matches (fun v l => v.val = l ∧ l.length = n.val) r x) (.last (.fold _ _ _
    (fun k (s : alloc.vec.Vec Usize × Option Abort) r => match r with | .ok l => s.2 = none ∧ s.1.val = l ∧ l.length = k | .error e => s.2 = some e)
    (Q := fun (s : alloc.vec.Vec Usize × Option Abort) r => match r with | .ok l => s.2 = none ∧ s.1.val = l ∧ l.length = n.val | .error e => s.2 = some e)
    n _ _ (hn.trans lt.symm) ⟨rfl, rfl, rfl⟩ ?_ ?_ ?_) ?_) (fun r L q => ?_) fun r e q => ?_
  · rintro i it it' ⟨out, _⟩ _ hi e ⟨rfl, rfl, q⟩
    dsimp only at q
    simp only [party.provers_loop.body, e, bind_tc_ok, uncurry_apply_pair, core.option.Option.is_none, if_true, party.prover, group_eq, e0, bind_assoc, tail _ hi]
    refine .step (Usize.add_spec (by simp; omega)) fun j hj => ?_
    have hj : j.val = 2 + i.val := hj
    simp only [slice_index_eq parts j (by omega), bind_tc_ok, hj]
    refine .call (fun ⟨p, s⟩ u => ?_) fun e u => by simp only [u, bind_tc_ok, branch_err, residual_eq]; exact (spec_ok _).2 ⟨_, rfl, rfl⟩
    simp only [u, bind_tc_ok, branch_ok, uncurry_apply_pair, me_eq]
    have good : (do let o ← alloc.vec.Vec.push out p; ok (ControlFlow.cont (it', o, (none : Option Abort))) : Result (ControlFlow _ (alloc.vec.Vec Usize × Option Abort))) ⦃ y =>
        ∃ s', y = .cont (it', s') ∧ s'.2 = none ∧ s'.1.val = out.val ++ [p] ∧ (out.val ++ [p]).length = i.val + 1 ⦄ :=
      spec_bind (push_at W _ _ (by omega)) fun v ev => (spec_ok _).2 ⟨_, rfl, rfl, ev, by simp [q]⟩
    have last (k : Usize) (hk : k.val = i.val - 1) (pos : 0 < i.val) : out.val.getLast? = some (out.val[k.val]'(by omega)) := by
      rw [List.getLast?_eq_getElem?, show out.val.length - 1 = k.val by omega, List.getElem?_eq_getElem]
    refine .test (fun c => .pure ?_) fun c => ?_
    · rw [if_neg c.1]
      split <;> rename_i pos
      · simp only [bind_assoc]
        refine spec_bind (Usize.sub_spec (by scalar_tac)) fun k ⟨hk, _⟩ => ok_step (slice_index_eq _ k (by simp at hk ⊢; scalar_tac)) ?_
        rw [if_neg (not_le.2 (by simpa using c.2 _ (last k hk pos))), bind_tc_ok]; exact good
      · rw [bind_tc_ok]; exact good
    · split
      · exact ok_step rfl ((spec_ok _).2 ⟨_, rfl, rfl⟩)
      split <;> rename_i ne pos
      · simp only [bind_assoc]
        refine spec_bind (Usize.sub_spec (by scalar_tac)) fun k ⟨hk, _⟩ => ok_step (slice_index_eq _ k (by simp at hk ⊢; scalar_tac)) ?_
        rw [if_pos (not_lt.1 fun z => c ⟨ne, fun a ea => by cases (last k hk pos).symm.trans ea; simpa using z⟩)]
        exact ok_step rfl ((spec_ok _).2 ⟨_, rfl, rfl⟩)
      · exact absurd ⟨ne, by rw [List.eq_nil_of_length_eq_zero (show out.val.length = 0 by scalar_tac)]; nofun⟩ c
  · rintro i it it' ⟨out, _⟩ e _ n rfl
    simp only [party.provers_loop.body, n, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  · rintro it it' ⟨out, z⟩ r n q
    simp only [party.provers_loop.body, n, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [lt, ← hn] at q⟩
  · rintro ⟨out, z⟩ (e | l) q
    · cases (q : z = _); exact (spec_ok _).2 rfl
    · obtain ⟨rfl, q⟩ := q; exact (spec_ok _).2 q
  swap; · cases matches_err' q; exact ok_step rfl (residual_spec ⟨rfl, nofun⟩)
  obtain ⟨v, rfl, rfl, lv⟩ := matches_ok' q
  simp only [branch_ok, bind_tc_ok, e0, slice_index_eq parts 1#usize (by simp; omega)]
  refine .step (P := fun o => o = P.ahead) (by cases P.ahead <;> simp [core.option.Option.as_deref, core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref]) fun o eo => ?_
  have run := (holding_holds aes hX (parts.val[(0#usize).val]'(by simp; omega)).deref (parts.val[(1#usize).val]'(by simp; omega)).deref P.ahead).1 _ _ v.deref
    (f1 ▸ f.holder.1.holds) (fun a ea => (f1 ▸ f.work a (f3 ▸ ea)).source.2 a rfl) (by simp; omega)
  rw [deref_val, deref_val, deref_val, ← owned_at _ (by simp; omega), ← owned_at _ (by simp; omega)] at run
  rw [eo, f3]
  refine .both run (fun r S q => ?_) fun r e q => by
    cases matches_err' q; exact ok_step rfl (residual_spec ⟨rfl, nofun⟩)
  obtain ⟨_, rfl, rfl⟩ := matches_ok' q
  simp only [branch_ok, bind_tc_ok]
  unfold party.values party.values_loop
  have lz : (v.val.zip ((owned parts.val).drop 2)).reverse.length = n.val := by simp [lt, lv, hn]
  simp only [bind_assoc]
  refine .step (alloc.vec.from_elem_spec _ _ _ (vec_clone _)) fun out ⟨_, lo⟩ => .both (.fold _ _ _
    (fun k (s : case.Sheets × Option Abort × alloc.vec.Vec (alloc.vec.Vec U8)) r => match r with
      | .ok x => s.2.1 = none ∧ x.1 = s.1 ∧ s.2.2.val.length = n.val ∧ x.2 = owned (s.2.2.val.drop (n.val - k)) | .error e => s.2.1 = some e)
    (Q := fun s r => match r with | .ok x => s.2.1 = none ∧ x.2 = owned s.2.2.val | .error e => s.2.1 = some e)
    _ _ _ (by simp [lz, lv]) ⟨rfl, rfl, by simpa [lv] using lo, by rw [List.drop_of_length_le (by simpa [lv] using lo.le)]; rfl⟩ ?_ ?_ ?_) ?_ ?_
  · rintro k it it' ⟨S, _, o⟩ ⟨_, t⟩ hk e ⟨rfl, rfl, q1, q2⟩
    dsimp only at q1 q2
    rw [lz] at hk
    simp only [party.values_loop.body, e, bind_tc_ok, uncurry_apply_pair, core.option.Option.is_none, if_true, e0]
    refine .step (Usize.sub_spec (by simp; omega)) fun a ⟨ha, _⟩ => .step (Usize.sub_spec (by simp at ha; omega)) fun i ⟨hi, _⟩ => ?_
    have hi : i.val = n.val - 1 - k.val := by simp at ha; omega
    refine .step (Usize.add_spec (by simp; omega)) fun j hj => ?_
    have hj : j.val = 2 + i.val := hj
    have item : (v.val.zip ((owned parts.val).drop 2)).reverse[k.val] = (v.val[i.val], ((owned parts.val).drop 2)[i.val]) := by
      simp only [List.getElem_reverse, List.getElem_zip, List.length_zip, lt, lv, ← hn, Nat.min_self, hi]
    simp only [slice_index_eq parts j (by omega), slice_index_eq v.deref i (by simp; omega), bind_tc_ok, hj, item, tail, party.value, uncurry_apply_pair,
      (holding_holds aes hX (alloc.vec.Vec.new U8).deref (alloc.vec.Vec.new U8).deref none).2.1, deref_val, bind_assoc, group_eq]
    refine .ask fun ⟨r, S'⟩ u => ?_
    simp only [u, bind_tc_ok, uncurry_apply_pair]
    refine .clear (fun sh q => ?_) fun e q => ?_ <;> rcases r with _ | _ <;> cases q
    swap; · simp only [branch_err, residual_eq, bind_tc_ok, uncurry_apply_pair]; exact (spec_ok _).2 ⟨_, rfl, rfl⟩
    simp only [branch_ok, bind_tc_ok, bind_assoc]
    refine .call (fun w u => .pure ?_) fun e u => by simp only [u, bind_tc_ok, uncurry_apply_pair]; exact (spec_ok _).2 ⟨_, rfl, rfl⟩
    simp only [u, bind_tc_ok, uncurry_apply_pair, index_mut_eq o i (by omega)]
    refine (spec_ok _).2 ⟨_, rfl, rfl, rfl, by simp [q1], ?_⟩
    rw [q2, show n.val - (k.val + 1) = i.val by omega, show n.val - k.val = i.val + 1 by omega, alloc.vec.Vec.set_val_eq,
      List.drop_eq_getElem_cons (i := i.val) (by simp; omega), List.drop_set_of_lt (by omega)]
    simp [owned]
  · rintro i it it' ⟨S, _, o⟩ e _ n rfl
    simp only [party.values_loop.body, n, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  · rintro it it' ⟨S, z, o⟩ (e | x) n q <;> simp only [party.values_loop.body, n, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exacts [⟨_, rfl, q⟩, ⟨_, rfl, q.1, by simpa [lz] using q.2.2.2⟩]
  · rintro ⟨S, _, o⟩ x ⟨rfl, q⟩
    simp only [uncurry_apply_pair, bind_tc_ok, branch_ok]
    refine .demand fun c => .pure (spec_bind ((letters_holds W).2.2.2 o.deref (by rw [deref_val, ← show x.2 = _ from q]; omega)) fun r hr => (spec_ok _).2
      ⟨by rwa [deref_val, ← show x.2 = _ from q] at hr, by rintro _ ⟨⟩; omega⟩)
  · rintro ⟨S, _, o⟩ e rfl
    simp only [uncurry_apply_pair, bind_tc_ok, branch_err, residual_eq]
    exact (spec_ok _).2 ⟨rfl, nofun⟩

theorem num_step {β : Type} (W : Words64) (b : Slice U8) (r : letter.Reader) (n : Usize) {a : ℕ} (hr : r.val = a) (ha : a ≤ b.val.length) (hn : n.val ≤ 8)
    {k : Res Usize × letter.Reader → Result β} {Q : β → Prop} (bad : ¬ a + n.val ≤ b.val.length → ∀ r', k (.Err .Malformed, r') ⦃ Q ⦄)
    (good : a + n.val ≤ b.val.length → ∀ y r', y.val = number (((bytes b.val).drop a).take n.val) → r'.val = a + n.val → k (.Ok y, r') ⦃ Q ⦄) :
    (letter.Reader.number r b n >>= k) ⦃ Q ⦄ := by
  subst hr
  refine spec_bind (((readers_holds W r b ha).2.2.1 n).2 hn) fun ⟨x, r'⟩ q => ?_
  simp only [uncurry', List.length_drop, bytes_length] at q
  split at q
  · obtain ⟨⟨y, rfl, e⟩, e'⟩ := q; exact good (by omega) y r' e e'
  · exact q.1 ▸ bad (by omega) r'
theorem digest_step {β : Type} (W : Words64) (b : Slice U8) (r : letter.Reader) {a : ℕ} (hr : r.val = a) (ha : a ≤ b.val.length)
    {k : Res Digest × letter.Reader → Result β} {Q : β → Prop} (bad : ¬ a + 64 ≤ b.val.length → ∀ r', k (.Err .Malformed, r') ⦃ Q ⦄)
    (good : a + 64 ≤ b.val.length → ∀ y r', bytes y.val = ((bytes b.val).drop a).take 64 → r'.val = a + 64 → k (.Ok y, r') ⦃ Q ⦄) :
    (letter.Reader.digest r b >>= k) ⦃ Q ⦄ := by
  subst hr
  refine spec_bind (readers_holds W r b ha).2.2.2 fun ⟨x, r'⟩ q => ?_
  simp only [uncurry', List.length_drop, bytes_length] at q
  split at q
  · obtain ⟨⟨y, rfl, e⟩, e'⟩ := q; exact good (by omega) y r' e e'
  · exact q.1 ▸ bad (by omega) r'

theorem pair_on_spec {aes} (hX : Sound aes) (P : Party) (hh : FitHolder P.holder) (b : Slice U8) : Tracks (Party.pair_on P b)
    (Matches fun y x => bytes y.1.val = x.1 ∧ bytes y.2.val = x.2 ∧ x.2.length < 2 ^ 51) (pairOn aes P.holder (bytes b.val)) := by
  have W := hX.words
  have := umax W; have := hh.sizes.n; have := hh.sizes.f; have := hh.sizes.slots
  intro x e
  unfold pairOn at e
  simp only [bytes_length] at e
  have stop (c : ¬ (134 ≤ b.val.length ∧ byteIn (bytes b.val) 0 < byteIn (bytes b.val) 1 ∧ byteIn (bytes b.val) 1 < P.holder.keys.terms.n.val ∧
      byteIn (bytes b.val) 2 ≤ 1)) : (ok (.Err .Malformed) : Result (Res (Digest × alloc.vec.Vec U8))) ⦃ r =>
      Matches (fun y x => bytes y.1.val = x.1 ∧ bytes y.2.val = x.2 ∧ x.2.length < 2 ^ 51) r x ⦄ := by
    rw [test_neg c, plainly_error] at e; cases ok_inj e; exact (spec_ok _).2 rfl
  unfold Party.pair_on
  refine num_step W b _ _ rfl (by simp) (by simp) (fun c _ => ok_step rfl (residual_eq _ _ ▸ stop fun z => c (by simp; omega))) fun c0 j r1 ej e1 => ok_step rfl ?_
  refine num_step W b _ _ e1 c0 (by simp) (fun c _ => ok_step rfl (residual_eq _ _ ▸ stop fun z => c (by simp; omega))) fun c1 l r2 el e2 => ok_step rfl ?_
  refine num_step W b _ _ e2 c1 (by simp) (fun c _ => ok_step rfl (residual_eq _ _ ▸ stop fun z => c (by simp; omega))) fun c2 ring r3 er e3 => ok_step rfl ?_
  refine digest_step W b _ e3 c2 (fun c _ => ok_step rfl (residual_eq _ _ ▸ stop fun z => c (by simp; omega))) fun c3 d r4 ed e4 => ok_step rfl ?_
  refine num_step W b _ _ e4 c3 (by simp) (fun c _ => ok_step rfl (residual_eq _ _ ▸ stop fun z => c (by simp; omega))) fun c4 ht r5 eh e5 => ok_step rfl ?_
  refine digest_step W b _ e5 c4 (fun c _ => ok_step rfl (residual_eq _ _ ▸ stop fun z => c (by simp; omega))) fun c5 dl r6 edl e6 => ok_step rfl ?_
  refine num_step W b _ _ e6 c5 (by simp) (fun c _ => ok_step rfl (residual_eq _ _ ▸ stop fun z => c (by simp; omega))) fun c6 cnt r7 ec e7 => ok_step rfl ?_
  simp only [UScalar.ofNatCore_val_eq, Nat.reduceAdd] at c6 ej el er ed eh edl ec e7
  rw [number_one b (by omega)] at ej el er eh
  rw [← ej, ← el, ← er] at stop e
  refine ite_spec (fun c => stop (by scalar_tac)) fun q1 => ite_spec (fun c => stop (by scalar_tac)) fun q2 => ite_spec (fun c => stop (by scalar_tac)) fun q3 => ?_
  have q : j.val < l.val ∧ l.val < P.holder.keys.terms.n.val ∧ ring.val ≤ 1 := by scalar_tac
  rw [test_pos ⟨c6, q⟩, pure_bind, ← ed, ← eh, ← edl, ← ec] at e
  have n32 : P.holder.keys.terms.n.val ≤ 32 := by rw [hh.terms.1]; omega
  refine Tracks.step (readers_holds W r7 b (by omega)).1 (fun s es => .step (P := fun i => i = if ring.val = 0 then 32#usize else 37#usize) ?_ fun i ei => ?_) x e
  · rw [array_at (n := 2#usize) _ ring (by simp; omega), spec_ok]
    obtain c | c : ring.val = 0 ∨ ring.val = 1 := by omega
    all_goals simp [story.SKETCH_BYTES, c, UScalar.eq_equiv, Large.bytesSix_val]
  rw [← e7, ← es, sliceOf_bytes, ← ei]
  refine .call (fun claims u => ?_) fun a u => ok_step u (ok_step rfl (residual_spec rfl))
  obtain ⟨ru, eu⟩ := shift_ok 21#i32 (by simp)
  simp only [u, bind_tc_ok, branch_ok, rule.SKETCH_VIEW, eu, holds_eq, group_eq, lift]
  refine .step ((tags_holds W d d 0#usize 0#usize 0#usize cnt 0#u8).2.2.2.2 ⟨d, ht, dl⟩).2.1 fun ⟨q1, c1⟩ ⟨a1, a2⟩ => ?_
  cases (a1 : q1 = _); cases (a2 : c1 = _)
  refine .step ((tags_holds W d _ ring j l cnt 0#u8).2.2.2.2 ⟨d, ht, dl⟩).2.2 fun on eo => .step (shl_one j (by omega)) fun u1 f1 =>
    .step (shl_one l (by omega)) fun u2 f2 => ?_
  have set : Script.set (2 ^ j.val ||| 2 ^ l.val) = u1 ||| u2 := UScalar.eq_of_val_eq (by
    rw [UScalar.val_or, f1, f2]; exact u32_mk_val _ (Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by norm_num) (by omega)) (Nat.pow_lt_pow_right (by norm_num) (by omega))))
  erw [← eo, digestOf_bytes, set]
  refine .call (fun key u => .demand fun short => .pure ?_) fun a u => ok_step u (ok_step rfl (residual_spec rfl))
  refine ok_step u (ok_step rfl (spec_bind ((tags_holds W d d 0#usize j l ring 0#u8).2.2.2.1 (by omega) (by omega) (by omega)) fun w ew => ?_))
  simp only [wish, maskWish, Prod.mk.injEq] at ew
  have one : Placed [w] := ⟨by simp, by simp; omega⟩
  refine spec_bind (Pₘ := fun o => bytes o.val = bytes key.val ++ if ring.val = 0 then kBytes ((ofBatch aes P.holder.keys (feud ⟨d, ht, dl⟩).masks).pointK w.block.val 0 w.owner.val)
    else sixBytes ((ofBatch aes P.holder.keys (feud ⟨d, ht, dl⟩).masks).pointSix w.block.val w.owner.val)) ?_ fun o eo' => ?_
  · refine ite_spec (fun c => ?_) fun c => ?_ <;> refine spec_bind ((tags_holds W d d 0#usize j l ring 0#u8).2.2.2.2 ⟨d, ht, dl⟩).1 fun rid er' => ?_
    · refine spec_bind (expand_spec hX hh rid _ _ (by simpa using one) ⟨by simp, by simp [Std.Array.empty]⟩ (by simp [ew.2.1]; omega)) fun z ⟨z1, _, _, _⟩ => ?_
      obtain ⟨y, ey⟩ := List.length_eq_one_iff.1 (show z.k.val.length = 1 by simpa [elsK] using congrArg List.length z1)
      refine ok_step (index_eq _ _ (by simp [ey])) (spec_mono (SeedEngine.Proof.encodeK_spec _ _ (by omega)) fun r hr => ?_)
      simp only [ey, elsK, Array.val_to_slice, Array.make_val, List.map_cons, List.map_nil, List.cons.injEq, and_true, ew.2.1] at z1
      rw [hr, if_pos (by scalar_tac), ← er', ← z1]; simp only [ey]; rfl
    · refine spec_bind (expand_spec hX hh rid _ _ ⟨by simp, by simp [Std.Array.empty]⟩ (by simpa using one) (by simp [Std.Array.empty])) fun z ⟨_, _, z1, _⟩ => ?_
      obtain ⟨y, ey⟩ := List.length_eq_one_iff.1 (show z.p.val.length = 1 by simpa [elsSix] using congrArg List.length z1.2)
      refine ok_step (index_eq _ _ (by simp [ey])) (spec_mono (Large.encodeSix_spec W _ _ (by omega) (z1.1 _ (List.getElem_mem _))) fun r hr => ?_)
      simp only [ey, elsSix, Array.val_to_slice, Array.make_val, List.map_cons, List.map_nil, List.cons.injEq, and_true] at z1
      rw [hr, if_neg (by scalar_tac), ← er', ← z1.2]; simp only [ey]; rfl
  · refine ok_step rfl ((spec_ok _).2 ⟨rfl, by rw [eo', ew.1, ew.2.2]; rfl, ?_⟩)
    split <;> simp [Large.sixBytes_length] <;> omega

end Refine.FrazilRobust.Proof.Parties
