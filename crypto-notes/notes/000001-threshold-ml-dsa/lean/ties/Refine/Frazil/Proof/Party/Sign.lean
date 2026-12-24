import Refine.Frazil.Proof.Party.Entries
import Refine.Frazil.Proof.Party.Names
import Refine.Frazil.Proof.Party.Rules
import Refine.Frazil.Proof.Party.Commit
import Refine.Frazil.Proof.Party.Join
import Refine.Frazil.Proof.Party.Start
noncomputable section
namespace Refine.Frazil.Holder
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil Refine.SeedEngine Classical Shelf
open frazil.profile (Profile)
open frazil.party (Party)
open frazil.stock (Held Mark)
open seed_engine (Abort)
open Joining (ok_then err_then matches_cases tryBranch tryBack)

theorem rids_modify (s : Store) (b : ℕ) (f : Held → Held) (h : ∀ x, (f x).rid = x.rid) : (s.modify b f).map (·.rid) = s.map (·.rid) := by
  refine List.ext_getElem? fun i => ?_
  simp only [List.getElem?_map, List.getElem?_modify]
  cases s[i]? <;> simp
  split <;> simp [h]
theorem rids_change (s : Store) (x) (f : Held → Held) (h : ∀ x, (f x).rid = x.rid) : (s.change x f).map (·.rid) = s.map (·.rid) := by
  unfold Store.change
  cases s.batch x
  · rfl
  · exact rids_modify _ _ _ h
theorem rids_listed (p : Profile) (l : List (Ident × Ident)) (s : Store) : (l.foldl (Memory.listed p) s).map (·.rid) = s.map (·.rid) := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldl_cons, ih, Memory.listed]
    split <;> simp only [Store.markKit, Store.markAttempt, rids_change _ _ (kitTo _ _) fun _ => rfl, rids_change _ _ (attemptTo _ _) fun _ => rfl]

variable [X : Ext]
theorem each_spec' (s : list.Signer) {β : Type} (f : Usize → Result β) (post : β → Prop)
    (h : ∀ e : Usize, e.val = Memory.each s.share.group.profile → f e ⦃ post ⦄) :
    (do let b ← party.three s; let e ← 1#usize + UScalar.cast_fromBool .Usize b; f e) ⦃ post ⦄ := by
  simpa only [lift, bind_tc_ok] using each_spec s f post h
theorem close_named_spec (P : Party) (b : Slice U8) :
    Party.close_named P b ⦃ P' => Same P P' ((memory P).closeNamed P.signer.share.group.profile (bytes b.val)) ⦄ := by
  unfold Party.close_named Memory.closeNamed
  have h4 := byteAt_lt (bytes b.val) 4
  refine spec_bind (Pₘ := fun r => if 4 < b.val.length then r.val = 6 + 8 * byteAt (bytes b.val) 4 else r.val = b.val.length) ?_ fun i hi => ?_
  · split
    · have c : 4 < b.val.length := by scalar_tac
      step as ⟨x, hx⟩
      have hx : (UScalar.cast .Usize x).val = byteAt (bytes b.val) 4 := by simpa using hx
      simp only [lift, bind_tc_ok, if_pos c]
      step as ⟨y, hy⟩
      step as ⟨z, hz⟩
      omega
    · rw [spec_ok, if_neg (by scalar_tac)]; simp
  have i3 : i.val + 3 ≤ Usize.max := by have := usize_big; split at hi <;> omega
  obtain ⟨j, ej, hj⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 3#usize) (by simpa using i3))
  have hj : j.val = i.val + 3 := by simpa using hj
  simp only [ej, bind_tc_ok, bytes_length]
  split
  swap
  · have c : ¬ i.val + 3 ≤ b.val.length := by scalar_tac
    rw [spec_ok, if_neg (by split at hi <;> omega)]; exact Same.refl P
  have c : i.val + 3 ≤ b.val.length := by scalar_tac
  have hi : i.val = 6 + 8 * byteAt (bytes b.val) 4 := by split at hi <;> omega
  obtain ⟨x, ex, hx⟩ := spec_imp_exists (byte_spec b i (by omega))
  simp only [ex, bind_tc_ok, ← hi, ← hx]
  step as ⟨y, hy⟩
  have hy : y.val = byteAt (bytes b.val) 4 := hy
  split
  swap
  · rw [spec_ok, if_neg (by scalar_tac)]; exact Same.refl P
  have d : x.val < byteAt (bytes b.val) 4 := by scalar_tac
  rw [if_pos ⟨c, d⟩]
  have hx' : (UScalar.cast .Usize x).val = x.val := by simp
  simp only [lift, bind_tc_ok]
  step as ⟨m, hm⟩
  step as ⟨f, hf⟩
  have hf : f.val = 5 + 8 * x.val := by omega
  step as ⟨s, back, hs, hsl, hback⟩
  step as ⟨g, hg⟩
  step as ⟨s1, hs1, hl1⟩
  step as ⟨s2, hs2⟩
  step as ⟨s3, back1, hs3, hl3, hback1⟩
  step as ⟨k, hk⟩
  step as ⟨s4, hs4, hl4⟩
  step as ⟨s5, hs5⟩
  have e : shortName (bytes (back1 s5).to_slice.val) = (((bytes b.val).drop (5 + 8 * x.val)).take 8, number (((bytes b.val).drop (i.val + 1)).take 2)) := by
    have l1 : s1.val.length = 8 := by simp [hs1, List.slice]; omega
    have l4 : s4.val.length = 2 := by simp [hs4, List.slice]; omega
    have v : (back1 s5).val = s1.val ++ s4.val := by
      rw [hback1, hback, hs5, hs2]
      simp [List.setSlice!, l1, l4, List.take_of_length_le, List.drop_of_length_le]
    simp only [shortName, to_slice_val, v, bytes_append]
    rw [List.take_left' (by simp [l1]), List.drop_left' (by simp [l1]), List.take_of_length_le (by simp [l4]), hs1, hs4, hg, hf, hk, hj]
    simp [List.slice, bytes_take, bytes_drop]
  refine spec_bind (list_spec P _ (by simp)) fun o ho => ?_
  rw [e] at ho
  rw [← ho]
  cases o with
  | none => exact (spec_ok _).2 (Same.refl P)
  | some n => exact spec_mono (close_spec P n _ (find_lt ho.symm)) fun R h => most_eq ▸ h

theorem start_spec (hS : Frazil.Starts) {aes} (hX : Real X aes) (P : Party) (hP : FitParty P) (A : party.Approval) (b : Slice U8) (waits index : Bool)
    (hI : index → Pulls P.signer.share.group.profile 4) :
    Party.start P (A, waits) b (.new U8) index ⦃ r P' out => match (memory P).start aes P.signer A (bytes b.val) waits index with
      | .error e => r = .Err e ∧ P' = P
      | .ok x => r = .Ok () ∧ bytes out.val = x.1 ∧ With P P' x.2 ⦄ := by
  have fit := fun x (e : (memory P).start aes P.signer A (bytes b.val) waits index = .ok x) => start_fit hP.memory e
  revert fit
  unfold Party.start Memory.start
  simp only [bytes_length, uncurry_apply_pair]
  intro fit
  split
  · simp [need, show ¬ 4 ≤ b.val.length by scalar_tac, err_then]
  have c4 : 4 ≤ b.val.length := by scalar_tac
  rw [slice_index_eq b 0#usize (by simp; omega), slice_index_eq b 1#usize (by simp; omega), slice_index_eq b 2#usize (by simp; omega),
    slice_index_eq b 3#usize (by simp; omega)]
  simp only [bind_tc_ok, lift]
  generalize hS' : core.num.U32.from_le_bytes _ = S
  have hS' : S.val = number ((bytes b.val).take 4) := by
    rw [← hS', u32_from_le, ← bytes_take]
    congr 2
    obtain ⟨w, x, y, z, l, e⟩ : ∃ w x y z l, b.val = w :: x :: y :: z :: l := by
      match b.val, c4 with
      | w :: x :: y :: z :: l, _ => exact ⟨w, x, y, z, l, rfl⟩
    simp [e]
  refine spec_bind (approved_spec P A S hP.signer.share) fun good hg => ?_
  simp only [need, if_pos c4, ok_then, ← hS', ← hg] at fit ⊢
  cases good with
  | false => simp [err_then]
  | true =>
  obtain ⟨sg, -, -, few⟩ := hg.1 rfl
  simp only [if_true, ok_then] at fit ⊢
  step as ⟨s, hs⟩
  refine spec_bind (names_spec' P s) fun r hr => ?_
  rw [hs, bytes_drop] at hr
  rcases matches_cases hr with ⟨e, rfl, he⟩ | ⟨v, l, rfl, he, rfl, n, n1, n16, hn⟩ <;>
    simp only [he, tryBranch, bind_tc_ok, ok_then, err_then] at fit ⊢
  · simp [tryBack]
  refine spec_bind ((stocks_holds.2 P.stock).2.2.2.2 v.deref S) fun sv hsv => ?_
  rw [deref_val] at hsv
  simp only [memory, ← hsv] at fit ⊢
  cases sv with
  | false => simp [err_then]
  | true =>
  simp only [if_true, ok_then] at fit ⊢
  refine each_spec' _ _ _ fun each hea => ?_
  rw [List.length_map, ← hea] at hn
  have v0 : (0#usize).val < v.val.length := by simp; omega
  have coin : (v.val.map ident)[0]! = ident v.val[(0#usize).val] := by simp [show 0 < v.val.length by omega]
  simp only [index_eq' _ _ v0, bind_tc_ok, coin] at fit ⊢
  generalize v.val[(0#usize).val] = κ at fit ⊢
  refine spec_bind (pairs_spec _ v.deref each n hea n16 (by simpa using hn)) ?_
  rintro w ⟨hw, lw⟩
  obtain ⟨o, eo, ho⟩ := batch_name P.stock κ
  rw [deref_val] at hw
  simp only [eo, bind_tc_ok, ← hw, memory, Store.held, Store.FreeCoin, Store.change, ← ho] at fit ⊢
  cases o with
  | none => simp [orElse, err_then]
  | some f =>
  have hf : f.val < P.stock.val.length := batch_lt ho.symm
  simp only [Option.map_some, Option.bind_some, List.getElem?_eq_getElem hf, orElse, ok_then, Option.mem_def, Option.some.injEq, exists_eq_left',
    Option.elim] at fit ⊢
  step as ⟨h, hh⟩
  rw [← hh] at fit ⊢
  refine spec_bind (Pₘ := fun u => (u = true ↔ h.coins.val[(ident κ).2]? = some true)) ?_ fun u hu => ?_
  · by_cases c : κ.index.val < h.coins.val.length
    · rw [if_pos (by scalar_tac), index_eq' _ _ c]; simp [ident, c]
    · rw [if_neg (by scalar_tac)]; simp [ident, c]
  simp only [← hu] at fit ⊢
  cases u with
  | false => simp [err_then]
  | true =>
  have κ128 : κ.index.val < 128 := by
    have := (hP.memory.store.2 h (hh ▸ List.getElem_mem hf)).coins
    have := (List.getElem?_eq_some_iff.1 (hu.1 rfl)).1
    simp only [ident] at this; omega
  simp only [if_true]
  refine spec_bind (free_spec P w.deref (by simp; omega)) ?_
  rintro ⟨free, ds⟩ ⟨h1, h2, h3⟩
  simp only [deref_val, memory] at h1 h3
  simp only [uncurry_apply_pair, ← h1, true_and] at fit ⊢
  cases free with
  | false => simp [err_then]
  | true =>
  simp only [if_true, ok_then] at fit ⊢
  refine spec_bind (spend_spec _ f 2#u8 κ.index hf) fun st hst => ?_
  refine spec_bind (list_items_spec _ _) ?_
  rintro Q ⟨q1, q2⟩
  have hst : st.val = P.stock.val.modify f.val (coinSpent (ident κ).2) := hst
  simp only [deref_val, hst] at q2
  have rid : Q.stock.val.map (·.rid) = P.stock.val.map (·.rid) := by rw [q2, rids_listed, rids_modify _ _ (coinSpent _) fun _ => rfl]
  have hf' : f.val < Q.stock.val.length := by
    have := congrArg List.length rid
    rw [List.length_map, List.length_map] at this
    omega
  have qs : Q.signer = P.signer := by rw [q1]
  have ql : Q.lists = P.lists := by rw [q1]
  step as ⟨h', hh'⟩
  have : h'.rid = h.rid := by
    have := congrArg (·[f.val]?) rid
    simpa [hf, hf', ← hh, ← hh'] using this
  rw [this, qs, ql]
  refine spec_bind (hS aes hX _ hP.signer S A.mu h.rid κ w ds.deref (.new U8) waits index sg hI κ128 (by omega) (by simpa using h2) (by simp)) ?_
  rintro ⟨L, out⟩ ⟨a1, a2, -, a4⟩
  simp only [deref_val, h3 rfl] at a1 a2 a4
  obtain ⟨v2, e2, hv2⟩ := push_eq P.lists L (by have := usize_big; rw [lists_length] at few; omega)
  simp only [uncurry_apply_pair, e2, bind_tc_ok]
  refine spec_bind (sweep_spec _) fun s7 h7 => ?_
  rw [spec_ok]
  refine ⟨rfl, by simpa using a2, Same.fit ⟨by rw [q1], ?_⟩ hP (fit _ rfl (by simpa using a4))⟩
  simp only [memory, h7, q2, hv2, List.map_append, List.map_singleton, a1]

theorem advance_spec (hT : Steps) (hW : Waits) {aes} (hX : Real X aes) (P : Party) (hP : FitParty P) (b : Slice U8) (x m)
    (e : (memory P).advance aes P.signer (bytes b.val) = some (x, m)) :
    Party.advance P b (.new U8) ⦃ r P' out => Matches (fun _ y => bytes out.val = y) r x ∧ With P P' m ⦄ := by
  have same : With P P (memory P) := (Same.refl P).fit hP ⟨hP.memory, le_rfl⟩
  unfold Party.advance
  simp only [Memory.advance, bytes_length] at e
  dsimp only
  split
  · rw [if_pos (by scalar_tac)] at e
    cases e; exact (spec_ok _).2 ⟨rfl, same⟩
  have c : 10 ≤ b.val.length := by scalar_tac
  rw [if_neg (by omega)] at e
  refine spec_bind (list_spec P b c) fun o ho => ?_
  rw [← ho] at e
  cases o with
  | none => cases e; exact (spec_ok _).2 ⟨rfl, same⟩
  | some i =>
  have hi : i.val < P.lists.val.length := find_lt ho.symm
  simp only [Option.map_some, Option.bind_some, lists_at P hi] at e
  dsimp only
  have closed (Q : Party) (l' : list.List) (hq : Q = { P with lists := P.lists.set i l' }) (h1 : l'.coin = P.lists.val[i.val].coin)
      (h2 : l'.positions = P.lists.val[i.val].positions) :
      Party.close Q i profile.MOST_POSITIONS ⦃ R => With P R ((memory P).close P.signer.share.group.profile i.val 16) ⦄ := by
    have hi' : i.val < Q.lists.val.length := by simpa [hq] using hi
    refine spec_mono (close_spec Q i _ hi') fun R hR => Same.fit ⟨by rw [hR.1, hq], ?_⟩ hP (close_fit hP.memory ..)
    rw [hR.2, most_eq, Memory.close, Memory.close, lists_at Q hi', lists_at P hi]
    subst hq
    simp [memory, forget, opened, h2, List.map_set, List.eraseIdx_set_eq]
  have shut := closed P P.lists.val[i.val] (by rw [show P.lists.set i P.lists.val[i.val] = P.lists from vec_ext (by simp)]) rfl rfl
  by_cases d : b.val.length = 10
  · rw [if_pos d] at e
    cases e
    rw [if_neg (by scalar_tac)]
    simp only [bind_tc_ok, uncurry_apply_pair, Bool.false_eq_true, if_false, Party.step_at]
    rw [if_pos (by scalar_tac)]
    simp only [bind_tc_ok, uncurry_apply_pair, core.result.Result.is_err, if_true, Committing.wipe_eq]
    exact spec_bind shut fun R hR => (spec_ok _).2 ⟨rfl, hR⟩
  rw [if_neg d] at e
  have mem : opened P.lists.val[i.val] ∈ (memory P).lists := List.mem_of_getElem? (lists_at P hi)
  obtain ⟨n, en, hn⟩ := spec_imp_exists (byte_spec b 10#usize (by simp; omega))
  have hn : (UScalar.cast .Usize n).val = byteAt (bytes b.val) 10 := by simpa using hn
  obtain ⟨s, es, hs, -⟩ := spec_imp_exists (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨11#usize⟩ b (by simp; omega))
  have es : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) b ⟨11#usize⟩ = ok s := es
  have hs : bytes s.val = (bytes b.val).drop 11 := by rw [hs, bytes_drop]; rfl
  obtain ⟨back, fits, bad⟩ := (hW hX.words P.signer P.lists.val[i.val]).2.2 (UScalar.cast .Usize n) s (hP.memory.lists.2 _ mem) (hn ▸ byteAt_lt _ _)
  rw [hn] at back
  rw [hn, hs] at fits bad
  obtain ⟨u, eu, hu⟩ := spec_imp_exists back
  obtain ⟨v, ev, hv⟩ := spec_imp_exists fits
  rw [if_pos (by scalar_tac)]
  simp only [index_eq _ _ hi, en, es, eu, ev, lift, bind_tc_ok, uncurry_apply_pair, Party.step_at, if_neg (show ¬ Slice.len b ≤ 10#usize by scalar_tac)]
  cases u with
  | true =>
    cases v with
    | true =>
      rw [if_pos ⟨hu.1 rfl, hv.1 rfl⟩] at e
      cases e; exact (spec_ok _).2 ⟨rfl, same⟩
    | false =>
      have no := fun z => Bool.false_ne_true (hv.2 z)
      rw [if_neg fun z => no z.2, bad no aes _] at e
      cases e
      simp only [bind_tc_ok, uncurry_apply_pair, core.result.Result.is_err, if_true, Committing.wipe_eq, Bool.false_eq_true, if_false]
      exact spec_bind shut fun R hR => (spec_ok _).2 ⟨rfl, hR⟩
  | false =>
  rw [if_neg fun z => Bool.false_ne_true (hu.2 z.1), Option.map_eq_some_iff] at e
  obtain ⟨y, ey, e⟩ := e
  simp only [Bool.false_eq_true, if_false, index_mut_eq _ _ hi, bind_tc_ok, uncurry_apply_pair, bind_assoc_eq]
  refine spec_bind (hT aes hX _ hP.signer _ P.stock _ s (.new U8) (hP.memory.lists.2 _ mem) hP.memory.store (hP.memory.owned.committed _ mem)
    (hn ▸ byteAt_lt _ _) (by simp) y (by rw [hn, hs]; exact ey)) ?_
  rintro ⟨r, l', st', out⟩ h
  rcases r with ⟨⟩ | e' <;> rcases y with e'' | y <;> simp only [uncurry'_pair] at h <;> cases e
  · obtain ⟨h1, -, h3, h4, h5, -⟩ := h
    simp only [uncurry_apply_pair, core.result.Result.is_err, bind_tc_ok, Bool.false_eq_true, if_false, spec_ok]
    refine ⟨by simpa [Matches] using h1, Same.fit ⟨rfl, ?_⟩ hP (step_fit hP.memory (lists_at P hi) ey h5)⟩
    simp [memory, h3, h4, List.map_set]
  · obtain ⟨rfl, rfl, h3, h4⟩ := h
    simp only [uncurry_apply_pair, core.result.Result.is_err, bind_tc_ok, if_true, Committing.wipe_eq]
    exact spec_bind (closed _ l' rfl h3 h4) fun R hR => (spec_ok _).2 ⟨rfl, hR⟩

omit X in
theorem With.after {P Q R : Party} {m m'} (h : With P Q m) (h' : With Q R m') : With P R m' := ⟨by rw [h'.1, h.1], h'.2⟩

end Refine.Frazil.Holder
