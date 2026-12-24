import Refine.FrazilRobust.Proof.Party.Names
import Refine.FrazilRobust.Proof.Party.Fit
/-! # The entry List -/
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
open frazil.view (Name)

variable {P : Party} {A : Option Approval} {M : Memory}
/-- The counts after one part. -/
def Up (u v : party.Used) : Prop :=
  v.batches.val ≤ u.batches.val + 1 ∧ v.attempts.val ≤ u.attempts.val + 128 ∧ v.lists.val ≤ u.lists.val + 1 ∧ v.served = u.served
theorem up_of {u v : party.Used} (e : v = u) : Up u v := e ▸ ⟨Nat.le_succ _, Nat.le_add_right .., Nat.le_succ _, rfl⟩
/-- The code gives this reply and holds this memory, which fits. -/
def Post (P : Party) (y : Res (alloc.vec.Vec U8) × Party × Option Approval) (r : Except Abort Bytes × Memory) : Prop :=
  Matches (bytes ·.val = ·) y.1 r.1 ∧ IsParty y.2.1 y.2.2 r.2 ∧ FitMemory r.2 ∧ Up P.used y.2.1.used
theorem card_eq (S : ℕ) : (members S).card = card S := SeedEngine.Proof.Naming.members_card S
theorem and_low {S n : ℕ} : S &&& (2 ^ n - 1) = S ↔ S < 2 ^ n := by
  rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_eq_iff_lt (by positivity)

variable [X : Ext]
theorem approved_spec (h : IsParty P A M) (hh : FitHolder P.holder) (S : U32) : Party.approved P A S ⦃ r => r = (A.filter fun w =>
    S.val < 2 ^ P.holder.share.group.profile.n.val ∧ card S.val = P.holder.share.group.profile.t.val ∧ S.val.testBit P.holder.keys.me.val ∧
    w.key = (P.holder.share.group.kid, P.holder.share.group.tr) ∧ M.lists.length < 64).map (·.mu) ⦄ := by
  unfold Party.approved
  rcases A with _ | w
  · exact (spec_ok _).2 rfl
  simp only [group_eq, me_eq, bind_tc_ok, lift, Option.filter_some, decide_eq_true_eq]
  let Q := S.val < 2 ^ P.holder.share.group.profile.n.val ∧ card S.val = P.holder.share.group.profile.t.val ∧ S.val.testBit P.holder.keys.me.val
  refine spec_bind (Frazil.Proof.all_served hh.sizes.served) fun a ha =>
    spec_bind (Pₘ := fun x => x.1 = P.holder.share.group.profile ∧ (x.2 = true ↔ Q)) ?_ fun ⟨p, b⟩ ⟨hp, hb⟩ => ?_
  · have z := outside_zero (S := S) (U := a) rfl rfl
    rw [ha, everyone, and_low] at z
    refine ite_spec (fun c => spec_bind (SeedEngine.Proof.count_members_spec S) fun n hn => ?_) fun c =>
      (spec_ok _).2 ⟨rfl, by simp [Q, mt z.2 c, ← z, c]⟩
    have e : (UScalar.cast .Usize n).val = card S.val := by rw [← card_eq, ← hn]; scalar_tac
    refine spec_bind (Pₘ := fun b => b = true ↔ Q) ?_ fun b hb => (spec_ok _).2 ⟨rfl, hb⟩
    refine ite_spec (fun d => spec_bind (U32.ShiftRight_spec _ _ hh.terms.2.2.2.1) fun i ⟨ei, _⟩ => (spec_ok _).2 ?_) fun d =>
      (spec_ok _).2 ⟨nofun, fun q => absurd (UScalar.eq_of_val_eq (e.trans q.2.1)) d⟩
    simp [Q, z.1 c, ← e, d, ← (bit_test (x := S) (one := 1#u32) rfl ei rfl).1, UScalar.eq_equiv]
  replace hb : b = true ↔ Q := hb
  simp only [uncurry_apply_pair, frazil.key.Group.impl.tr, bind_tc_ok]
  refine ite_spec (fun c => spec_bind (Pair.Insts.CoreCmpPartialEqPair.ne_spec _ _ _ _ _ _ (array_ne _ _) (array_ne _ _)) fun d hd => ?_)
    fun c => (spec_ok _).2 (by rw [if_neg fun q => c (hb.2 ⟨q.1, q.2.1, q.2.2.1⟩)]; rfl)
  have hd : d = true ↔ w.key ≠ (P.holder.share.group.kid, P.holder.share.group.tr) := by simp [hd, Prod.ext_iff, imp_iff_not_or]
  have len : P.lists.len ≥ party.MOST_HELD ↔ ¬ M.lists.length < 64 := by simp [party.MOST_HELD, nums, h.lists.length_eq]
  refine ite_spec (fun q => (spec_ok _).2 (by rw [if_neg fun z => hd.1 q z.2.2.2.1]; rfl)) fun q => ite_spec
    (fun u => (spec_ok _).2 (by rw [if_neg fun z => len.1 u z.2.2.2.2]; rfl)) fun u => (spec_ok _).2 ?_
  rw [if_pos ⟨(hb.1 c).1, (hb.1 c).2.1, (hb.1 c).2.2, not_not.1 (mt hd.2 q), not_not.1 (mt len.2 u)⟩]; rfl
theorem unspent_spec (W : Words64) (h : IsParty P A M) (coin : Name) (i : Usize) (e : M.shelf.batch (ident coin).1 = some i.val) :
    Party.unspent P coin i ⦃ r => (r = true ↔ M.shelf.FreeCoin (ident coin) ∧ M.find (nameBytes 8 (ident coin)) = none) ⦄ := by
  have lt := (List.findIdx?_eq_some_iff_getElem.1 e).1
  have free : M.shelf.FreeCoin (ident coin) ↔ M.shelf[i.val].coins.val[coin.index.val]? = some true := by
    simp only [Shelf.FreeCoin, Shelf.held, e]; simp [lt, ident]
  simp only [(fields h).2.2.2.1] at lt free ⊢
  unfold Party.unspent
  refine ok_step (index_eq _ i lt) (spec_bind (Frazil.Proof.name_put_spec coin 8#usize _ W (by simp) (by simp)) fun s ⟨es, ls⟩ =>
    ite_spec (fun c => ?_) fun c => (spec_ok _).2 (by rw [free, List.getElem?_eq_none (by scalar_tac)]; simp))
  have c : coin.index.val < P.stock.val[i.val].coins.val.length := by scalar_tac
  rw [List.getElem?_eq_getElem c, Option.some.injEq] at free
  refine ok_step (index_eq _ _ c) (ite_spec (fun d => spec_bind (find_spec h _ (by simp at ls; simp [ls])) fun o eo => (spec_ok _).2 ?_)
    fun d => (spec_ok _).2 (by simp [free, d]))
  rw [deref_val, es] at eo
  rw [free, ← show _ = M.find (nameBytes 8 (ident coin)) from eo]; cases o <;> simp [d, core.option.Option.is_none]
theorem list_items_spec (P : Party) (l : Slice (Name × Name)) : Party.list_items P l ⦃ P' => ∃ s, P' = { P with stock := s } ∧ s.val =
    (Desk.pairs l.val).foldl (fun m a => (Shelf.markAttempt m a.1 (some .Listed)).markKit a.2 (some .Listed)) P.stock.val ⦄ := by
  unfold Party.list_items Party.list_items_loop
  generalize hf : (fun (m : Shelf) (a : Ident × Ident) => _) = f
  refine index_loop _ (fun k (Q : Party) => ∃ s, Q = { P with stock := s } ∧ s.val = ((Desk.pairs l.val).take k).foldl f P.stock.val) _ _ _ _ (by simp) ⟨_, rfl, rfl⟩ ?_ ?_
  · rintro k it it' _ hk e ⟨s, rfl, q⟩
    have hk : k.val < l.val.length := by simpa using hk
    obtain ⟨a, n, e0⟩ : ∃ u v, l.val[k.val] = (u, v) := ⟨_, _, rfl⟩
    simp only [Party.list_items_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_index_eq l k hk, e0]
    refine spec_bind (((stocks_holds.2.2.2.2.2 s).2.1 a).2.2.2 _).1 fun t et => spec_bind (((stocks_holds.2.2.2.2.2 t).2.1 n).2.2.2 _).2 fun u eu =>
      (spec_ok _).2 ⟨_, rfl, u, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by simpa [Desk.pairs] using hk), List.foldl_append, ← q, eu, et, ← hf]; simp [Desk.pairs, e0]
  · rintro it it' _ e ⟨s, rfl, q⟩
    simp only [Party.list_items_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, s, rfl, by rwa [List.take_of_length_le (by simp [Desk.pairs])] at q⟩

theorem start_spec {aes} (hX : Sound aes) (h : IsParty P A M) (f : FitMemory M) (room : M.begun + 1 < 2 ^ 64) (b : Slice U8) :
    Follows (Party.start P A b) (Post P) (begins aes (bytes b.val)) M := by
  have W := hX.words
  suffices core : Follows (Party.start P A b) (fun y r => Matches (bytes ·.val = ·) y.1 r.1 ∧ IsParty y.2.1 y.2.2 r.2 ∧ Up P.used y.2.1.used)
      (begins aes (bytes b.val)) M from fun r e => spec_mono (core r e) fun y q => ⟨q.1, q.2.1, Fits.begins_fit hX f e, q.2.2⟩
  obtain ⟨f1, -, -, f4, f5⟩ := fields h
  have hh : FitHolder P.holder := f1 ▸ f.holder.1
  have stop (e : Abort) : (ok (.Err e, P, A) : Result (Res (alloc.vec.Vec U8) × Party × Option Approval)) ⦃ y =>
      Matches (bytes ·.val = ·) y.1 (.error e) ∧ IsParty y.2.1 y.2.2 M ∧ Up P.used y.2.1.used ⦄ := (spec_ok _).2 ⟨rfl, h, up_of rfl⟩
  unfold Party.start begins
  refine .get (.step (((readers_holds W 0#usize b (by simp)).2.2.1 4#usize).2 (by simp)) fun ⟨r, p⟩ q => ?_)
  simp only [uncurry', UScalar.ofNatCore_val_eq, List.drop_zero, bytes_length] at q
  refine .test (fun c => ?_) fun c => ?_ <;> rw [bytes_length] at c
  swap; · obtain ⟨rfl, -⟩ := if_neg c ▸ q; exact ok_step rfl (ok_step (residual_eq _ _) (stop _))
  obtain ⟨⟨n, rfl, en⟩, -⟩ := if_pos c ▸ q
  have eS : (UScalar.cast .U32 n).val = number ((bytes b.val).take 4) := by
    have := number_lt ((bytes b.val).take 4)
    rw [UScalar.cast_val_eq, en]; exact Nat.mod_eq_of_lt (this.trans_le (Nat.pow_le_pow_right (by norm_num) (List.length_take_le ..)))
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift]
  generalize UScalar.cast .U32 n = S at eS
  rw [← eS, f1, f5]
  refine .step (approved_spec h hh S) fun o eo => .clear (fun w ew => ?_) fun e ee => ?_
  swap
  · obtain ⟨q, rfl⟩ := orElse_error ee
    rw [eo, q]; exact stop _
  have ew := orElse_ok ew
  rw [ew] at eo
  obtain ⟨-, t1, t2, t3, -, t4⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ := by simpa only [decide_eq_true_eq] using Option.filter_eq_some_iff.1 ew
  subst eo
  refine .step (slice_tail b _ c) fun s es => .step (items_spec W h s) fun r hr => ?_
  rw [es, bytes_drop] at hr
  refine .clear (fun names en => ?_) fun e ee => ?_
  swap; · cases matches_err' (ee ▸ hr); exact ok_step rfl (ok_step (residual_eq _ _) (stop _))
  obtain ⟨v, rfl, rfl, k, k1, k2, k3⟩ := matches_ok' (en ▸ hr)
  rw [List.length_map] at k3
  have v0 : (0#usize).val < v.val.length := by simp; omega
  simp only [Option.map_some, branch_ok, bind_tc_ok, index_eq v 0#usize v0]
  generalize ec : v.val[(0#usize).val] = coin
  have ec : (v.val.map ident)[0]! = ident coin := by simp [← ec, show 0 < v.val.length from v0]
  refine .step (pairs_spec W v.deref (by simpa using k3) k2) fun ps ⟨lp, ep⟩ => .step ((stocks_holds.2.2.2.2.2 P.stock).1 _ (by simp)) fun o eo => ?_
  rw [deref_val] at ep
  rw [← ep, ec]
  rw [Array.val_to_slice, ← f4] at eo
  change _ = M.shelf.batch (ident coin).1 at eo
  refine .clear (fun i ei => ?_) fun e ee => ?_
  swap
  · rw [← eo] at ee
    rcases o with _ | o <;> cases ee
    exact stop _
  rw [← eo] at ei
  rcases o with _ | j <;> cases ei
  have lt := (List.findIdx?_eq_some_iff_getElem.1 eo.symm).1
  have lt' : j.val < P.stock.val.length := f4 ▸ lt
  have at' : M.shelf[j.val]? = some P.stock.val[j.val] := by simp [f4]
  have pub := @Fits.entered_public M _ f S.val j.val
  simp only [index_eq _ j lt', bind_tc_ok, at', Option.elim_some] at pub ⊢
  refine .step ((tales_holds W).2.1 S) fun s1 e1 => .step (((tales_holds W).2.2 s1).2.1 _ (by simp [e1, Tale.empty])) fun ⟨ci, s2⟩ e2 => ?_
  rw [e1] at e2
  rw [← show (ci.val, tale s2) = _ from e2] at pub ⊢
  have l2 := enter_length (Tale.empty S.val) P.stock.val[j.val].source
  rw [← show (ci.val, tale s2) = _ from e2] at l2
  simp only [uncurry_apply_pair]
  refine .step (enter_all_spec W h ps.deref { s2 with coin := (ci, coin.index) } (by simp; omega) (by simpa [tale, Tale.empty] using l2))
    fun ⟨free, s3, ds⟩ ⟨u1, u2, u3⟩ => .step (unspent_spec W h coin j eo.symm) fun b1 hb1 => ?_
  rw [deref_val] at u1 u3
  change (tale s3, digests ds.val) = List.foldl M.entered ({ tale s2 with coin := (ci.val, (ident coin).2) }, []) _ at u1
  have pub := fun d hc hf => @pub d (ident coin) (Desk.pairs ps.val) ⟨S.hBounds, f1 ▸ t2⟩ eo.symm hc (by simp [Desk.pairs]; omega) hf
  rw [← u1] at pub ⊢
  have sg : s3.signers = S := UScalar.eq_of_val_eq (by
    have : ∀ (l : List (Ident × Ident)) y, (l.foldl M.entered y).1.signers = y.1.signers := fun l => by
      induction l with
      | nil => exact fun _ => rfl
      | cons a l ih => intro y; rw [List.foldl_cons, ih]; unfold Memory.entered Tale.enter; split <;> [(dsimp only; split_ifs <;> rfl); rfl]
    have := u1 ▸ this _ _
    exact this.trans (by have := congrArg (·.2.signers) e2; unfold Tale.enter at this; simpa [Tale.empty] using this))
  obtain ⟨ru, er⟩ := shift_ok 24#i32 (by simp)
  simp only [uncurry_apply_pair, rule.AMONG, er, holds_eq, bind_tc_ok, if_true]
  refine .test (fun ⟨c1, c2, c3, c4, c5, c6⟩ => ?_) fun no => ite_spec (fun a => ite_spec (fun a' => spec_bind (among_spec s3) fun z hz =>
    ite_spec (fun a'' => absurd ⟨(hb1.1 a).1, (hb1.1 a).2, (u3.1 a').1, (u3.1 a').2.1, (u3.1 a').2.2, sg ▸ hz.1 a''⟩ no) fun _ => stop _) fun _ => stop _) fun _ => stop _
  rw [if_pos (hb1.2 ⟨c1, c2⟩), if_pos (u3.2 ⟨c3, c4, c5⟩)]
  refine .step (among_spec s3) fun z hz => ?_
  rw [if_pos (hz.2 (sg ▸ c6))]
  simp only [group_eq, bind_tc_ok]
  refine .step (Frazil.Proof.list_spec _ S w.mu coin ds.deref W (by simp; omega)) fun d ed => .rich fun x ex => .becomes (.pure ?_)
  obtain ⟨p1, p2, p3, p4, p5⟩ := pub (bytes d.val) c1 c5 c6
  have u : P.used.lists.val = M.begun := (List.cons.inj (List.cons.inj (List.cons.inj h.used).2).2).1
  refine spec_bind (((stocks_holds.2.2.2.2.2 P.stock).2.2.1 j _ (List.getElem?_eq_getElem lt')).2 _ _) fun s5 e5 => spec_bind (list_items_spec _ _) ?_
  rintro _ ⟨s6, rfl, e6⟩
  refine spec_bind (U64.add_spec (by simp [U64.max_eq]; omega)) fun born eb => spec_bind (Lists.start_spec hX hh { s3 with first := d } w.mu coin ps born _
    (f1 ▸ p1) p2 (show (tale s3).signers.testBit _ from p3 ▸ t3) p4 (p5.trans (by simp [Desk.pairs])) (by omega) (by simp)) ?_
  rintro ⟨l, out⟩ ⟨y, ey, y1, y2, -⟩
  obtain rfl : x = y := by
    rw [deref_val] at ed
    rw [← show bytes d.val = listDigest _ _ _ _ (digests ds.val) from ed, ← u, ← show born.val = P.used.lists.val + 1 from eb] at ex
    exact Option.some.inj (ex.symm.trans ey)
  refine spec_bind (push_at W _ _ (by have := h.lists.length_eq; dsimp only; omega)) fun ls el => spec_bind (stocks_holds.2.2.2.2.2 s6).2.2.2 fun s7 e7 =>
    (spec_ok _).2 ⟨by simpa [Matches] using y2, ⟨?_, el ▸ List.rel_append h.lists (.cons y1 .nil), ?_, h.last⟩, Nat.le_succ _, Nat.le_add_right .., eb.le, rfl⟩
  · rw [e7, e6, e5, deref_val, (fields h).2.1, (fields h).2.2.1, f4]; rfl
  · have := h.used; simp only [List.cons.injEq] at this ⊢; exact ⟨this.1, this.2.1, by rw [eb, u]; rfl, this.2.2.2⟩

theorem copy_spec (t s : Slice U8) (h : t.val.length = s.val.length) : core.slice.Slice.copy_from_slice core.marker.CopyU8 t s ⦃ r => r = s ⦄ :=
  core.slice.Slice.copy_from_slice.step_spec _ _ s h
theorem head_mut (a : Array U8 10#usize) : core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8)) a
    { «end» := 8#usize } ⦃ t back => t.val.length = 8 ∧ ∀ s : Slice U8, s.val.length = 8 → (back s).val = s.val ++ a.val.drop 8 ⦄ := by
  step as ⟨t, back, h1, h2, h3⟩
  exact ⟨by simpa using h2, fun s hs => by rw [h3]; simp [List.setSlice!, hs]⟩
theorem tail_mut (a : Array U8 10#usize) : core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFromUsizeSlice U8)) a
    { start := 8#usize } ⦃ t back => t.val.length = 2 ∧ ∀ s : Slice U8, s.val.length = 2 → (back s).val = a.val.take 8 ++ s.val ⦄ := by
  step as ⟨t, back, h1, h2, h3⟩
  exact ⟨by simpa using h2, fun s hs => by rw [h3]; simp [List.setSlice!, hs]⟩
theorem close_named_spec (W : Words64) (h : IsParty P A M) (b : Slice U8) : Party.close_named P b ⦃ P' =>
    IsParty P' A (((Memory.coinIn (bytes b.val)).bind M.find).elim M (M.close · none)) ∧ P'.used = P.used ⦄ := by
  have := umax W
  have := b.property
  unfold Party.close_named Memory.coinIn
  simp only [bytes_length]
  by_cases c : 4 < b.val.length
  swap
  · rw [if_neg (show ¬ b.len > 4#usize from c), if_neg (by omega)]
    exact ok_step rfl (spec_bind (Usize.add_spec (by simp; omega)) fun i hi => ite_spec (fun q => absurd q (by scalar_tac)) fun _ => (spec_ok _).2 ⟨h, rfl⟩)
  have e4 : Slice.index_usize b 4#usize = ok b.val[4] := slice_index_eq b 4#usize c
  rw [if_pos (show b.len > 4#usize from c), byteIn_at b c]
  have small := b.val[4].hBounds
  refine spec_bind (Pₘ := fun a => a.val = 6 + 8 * b.val[4].val) (ok_step e4 (ok_step rfl (spec_bind (Usize.mul_spec (by scalar_tac)) fun x hx =>
    spec_mono (Usize.add_spec (by scalar_tac)) fun y hy => by rw [hy, hx, cast_byte]; rfl))) fun a ha => spec_bind (Usize.add_spec (by scalar_tac)) fun i hi => ?_
  rw [← ha]
  refine ite_spec (fun q => ?_) fun q => (spec_ok _).2 ⟨by rwa [if_neg fun z => q (by scalar_tac)], rfl⟩
  have q : a.val + 3 ≤ b.val.length := by scalar_tac
  have ea := slice_index_eq b a (by omega)
  rw [byteIn_at b (by omega)]
  refine ok_step ea (ok_step e4 (ite_spec (fun u => ?_) fun u => (spec_ok _).2 ⟨by rwa [if_neg fun z => u z.2], rfl⟩))
  have u : b.val[a.val].val < b.val[4].val := u
  rw [if_pos ⟨q, u⟩]
  refine ok_step ea (ok_step rfl (spec_bind (Usize.mul_spec (by scalar_tac)) fun x hx => spec_bind (Usize.add_spec (by scalar_tac)) fun y hy => ?_))
  have hy : y.val = 5 + 8 * b.val[a.val].val := by rw [hy, hx, cast_byte]; rfl
  refine spec_bind (head_mut _) fun ⟨t, back⟩ ⟨t1, t2⟩ => spec_bind (Usize.add_spec (by scalar_tac)) fun z hz =>
    spec_bind (slice_part b y z (by scalar_tac) (by simp at hz; omega)) fun s es => spec_bind (copy_spec t s (by simp [es, hz, t1]; omega))
    fun s' es' => spec_bind (tail_mut _) fun ⟨t', back'⟩ ⟨t3, t4⟩ => spec_bind (Usize.add_spec (by scalar_tac)) fun m hm => spec_bind (Usize.add_spec (by scalar_tac))
    fun n hn => spec_bind (slice_part b m n (by scalar_tac) (by simp at hn; omega)) fun w ew =>
    spec_bind (copy_spec t' w (by simp [ew, hm, hn, t3]; omega)) fun w' ew' => ok_step rfl
    (spec_bind (find_spec h _ (by simp)) fun o eo => ?_)
  have l8 : s.val.length = 8 := by simp [es, hz]; omega
  rw [Array.val_to_slice, t4 w' (by simp [ew', ew, hm, hn]; omega), t2 s' (es' ▸ l8), es', ew', List.take_left' l8, es, ew, hz, hm, hn, hy, bytes_append,
    bytes_take, bytes_drop, bytes_take, bytes_drop] at eo
  simp only [UScalar.ofNatCore_val_eq, Nat.add_sub_cancel_left, Nat.add_sub_add_left] at eo
  rw [Option.bind_some, ← eo]
  rcases o with _ | k
  exacts [(spec_ok _).2 ⟨h, rfl⟩, close_spec h k _ (find_lt eo.symm) keeps_none]
theorem list_spec {aes} (hX : Sound aes) (h : IsParty P A M) (f : FitMemory M) (room : M.begun + 1 < 2 ^ 64) (b : Slice U8) :
    Follows (Party.list P A b) (Post P) (listing aes (bytes b.val)) M := by
  unfold Party.list listing
  refine .catch' (fun a t e => spec_bind (start_spec hX h f room b _ e) fun ⟨r, Q, B⟩ q => ?_) fun a t e =>
    .step (start_spec hX h f room b _ e) fun ⟨r, Q, B⟩ q => .modify (.throw ?_)
  · obtain ⟨v, rfl, -⟩ := matches_ok' q.1
    exact ok_step rfl ((spec_ok _).2 q)
  · cases matches_err' q.1
    refine ok_step rfl (spec_bind (close_named_spec hX.words q.2.1 b) fun Q' u => (spec_ok _).2 ⟨rfl, u.1, ?_, u.2 ▸ q.2.2.2⟩)
    rcases (Memory.coinIn (bytes b.val)).bind t.find with _ | k
    exacts [q.2.2.1, Fits.close_fit q.2.2.1 _ _]

end Refine.FrazilRobust.Proof.Parties
