import Refine.FrazilRobust.Proof.Party.Parts
/-! # Parts and letters -/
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
/-- The counts have room for k more parts. -/
def Room' (P : Party) (k : ℕ) : Prop := P.used.batches.val + 128 * k < 2 ^ 64 ∧ P.used.attempts.val + 128 * k < 2 ^ 64 ∧ P.used.lists.val + 128 * k < 2 ^ 64 ∧
  P.used.served.val + 128 * k < 2 ^ 64
theorem counts (h : IsParty P A M) : P.used.batches.val = M.batches ∧ P.used.attempts.val = M.attempts ∧ P.used.lists.val = M.begun ∧ P.used.served.val = M.served := by
  simpa using h.used
theorem tail_eq (b : Slice U8) (c : 0 < b.val.length) : ∃ s, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) b ⟨1#usize⟩ = ok s ∧
    bytes s.val = (bytes b.val).tail := by
  obtain ⟨s, es, ev⟩ := spec_imp_exists (slice_tail b 1#usize c)
  exact ⟨s, es, by rw [ev, bytes_drop]; simp⟩
theorem partsOf_length : ∀ {n b l}, partsOf n b = some l → l.length ≤ n
  | n + 1, k :: b, l, e => by
    rw [partsOf] at e
    split at e
    · cases e; simp
    · obtain ⟨x, -, u⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨l, v, rfl⟩ := Option.map_eq_some_iff.1 u
      exact Nat.succ_le_succ (partsOf_length v)
  | 0, _, _, e => by simp [partsOf] at e
  | _ + 1, [], _, e => by simp [partsOf] at e

variable [X : Ext] {aes : Cipher}
theorem salt_spec (h : IsParty P A M) (f : FitMemory M) (b : Slice U8) : Follows (Party.impl.salt P b) (After P A) (onPart aes 0 (bytes b.val)) M := by
  obtain ⟨f1, f2, f3, f4, -⟩ := fields h
  unfold Party.impl.salt onPart
  simp only [empty_eq, bind_tc_ok, decide_eq_true_eq]
  refine .get (.test (fun c => ?_) fun c => by rw [if_neg c]; exact (spec_ok _).2 (same_after h f rfl))
  rw [if_pos c, f3]
  refine .test (fun c => ?_) fun c => by rw [if_pos (by cases hq : P.ahead <;> simp_all [core.option.Option.is_some])]; exact (spec_ok _).2 (same_after h f rfl)
  rw [if_neg (by simp [c, core.option.Option.is_some])]
  refine .bind (fun coins t e => ?_) fun _ _ e => ?_ <;> obtain ⟨_, u, e⟩ := thenMap_ok e <;> obtain ⟨⟨c', s⟩, u', rfl⟩ := thenMap_ok u <;> cases e
  refine .ask fun salt es => .modify (.pure ?_)
  rw [f1] at u' es
  obtain ⟨m, em⟩ := Frazil.Proof.Lists.wipe_each (zeroize.Zeroize.Blanket.zeroize U8.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) c'.val
  refine ok_step u' (ok_step rfl (ok_step es (ok_step rfl (ok_step rfl (spec_bind (to_vec_spec _) fun out eo => ?_)))))
  simp only [Array.Insts.ZeroizeZeroize.zeroize, em, bind_tc_ok]
  have := signer_after h f s (r := .Ok out) (x := .ok (bytes salt.bytes.val)) (by simp [Matches, eo])
  exact (spec_ok _).2 ⟨this.1, ⟨by simp [f1, f3, f4, (fields h).2.2.2.2, c], h.lists, h.used, h.last⟩,
    ⟨this.2.2.1.holder, this.2.2.1.work, this.2.2.1.lists, this.2.2.1.apart⟩, up_of rfl⟩
theorem join_spec (hX : Sound aes) (h : IsParty P A M) (f : FitMemory M)
    (room : P.used.batches.val + 128 < 2 ^ 64 ∧ P.used.attempts.val + 128 < 2 ^ 64) (b : Slice U8) :
    Follows (Party.join P b) (After P A) (onPart aes 1 (bytes b.val)) M := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := fields h
  obtain ⟨c1, c2, c3, c4⟩ := counts h
  unfold Party.join onPart
  simp only [sliceOf_bytes]
  have len : P.stock.len ≥ party.MOST_HELD ↔ ¬ M.shelf.length < 64 := by simp [party.MOST_HELD, nums, f4]
  refine .get (.test (fun c => ?_) fun c => ite_spec (fun _ => (spec_ok _).2 (same_after h f rfl)) fun a => ite_spec (fun _ => (spec_ok _).2 (same_after h f rfl))
    fun a' => absurd ⟨by cases hq : P.ahead <;> simp_all [core.option.Option.is_some], not_not.1 (mt len.2 a')⟩ c)
  rw [if_neg (by simp [← f3, c.1, core.option.Option.is_some]), if_neg (mt len.1 (not_not.2 c.2)), f2]
  simp only [core.option.Option.take, uncurry_apply_pair]
  rcases es : P.salt with _ | salt
  · exact .clear nofun fun e q => by cases q; exact (spec_ok _).2 ⟨rfl, ⟨by simp [f1, f2, f3, f4, f5, es], h.lists, h.used, h.last⟩, f, up_of rfl⟩
  refine .clear (fun _ q => ?_) nofun
  cases q
  have run := ((prepares_holds aes hX).2 _ (f1 ▸ f.holder.1)).1 salt b
  have fit {s w} : FitMemory { M with salt := none, holder := { M.holder with signer := s, crew := w } } :=
    let g := Fits.holder_fit f s w; ⟨g.holder, g.work, g.lists, g.apart⟩
  refine .becomes (.bind (fun x t e => ?_) fun a t e => ?_) <;> obtain ⟨⟨y, h'⟩, u, e⟩ := thenMap_ok e <;> cases e <;> rw [f1] at u
  swap
  · refine spec_bind (run _ u) fun ⟨r, h''⟩ ⟨q, q1, q2⟩ => ?_
    cases matches_err' q; cases (q1 : h'' = h')
    exact ok_step rfl (ok_step (residual_eq _ _) ((spec_ok _).2 ⟨rfl, ⟨by simp [f3, f4, f5], h.lists, h.used, h.last⟩, by rw [q2, ← f1]; exact fit, up_of rfl⟩))
  refine .step (run _ u) fun ⟨r, h''⟩ ⟨q, q1, q2⟩ => .modify (.pure ?_)
  cases (q1 : h'' = h')
  obtain ⟨⟨a, out⟩, rfl, rfl, q3, q4⟩ := matches_ok' q
  have bench := q4 M.shelf (f1 ▸ f.holder.2) c.2
  have small : x.1.source.order.attempts.val ≤ 128 := bench.source.1.body.1.1
  have e1 : (UScalar.cast .U64 x.1.source.order.attempts).val = x.1.source.order.attempts.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (small.trans_lt (by decide))
  obtain ⟨r1, r2⟩ := room
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, Party.work, lift, bind_assoc]
  refine spec_bind (U64.add_spec (by simp [U64.max_eq]; omega)) fun i ei => spec_bind (U64.add_spec (by rw [e1, U64.max_eq]; omega)) fun j ej =>
    (spec_ok _).2 ⟨q3, ⟨by simp [f4, f5], h.lists, by simp [ei, ej, e1, c1, c2, c3, c4], h.last⟩, ?_, ei.le, by simp [ej, e1]; omega, Nat.le_succ _, rfl⟩
  rw [show h' = _ from q2, ← f1]
  refine ⟨fit.holder, ?_, f.lists, f.apart⟩
  rintro _ ⟨⟩
  rw [← f1] at bench
  exact ⟨bench.shelf, bench.source, bench.nonces, bench.kits, bench.audited, bench.stage⟩

theorem part_spec (hX : Sound aes) (h : IsParty P A M) (f : FitMemory M)
    (room : P.used.batches.val + 128 < 2 ^ 64 ∧ P.used.attempts.val + 128 < 2 ^ 64) (kind : U8) (b : Slice U8) :
    Follows (Party.part P kind b) (After P A) (onPart aes kind.val (bytes b.val)) M := by
  have W := hX.words
  have := umax W
  obtain ⟨f1, f2, f3, f4, f5⟩ := fields h
  have stop (e : Abort) : (ok (.Err e, P) : Result (Res (alloc.vec.Vec U8) × Party)) ⦃ y => After P A y (.error e, M) ⦄ := (spec_ok _).2 (same_after h f rfl)
  have work := prepare_spec hX h f b
  have short : party.SHORT.val = 10 := by simp [party.SHORT]
  have pure' {code : Result (Res (alloc.vec.Vec U8))} {x : Calling Bytes} (t : Tracks code (Matches (bytes ·.val = ·)) x) :
      Follows (do let r ← code; ok (r, P)) (After P A) (inside x) M := fun r e => by
    obtain ⟨z, u, rfl⟩ := inside_ok e
    exact spec_bind (t z u) fun _ q => (spec_ok _).2 (same_after h f q)
  unfold Party.part
  split
  · exact salt_spec h f b
  · exact join_spec hX h f room b
  · exact .get (by rw [sliceOf_bytes]; exact work.1)
  · exact .get work.2.1
  · exact .get work.2.2.1
  · exact .get (by rw [sliceOf_bytes]; exact work.2.2.2.1)
  · exact .get (commitments_spec hX h f b)
  · unfold Party.give_up
    simp only [empty_eq, bind_tc_ok, decide_eq_true_eq]
    refine .get (.test (fun c => .becomes (.pure ?_)) fun c => by rw [if_neg c]; exact stop _)
    have q : IsParty { P with salt := none } A { M with salt := none } := ⟨by simp [f1, f3, f4, f5], h.lists, h.used, h.last⟩
    rw [if_pos c]
    exact spec_bind (abandon_all q) fun Q u => (spec_ok _).2 ⟨rfl, u.1, Fits.abandon_fit ⟨f.holder, f.work, f.lists, f.apart⟩, up_of u.2⟩
  · unfold Party.spent
    refine .get (.step (Usize.add_spec (by simp [short]; omega)) fun i hi => .test (fun c => .becomes (.pure ?_)) fun c => ?_) <;> rw [bytes_length] at c
    · rw [if_neg (by scalar_tac), slice_index_eq b party.SHORT (by omega), bind_tc_ok]
      have e : b.val[party.SHORT.val].val = byteIn (bytes b.val) 10 := by simp only [short]; exact (byteIn_at b (by omega)).symm
      rw [if_neg (by scalar_tac)]
      refine spec_bind (slice_head b _ (by simp; omega)) fun s es => ok_step rfl (spec_bind (slice_tail b _ (by simp; omega)) fun t et =>
        spec_bind (index_spec t (by simp [et]; omega)) fun k hk => spec_bind (spend_spec h s _ k (by simp [es])) fun Q u => (spec_ok _).2 ?_)
      rw [e, es, hk, et, bytes_take, bytes_drop] at u
      exact ⟨rfl, u.1, Fits.spend_fit f _ _ (by simp [shortIn]; omega) c.2, up_of u.2⟩
    · refine ite_spec (fun _ => stop _) fun a => ?_
      have a : b.val.length = 11 := by scalar_tac
      rw [byteIn_at b (by omega)] at c
      exact ok_step (slice_index_eq b party.SHORT (by omega)) (ite_spec (fun _ => stop _) fun a' => absurd ⟨a, by simpa [short, nums] using a'⟩ c)
  · refine .get (acts_map _ _ ▸ .inside (fun y u => .pure ?_) fun a u => ?_) <;> unfold Party.pair <;> rw [bind_assoc] <;>
      refine spec_bind (pair_on_spec hX P (f1 ▸ f.holder.1) b _ (f1 ▸ u)) fun r q => ?_
    · obtain ⟨⟨on, out⟩, rfl, -, q, -⟩ := matches_ok' q
      simp only [branch_ok, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 (same_after h f q)
    · cases matches_err' q
      simp only [branch_err, bind_tc_ok, residual_eq]
      exact stop _
  · have tail {c : ¬ 0 < byteIn (bytes b.val) 0} {T : Result _} (hT : T = (do
        let i1 ← party.SHORT + 2#usize
        if b.len != i1 then ok (core.result.Result.Err Abort.Malformed, P) else do
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) b { start := 1#usize }
        let o ← Party.find P s
        match o with
        | none => ok (core.result.Result.Err Abort.Used, P)
        | some i => do
          let (l, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice list.List) P.lists i
          let i2 ← party.SHORT + 1#usize
          let i3 ← Slice.index_usize b i2
          let i4 ← lift (UScalar.cast .Usize i3)
          let (r, l1, h) ← list.List.account l P.holder i4
          ok (r, { P with holder := h, lists := back l1 }))) : Follows T (After P A) (onPart aes 18 (bytes b.val)) M := by
      rw [hT]
      refine .get (.step (Usize.add_spec (by simp [short]; omega)) fun i hi => ?_)
      simp only [if_neg c, bytes_length]
      refine .test (fun c => ?_) fun c => by rw [if_pos (by scalar_tac)]; exact stop _
      obtain ⟨s, es, ev⟩ := tail_eq b (by omega)
      obtain ⟨j, ej, hj⟩ := spec_imp_exists (Usize.add_spec (x := party.SHORT) (y := 1#usize) (by simp [short]; omega))
      have hj : j.val = 11 := by rw [hj, short]; rfl
      rw [if_neg (by scalar_tac)]
      simp only [es, ej, bind_tc_ok, slice_index_eq b j (by omega), lift]
      refine .step (find_spec h s (by have := congrArg List.length ev; simp at this; omega)) fun o eo => ?_
      rw [← ev, ← eo]
      rcases o with _ | k
      · exact .clear nofun fun _ q => by cases q; exact stop _
      refine .clear (fun _ q => ?_) nofun
      cases q
      have e := List.getElem?_eq_getElem (find_lt eo.symm)
      refine on_held h f k e (fun l => list.List.account l P.holder _) _ (fun l x il ex => ?_) (Fits.light_account _ _ _)
      rw [← f1]
      exact (disputes_holds aes hX _ f.holder.1 l _ x il (f.lists.2 _ (List.getElem_mem _)).1).1 _ (by rw [cast_byte, ← byteIn_at, hj]; exact ex)
    unfold Party.account
    simp only [empty_eq, bind_tc_ok, decide_eq_true_eq]
    split <;> rename_i c
    · exact tail (c := by simp [c, byteIn]) rfl
    have pos : 0 < b.val.length := by simpa using List.length_pos_iff.2 c
    rw [slice_index_eq b 0#usize pos, bind_tc_ok]
    split <;> rename_i c'
    · exact .get (by simp only [if_pos (show 0 < byteIn (bytes b.val) 0 from byteIn_at b pos ▸ c')]; exact work.2.2.2.2)
    · exact tail (c := byteIn_at b pos ▸ c') rfl
  · unfold Party.values
    have n32 : P.holder.keys.terms.n.val ≤ 32 := by have := f.holder.1.sizes.n; have := f.holder.1.sizes.f; rw [← f1, f.holder.1.terms.1]; omega
    simp only [empty_eq, bind_tc_ok, decide_eq_true_eq]
    refine .get (.test (fun c => ?_) fun c => ?_)
    · have pos : 0 < b.val.length := by by_contra z; rw [List.eq_nil_of_length_eq_zero (show b.val.length = 0 by omega)] at c; simp [byteIn] at c
      obtain ⟨s, es, ev⟩ := tail_eq b pos
      rw [byteIn_at b pos, f1] at c
      rw [if_neg (fun z => by simp [← List.length_eq_zero_iff] at z; omega), byteIn_at b pos, ← ev]
      simp only [show Slice.index_usize b 0#usize = ok b.val[0] from slice_index_eq b 0#usize pos, bind_tc_ok, lift, es]
      rw [if_neg (by scalar_tac), if_neg (by scalar_tac), bind_assoc]
      refine .step (Usize.add_spec (by scalar_tac)) fun i hi => ?_
      rw [cast_byte] at hi
      rw [bind_assoc, ← show i.val = b.val[0].val + 2 from hi]
      refine .step (((letters_holds W).2.1 s).2 i (by simp at hi; omega)) fun r hr => .clear (fun l el => ?_) fun a ea => ?_
      swap; · cases matches_err' (ea ▸ hr); simp only [branch_err, bind_tc_ok, residual_eq]; exact stop _
      obtain ⟨v, rfl, rfl⟩ := matches_ok' (el ▸ hr)
      have lv : v.val.length = i.val := by simpa [owned] using splitUp_length (orElse_ok el)
      simp only [branch_ok, bind_tc_ok]
      exact pure' (by simpa using (values_on_spec hX h f v.deref (by simp at hi; simp [lv]; omega) (by simp at hi; simp [lv]; omega)).mono fun _ _ q => q.1)
    · split <;> rename_i c0
      · exact ok_step rfl (stop _)
      have pos : 0 < b.val.length := by simpa using List.length_pos_iff.2 c0
      rw [byteIn_at b pos, f1] at c
      simp only [show Slice.index_usize b 0#usize = ok b.val[0] from slice_index_eq b 0#usize pos, bind_tc_ok, lift]
      split
      · exact ok_step rfl (stop _)
      rw [if_pos (by scalar_tac)]; exact ok_step rfl (stop _)
  · refine .get (acts_map _ _ ▸ .call (fun ⟨_, v⟩ u => .pure ?_) fun a u => ?_) <;> rw [sliceOf_bytes, f1] at u
    · exact ok_step u (ok_step rfl ((spec_ok _).2 (same_after h f rfl)))
    · exact ok_step u (ok_step rfl (ok_step (residual_eq _ _) (stop _)))
  · exact .get (seal_spec' hX h f b)
  rename_i n0 n1 n2 n3 n4 n20 n5 n6 n7 n17 n18 n19 n21 n22
  simp only [imp_false, UScalar.eq_equiv] at n0 n1 n2 n3 n4 n20 n5 n6 n7 n17 n18 n19 n21 n22
  have : kind.val ∉ [0, 1, 2, 3, 4, 20, 5, 6, 7, 17, 18, 19, 21, 22] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨n0, n1, n2, n3, n4, n20, n5, n6, n7, n17, n18, n19, n21, n22⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this
  unfold onPart
  refine .get ?_
  split <;> first | omega | skip
  unfold Party.listed
  have e9 : kind < letter.NEXT ↔ kind.val < 9 := by simp [letter.NEXT, nums]
  have e16 : kind > letter.SKETCH ↔ 16 < kind.val := by simp [letter.SKETCH, nums]
  have e10 : b.len < party.SHORT ↔ b.val.length < 10 := by simp [party.SHORT, nums]
  simp only [e9, e16, e10, bytes_length]
  refine .test (fun c => ?_) fun c => by split_ifs <;> first | exact stop _ | omega
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  refine .step (find_spec h b c.2.2) fun o eo => ?_
  rw [← eo]
  rcases o with _ | k
  · refine .step ((letters_holds W).1 kind) fun a ha => ?_
    simp only [Option.map_none, ha]
    split
    exacts [.throw (stop _), .pure ((spec_ok _).2 (same_after h f rfl))]
  · refine .step (slice_tail b _ (by omega)) fun s es => ?_
    rw [Option.map_some, ← short, ← bytes_drop, ← es]
    exact on_list_spec hX h f k kind s

end Refine.FrazilRobust.Proof.Parties
