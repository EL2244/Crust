import Refine.FrazilLarge.Proof.Party.Entries
import Refine.LargeEngine.Proof.Keys
import Refine.Frazil.Proof.Chained.If
/-! # Salt and Join -/
noncomputable section
namespace Refine.FrazilLarge.Holder
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat Made)
open frazil_large.list (Signer Position)
open frazil_large.party (Party Approval)
open frazil_large.stock (Attempt Kit Load Held)
open large_engine.keys (Salt Request)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Frazil (Ident nameBytes)
open Refine.Frazil.Shelf (index_eq index_eq' index_mut_eq index_mut_eq' slice_index_eq push_eq remove_eq succ_eq vec_ext bytes_eq findIdx_take)

open Refine.Frazil.Chained (If ok_eq)
theorem back_err {α : Type} {Q : core.result.Result α Abort → Prop} (h : ∀ e, Q (.Err e)) (x) :
    If (core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α (core.convert.FromSame Abort) x) Q := by
  rcases x with x | e
  · exact x.casesOn
  · simpa [tryBack] using If.done (h e)
theorem start_order (t salt q o seat fresh) : If (batch.Batch.start t salt q (o, seat) fresh) fun r => ∀ x, r = .Ok x → x.1.order = o := by
  obtain ⟨sh, k, ring⟩ := t
  unfold batch.Batch.start
  simp only [uncurry_apply_pair]
  refine .skip fun _ => .skip fun cf => ?_
  split
  swap; · exact back_err (fun _ _ => nofun) _
  refine .pair fun _ _ _ => .skip fun _ => ?_
  split
  · exact .done fun _ => nofun
  refine .next (P := fun r => r.1 = o.kits) ?_ ?_
  · split
    exacts [.done (by simp [*]), .skip fun _ => .skip fun _ => .done (by simp [*])]
  rintro ⟨b, g⟩ rfl
  refine .skip fun _ => .skip fun _ => .skip fun _ => .skip fun _ => ?_
  split
  swap; · exact back_err (fun _ _ => nofun) _
  exact .pair fun _ _ _ => .done fun _ e => by cases e; rfl

def requestOf (n : ℕ) (b : Bytes) : Except Abort Request :=
  if h : ∃ r : Request, r.salts.val.length = n ∧ r.body.val.length < 2 ^ 32 ∧ requestBytes r = b then .ok h.choose else .error .Malformed
theorem request_spec (W : Words64) (b : Slice U8) (n : Usize) (h : n.val < 2 ^ 50) :
    Request.decode b n ⦃ r => Matches Eq r (requestOf n.val (bytes b.val)) ⦄ := by
  refine spec_mono ((requests_holds W).2.2 b n h) fun r e => ?_
  unfold requestOf
  rcases r with q | x
  · rw [dif_pos ⟨q, e⟩]
    have c := Exists.choose_spec (⟨q, e⟩ : ∃ r : Request, r.salts.val.length = n.val ∧ r.body.val.length < 2 ^ 32 ∧ requestBytes r = bytes b.val)
    exact (requests_holds W).2.1 _ _ e.2.1 c.2.1 (e.2.2.trans c.2.2.symm)
  · rw [dif_neg e.2]; exact e.1
theorem admitted_eq (P : Party) (b : Bytes) : admitted P b = (do
    let k := P.signer.share.group.profile
    let r ← requestOf (if k.absent ∧ 136 + setLength k ≤ b.length then (setOf ((b.drop 136).take (setLength k))).length else k.terms.n.val) b
    let x ← seatOf k (bytes r.body.val)
    test (P.work = none ∧ if Loads x.1 then P.signer.loads.val.length < 8 else P.stock.val.length < 64) .Order
    pure (r, x.1, x.2, ← orElse .Order P.salt)) := by
  unfold admitted requestOf
  dsimp only
  split <;> split <;> rfl

variable [X : frazil.Ext]
theorem serving_spec (hX : Real X) {s : Signer} (h : FitSigner s) (o : Order) (seat : Seat) (hs : Part s.share.group.profile seat.profile) :
    party.serving s o seat ⦃ r => Matches (fun a w => party.ring s a = ok w) r (wiresOf s o seat) ⦄ := by
  have W : Fact Words64 := ⟨hX.words⟩
  have row := h.share.1.group.row
  unfold party.serving wiresOf
  refine spec_bind (Calls.Order.attempts_spec o) fun b hb => ?_
  split
  swap; · rw [if_neg (mt hb.2 ‹_›)]; exact (spec_ok _).2 rfl
  obtain ⟨a, ea, ha⟩ := spec_imp_exists (((signers_holds.2.2 hX).2 s).1 seat.load.to_slice (by simp))
  rw [to_slice_val] at ha
  simp only [if_pos (hb.1 ‹_›), lift, ea, bind_tc_ok, ← ha]
  cases a with
  | none => exact (spec_ok _).2 rfl
  | some i =>
    have hi := load_lt ha.symm
    obtain ⟨r, er, -⟩ := spec_imp_exists Calls.rule.LOAD_SLOTS_spec
    obtain ⟨v, ev, hv⟩ := spec_imp_exists (Calls.Profile.members_spec seat.profile ⟨_, row, hs⟩)
    obtain ⟨c, ec, hc⟩ := spec_imp_exists (Calls.Profile.holds_spec s.loads.val[i.val].profile v.deref ⟨_, row, (h.loads.2 _ (List.getElem_mem hi)).part⟩)
    rw [deref_val, hv] at hc
    simp only [index_eq _ _ hi, er, holds_eq, ev, ec, bind_tc_ok, if_true, Option.map_some, Option.bind_some, List.getElem?_eq_getElem hi, orElse, ok_then,
      test, ← hc]
    by_cases d : s.loads.val[i.val].profile.terms.slots = seat.profile.terms.slots <;> cases c <;>
      simp [d, Matches, err_then, ok_then, party.ring, index_eq' _ _ hi, pure, Except.pure]

omit X in
theorem seen_spec [Fact Words64] (x : Slice U8) : party.seen x ⦃ r => bytes r.val.val = seenOf (bytes x.val) ⦄ := by
  unfold party.seen
  simp only [zeroize.Zeroizing.new, lift, bind_tc_ok]
  refine spec_bind (SeedEngine.Proof.digest_spec "frazil-large/seen" _ ⟨by decide +kernel, by decide +kernel⟩) fun a ha => (spec_ok _).2 ?_
  rw [ha, seenOf]
  simp [SeedEngine.joined, Rust.parts, Array.make]
omit X in
theorem spending_ok {P fresh o seat ring} (h : spending P fresh o seat = .ok ring) : wiresOf P.signer o seat = .ok ring := by
  unfold spending at h
  split at h
  · cases h
  · exact h
theorem join_spec (hX : Real X) {P : Party} (hP : FitParty P) (fresh) (b : Slice U8) (hu : P.used.val + 144 < 2 ^ 64) : let s := P.signer
    match admitted P (bytes b.val) with
    | .error e => Party.join P fresh b ⦃ r P' => r = .Err e ∧ P' = P ⦄
    | .ok (q, o, seat, salt) => match spending P (bytes fresh.val) o seat with
      | .error e => Party.join P fresh b ⦃ r P' => r = .Err e ∧ P' = { P with salt := none } ∧ FitParty P' ⦄
      | .ok ring => ∀ x, batch.Batch.start (s.share, s.keys, ring) salt q (o, seat) fresh = .ok x → Party.join P fresh b ⦃ r P' =>
        FitParty P' ∧ match x with
        | .Ok (B, out) => r = .Ok out ∧ P' = { P with salt := none, work := some B, used := P'.used } ∧
            P'.used.val = P.used.val + if o.kits then 0 else o.count.val
        | .Err e => r = .Err e ∧ P' = { P with salt := none } ⦄ := by
  intro s
  have W : Fact Words64 := ⟨hX.words⟩
  have big := usize_big
  have row := hP.signer.share.1.group.row
  have sl := row.seated.setLength_le
  have full1 : alloc.vec.Vec.len P.signer.loads ≥ party.MOST_LOADS ↔ ¬ P.signer.loads.val.length < 8 := by have := loads_val; scalar_tac
  have full2 : alloc.vec.Vec.len P.stock ≥ party.MOST_HELD ↔ ¬ P.stock.val.length < 64 := by have := held_val; scalar_tac
  obtain ⟨sb, es, hs⟩ := spec_imp_exists (Calls.Profile.set_bytes_spec _ row.seated)
  obtain ⟨i, ei, hi⟩ := spec_imp_exists (Usize.add_spec (x := 136#usize) (y := sb) (by simp; omega))
  have hi : i.val = 136 + sb.val := hi
  obtain ⟨n, en, hn, n50⟩ : ∃ n : Usize, (if P.signer.share.group.profile.absent = true then do
        let i3 ← if Slice.len b ≥ i then do
            let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) b ⟨136#usize, i⟩
            let v ← Profile.take_set s
            ok (alloc.vec.Vec.len v)
          else ok P.signer.keys.terms.n
        ok (true, i3)
      else ok (false, P.signer.keys.terms.n)) = ok (P.signer.share.group.profile.absent, n) ∧
      (n.val = if P.signer.share.group.profile.absent ∧ 136 + setLength P.signer.share.group.profile ≤ b.val.length then
        (setOf (((bytes b.val).drop 136).take (setLength P.signer.share.group.profile))).length else P.signer.share.group.profile.terms.n.val) ∧
      n.val < 2 ^ 50 := by
    have ge : Slice.len b ≥ i ↔ i.val ≤ b.val.length := by scalar_tac
    have t := hP.signer.keys.2.1.1
    have z := row.sizes
    cases P.signer.share.group.profile.absent
    · exact ⟨_, rfl, by simp [t], by rw [t]; omega⟩
    by_cases c : i.val ≤ b.val.length
    swap; · exact ⟨P.signer.keys.terms.n, by rw [if_pos rfl, if_neg (mt ge.1 c)]; simp, by rw [if_neg (by omega), t], by rw [t]; omega⟩
    obtain ⟨u, eu, hu, lu⟩ := spec_imp_exists (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨136#usize, i⟩ b (by simp; omega) (by simpa using c))
    have hu : bytes u.val = ((bytes b.val).drop 136).take sb.val := by rw [hu, List.slice, bytes_take, bytes_drop, hi]; simp
    have lu : u.val.length = sb.val := by rw [← bytes_length, hu]; simp; omega
    obtain ⟨v, ev, hv⟩ := spec_imp_exists (Calls.Profile.take_set_spec u (by omega))
    have lv : v.val.length = (setOf (bytes u.val)).length := by simpa using congrArg List.length hv
    have := View.rising_length (setOf_rising (bytes u.val))
    refine ⟨v.len, ?_, by rw [if_pos ⟨rfl, by omega⟩, ← hs, ← hu, ← lv]; simp, by simp at this ⊢; omega⟩
    rw [if_pos rfl, if_pos (ge.2 c), show core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) b ⟨136#usize, i⟩ = ok u from eu]
    simp [ev]
  obtain ⟨r, er, hr⟩ := spec_imp_exists (request_spec hX.words b n n50)
  rw [admitted_eq]
  unfold Party.join
  simp only [large_engine.keys.Keys.impl.terms, es, ei, bind_tc_ok, en, uncurry_apply_pair, er, bytes_length, ← hn]
  rcases matches_cases hr with ⟨e, rfl, ex⟩ | ⟨q, _, rfl, ex, rfl⟩
  · simp [ex, err_then, tryBranch, tryBack]
  obtain ⟨r, er, hr⟩ := spec_imp_exists (Calls.Seat.read_spec _ q.body.deref row)
  rw [deref_val] at hr
  simp only [ex, ok_then, tryBranch, bind_tc_ok, er]
  rcases matches_cases hr with ⟨e, rfl, ex⟩ | ⟨⟨o, seat⟩, _, rfl, ex, rfl⟩
  · simp [ex, err_then, tryBack]
  obtain ⟨bd, part, -⟩ := Calls.seatOf_ok row ex
  obtain ⟨l, el, hl⟩ := spec_imp_exists (Calls.Order.loads_spec o)
  have ef : (if l = true then ok (P.stock, decide (¬ P.signer.loads.val.length < 8)) else ok (P.stock, decide (¬ P.stock.val.length < 64))) =
      ok (P.stock, decide (¬ if Loads o then P.signer.loads.val.length < 8 else P.stock.val.length < 64)) := by
    split <;> rename_i z
    exacts [by simp only [if_pos (hl.1 z)], by simp only [if_neg (mt hl.2 z)]]
  simp only [ex, ok_then, bind_tc_ok, uncurry_apply_pair, el, full1, full2, ef, test, core.option.Option.is_some, core.option.Option.take]
  rcases hw : P.work with _ | w
  swap
  · simp only [Option.isSome_some, if_true, reduceCtorEq, false_and, if_false, err_then]
    exact (spec_ok _).2 ⟨rfl, by rw [← hw]⟩
  by_cases room : if Loads o then P.signer.loads.val.length < 8 else P.stock.val.length < 64
  swap; · simp [room, err_then, ← hw]
  simp only [room, and_self, if_true, ok_then, not_true, decide_false, Option.isSome_none, Bool.false_eq_true, if_false]
  rcases hs : P.salt with _ | salt
  · simp [orElse, ← hw, ← hs]
  have idle : FitParty { P with salt := none, work := none } := ⟨hP.signer, hP.memory, nofun⟩
  obtain ⟨r, er, hr⟩ := spec_imp_exists (serving_spec hX hP.signer o seat part)
  obtain ⟨z, ez, hz⟩ := spec_imp_exists (seen_spec fresh.to_slice)
  obtain ⟨c, ec, hc⟩ := spec_imp_exists (SeedEngine.Proof.same_spec z.val.to_slice P.seen.val.to_slice)
  have hc : c = true ↔ seenOf (bytes fresh.val) = bytes P.seen.val.val := by
    rw [hc, to_slice_val, to_slice_val, ← to_slice_val fresh, ← hz, bytes_inj]
  simp only [orElse, ok_then, pure, Except.pure, er, bind_tc_ok, lift, ez, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    Frazil.Proof.Keys.full_slice, ec, spending, ← hc]
  cases c
  swap; · simpa using idle
  simp only [Bool.false_eq_true, if_false]
  rcases matches_cases hr with ⟨e, rfl, ex⟩ | ⟨a, ring, rfl, ex, er⟩ <;> rw [show wiresOf s o seat = _ from ex]
  · simpa [tryBack] using idle
  intro x hx
  simp only [bind_tc_ok, er, show batch.Batch.start (P.signer.share, P.signer.keys, ring) salt q (o, seat) fresh = ok x from hx]
  rcases x with ⟨B, out⟩ | e
  swap; · simpa [tryBack] using idle
  have e1 := usize_cast_u64 o.count
  have e2 : (UScalar.cast_fromBool .U64 (decide (¬ o.kits = true))).val = if o.kits then 0 else 1 := by cases o.kits <;> simp
  have cl := bd.count_le
  have e3 : o.count.val * (if o.kits then 0 else 1) = (if o.kits then 0 else o.count.val) ∧ (if o.kits then 0 else o.count.val) ≤ 144 := by
    cases c : o.kits <;> simp [cl.2, c]
  simp only [bind_tc_ok, uncurry_apply_pair, lift]
  refine spec_bind (U64.mul_spec (by rw [e1, e2, e3.1]; scalar_tac)) fun u hu => ?_
  rw [e1, e2, e3.1] at hu
  refine spec_bind (U64.add_spec (by rw [hu]; scalar_tac)) fun v hv => (spec_ok _).2 ⟨⟨hP.signer, hP.memory, ?_⟩, rfl, rfl, by rw [← hu]; exact hv⟩
  rintro _ ⟨⟩
  exact (start_order ..).out hx _ rfl ▸ room

omit X in
theorem With.idle {P Q : Party} {m} (h : With P Q m) (s d z) :
    With { P with work := none, salt := s, drawn := d, seen := z } { Q with salt := s, drawn := d, seen := z, work := none } m :=
  ⟨by rw [h.1], h.2.1, h.2.2.signer, h.2.2.memory, nofun⟩
theorem joins : Joins := fun hX P hP => by
  refine ⟨fun fresh b => ?_, fun fresh b hu => join_spec hX hP fresh b hu⟩
  intro x
  unfold Party.impl.salt
  refine spec_bind (settle_spec hX hP b) ?_
  rintro ⟨r, Q⟩ ⟨hQ, hr⟩
  rcases r with i | e
  swap
  · obtain ⟨rfl, h⟩ := hr
    simpa [tryBranch, tryBack, show x.1 = none from h] using hQ
  obtain ⟨h1, -, h2, -⟩ := hr
  simp only [uncurry_apply_pair, tryBranch, bind_tc_ok, show x.1 = _ from h2, Option.some.injEq, List.drop_eq_nil_iff, bytes_length]
  split
  · simpa [show ¬ b.val.length ≤ i.val by scalar_tac] using hQ
  obtain ⟨y, ey, -⟩ := spec_imp_exists (((derives_holds hX.words _ hP.signer.keys.1).2 P.signer.share.group.kid).2 fresh)
  have e : Q.signer.keys = P.signer.keys := by rw [hQ.1]
  have d : Q.drawn = P.drawn := by rw [hQ.1]
  have W : Fact Words64 := ⟨hX.words⟩
  obtain ⟨c, ec, hc⟩ := spec_imp_exists (SeedEngine.Proof.same_spec fresh.to_slice (Array.repeat 64#usize 0#u8).to_slice)
  have hc : c = true ↔ bytes fresh.val = zeros 64 := by
    rw [hc, to_slice_val, to_slice_val, ← bytes_inj, LargeEngine.Proof.Pairs.zero_bytes]; rfl
  obtain ⟨u, eu, hu, -⟩ := spec_imp_exists (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨32#usize⟩ fresh.to_slice (by simp))
  obtain ⟨z, ez, hz⟩ := spec_imp_exists (seen_spec u)
  have eu : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8)) fresh ⟨32#usize⟩ = ok u := eu
  have idle : With { P with work := none } { Q with work := none } x.2 := ⟨by rw [hQ.1], hQ.2.1, hQ.2.2.signer, hQ.2.2.memory, nofun⟩
  simp only [e, hQ.same.share, ey, bind_tc_ok, Salt.impl.bytes, lift, to_vec_eq, array_eq, decide_eq_true_eq, ec, eu, ez, ← hc,
    if_pos (show b.val.length ≤ i.val by scalar_tac)]
  cases c
  swap; · exact (spec_ok _).2 ⟨y, rfl, by simpa using idle⟩
  simp only [Bool.false_eq_true, if_false, false_or, ← d]
  split <;> rename_i c <;> refine (spec_ok _).2 ⟨y, rfl, ?_⟩
  · rw [if_pos c]; exact ⟨rfl, d ▸ idle⟩
  · rw [if_neg c]
    exact ⟨_, rfl, by simp, by rw [hz, hu]; simp [List.slice, bytes_take], hQ.idle _ _ _⟩

end Refine.FrazilLarge.Holder
