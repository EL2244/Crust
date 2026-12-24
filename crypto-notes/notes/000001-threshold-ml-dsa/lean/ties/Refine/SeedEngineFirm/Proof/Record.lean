import Refine.SeedEngineFirm.Proof.Record.Opens
import Refine.SeedEngineFirm.Proof.Mirror
/-! # The claims of Statement.Record -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Common (Bytes)
open seed_engine.firm.account.record (Record)
namespace Record
variable {P : Plan}

theorem opensOk (W : Words64) (h : FirmOk P) : OpensOk P := by
  have few {l : List ℕ} {n} (h1 : l.Nodup) (h2 : ∀ x ∈ l, x < n) : l.length ≤ n := by
    simpa using (h1.subperm (l₂ := List.range n) fun x hx => List.mem_range.2 (h2 x hx)).length_le
  refine ⟨?_, fun c hc => ⟨by simpa using (h.tallies.2 c hc).rings.2.length_le, fun t ht => ?_⟩⟩
  · have := few (l := (tallies P).map (·.commit.val)) (List.pairwise_map.2 (h.tallies.1.imp fun c => by omega))
      (List.forall_mem_map.2 fun c hc => (h.tallies.2 c hc).rounds.2)
    exact (List.length_map (·.commit.val : program.firm.Tallied → ℕ) ▸ this).trans_lt h.lengths.2.2.2.2.2.1
  have k := (h.tallies.2 c hc).tests t ht
  have key {R T} [CommRing R] {C : SeedEngineFirm.Field R T} (r : Slots.TestOk C P t) (hC : CheckRing C.whole ∧ C.whole ≠ .Six) : t.lasts.val.length ≤ 32 ∧
      ∀ a ∈ t.lasts.val, a.place.val < P.steps.val.length ∧ let s := step P a.place.val
        CheckRing s.ring ∧ s.ring ≠ .Six ∧ ∀ u ∈ s.public, IsShown P u.val s.ring 1 := by
    have := h.toFramed.slots_bounds
    have := few (n := P.terms.slots.val) (show List.Pairwise (· ≠ ·) _ from r.lasts.1.imp ne_of_lt)
      (List.forall_mem_map.2 fun a m => (r.lasts.2.2.2 a m).1)
    refine ⟨by simp at this; omega, fun a m => ?_⟩
    obtain ⟨-, -, -, hp, u, eu, hu⟩ := r.lasts.2.2.2 a m
    have e : (step P a.place.val).ring = C.whole := (k.lasts a m).1.1.2.2.1.trans r.ring
    exact ⟨hp, e ▸ hC.1, e ▸ hC.2, fun v ev => e ▸ Option.some.inj (eu.symm.trans ev) ▸ hu⟩
  rcases k.rules with r | r | r | ⟨n, r⟩
  · exact key r ⟨.inl rfl, nofun⟩
  · exact key r ⟨.inr (.inl rfl), nofun⟩
  · exact key r ⟨.inr (.inr (.inr (.inr (.inl rfl)))), nofun⟩
  · have := h.rings.1
    have := umax W
    have e : (Build.word (firmBits P)).val = firmBits P := Mirror.word_val (by omega)
    exact key r ⟨.inr (.inr (.inl ⟨Build.word (firmBits P), rfl, by omega, by omega⟩)), nofun⟩
theorem clone64 (a : Array U8 64#usize) : (core.clone.CloneArray 64#usize core.clone.CloneU8).clone a = ok a := Clone.arr _ (fun _ => rfl) a
theorem of_spec (W : Words64) (h : OpensOk P) (views : Slice (Array U8 64#usize)) (publics : Slice store.Data) {u} (hu : Shows P publics.val u)
    (r : Usize) : firm.account.record.Record.of P views publics r ⦃ x =>
      Matches (logIn · = ·) x (orElse .Order (logAt P (views.val.map (bytes ·.val)) u r.val)) ⦄ := by
  unfold firm.account.record.Record.of logAt
  dsimp only
  split
  · rw [if_neg fun c => by have := c.1; rw [List.length_map] at this; scalar_tac]; exact (spec_ok _).2 rfl
  · have lt : r.val < views.val.length := by scalar_tac
    step with opens_spec W h r as ⟨v, hv⟩
    step with put_replies_spec W h v.deref publics (by simpa using hv) hu as ⟨o, ho⟩
    rw [← ho, bytes_length, List.length_map]
    split
    · rw [if_neg fun c => by scalar_tac]; exact (spec_ok _).2 rfl
    rw [if_pos ⟨lt, by scalar_tac⟩]
    step as ⟨i, hi⟩
    step as ⟨s, hs⟩
    refine spec_bind (toVec_spec _ clone64 s) fun z hz => (spec_ok _).2 ?_
    simp [Matches, orElse, logIn, hz, hs, hi, List.map_take]
theorem flat_spec (s : Slice (Array U8 64#usize)) (h : 64 * s.val.length ≤ Usize.max) :
    core.slice.SliceArray.as_flattened s ⦃ r => r.val = s.val.flatMap (·.val) ∧ r.val.length = 64 * s.val.length ⦄ := by
  have : (s.val.flatMap (·.val)).length = 64 * s.val.length := by simpa using flat_length s.val
  unfold core.slice.SliceArray.as_flattened
  rw [dif_pos (by omega)]
  simpa using this
theorem two_spec (x : Usize) : bytes (core.num.U16.to_le_bytes (UScalar.cast .U16 x)).to_slice.val = le 2 x.val := by
  rw [to_slice_val, u16_to_le, UScalar.cast_val_eq]; exact le_mod 2 _
theorem encode_spec (W : Words64) (r : Record) (h1 : r.views.val.length < cap) (h2 : r.opened.val.length < 2 ^ 48) :
    firm.account.record.Record.encode r ⦃ b => bytes b.val = (logIn r).bytes ⦄ := by
  have := umax W
  rw [cap_eq] at h1
  unfold firm.account.record.Record.encode
  simp only [lift, bind_tc_ok]
  refine spec_bind (toVec_spec _ (fun _ => rfl) _) fun a ha => ?_
  have la : a.val.length = 2 := by simp [ha]
  step as ⟨b, hb⟩
  step with flat_spec r.views.deref (by simp; omega) as ⟨f, f1, f2⟩
  have lb : b.val.length = 4 := by simp [hb, la]
  rw [deref_val] at f1 f2
  step as ⟨c, hc⟩
  have lc : c.val.length = 4 + f.val.length := by simp [hc, lb]
  have : c.val.length + r.opened.deref.val.length ≤ Usize.max := by rw [deref_val]; omega
  step as ⟨d, hd⟩
  rw [hd, hc, hb, ha, f1]
  simp only [bytes_append, two_spec, Log.bytes, logIn, deref_val, vec_len_val, List.length_map, bytes_length]
  simp [bytes, List.flatMap_def, List.map_flatten, Function.comp_def]
theorem decode_spec (W : Words64) (b : Slice U8) : firm.account.record.Record.decode b ⦃ r =>
    Matches (fun a y => (logIn a.1, a.2.val) = y) r (orElse .Malformed (logOf (bytes b.val))) ⦄ := by
  have := umax W
  unfold firm.account.record.Record.decode logOf
  dsimp only
  split
  · rw [if_neg (by simp; scalar_tac)]; exact (spec_ok _).2 rfl
  have four : 4 ≤ b.val.length := by scalar_tac
  have two (i) (h : i + 1 < b.val.length) : number (((bytes b.val).drop i).take 2) = b.val[i].val + 256 * b.val[i + 1].val := by
    rw [← bytes_drop, ← bytes_take, List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons h]
    simp only [List.take_succ_cons, List.take_zero, bytes_cons, bytes_nil, number_cons]
    simp [number]
  have t0 := two 0 (by omega)
  have t2 := two 2 (by omega)
  rw [List.drop_zero] at t0
  have most : firm.account.MOST_VIEWS ⦃ r => r.val = 2 ^ 10 ⦄ := by
    unfold firm.account.MOST_VIEWS
    have : (10#i32).val < System.Platform.numBits := by rw [W]; decide
    step as ⟨top, et⟩
    rw [et, Usize.size, Usize.numBits, UScalarTy.numBits, W]; rfl
  simp only [lift, bind_tc_ok]
  step as ⟨x0, e0⟩
  step as ⟨x1, e1⟩
  step as ⟨y1, f1⟩
  step as ⟨count, ec⟩
  step as ⟨x2, e2⟩
  step as ⟨x3, e3⟩
  step as ⟨y3, f3⟩
  step as ⟨len, el⟩
  have ec : number ((bytes b.val).take 2) = count.val := by rw [t0, ec, f1, e0, e1]; simp
  have el : number (((bytes b.val).drop 2).take 2) = len.val := by rw [t2, el, f3, e2, e3]; simp
  have := ec ▸ number_lt ((bytes b.val).take 2)
  have := el ▸ number_lt (((bytes b.val).drop 2).take 2)
  simp only [List.length_take, List.length_drop, bytes_length, min_eq_left (show 2 ≤ b.val.length by omega),
    min_eq_left (show 2 ≤ b.val.length - 2 by omega)] at *
  step as ⟨p, ep⟩
  step as ⟨q, eq⟩
  step as ⟨z, ez⟩
  rw [ec, el]
  split
  · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
  step with most as ⟨top, et⟩
  split
  · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
  split
  · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
  have fit : z.val ≤ b.val.length := by scalar_tac
  rw [if_pos (by scalar_tac)]
  refine spec_bind (fromElem_spec _ _ (clone64 _) _) fun v hv => ?_
  have lv : v.slice.val.length = count.val := (congrArg List.length hv).trans (List.length_replicate ..)
  simp only [alloc.vec.Vec.deref_mut, core.slice.SliceArray.as_flattened_mut, uncurry_apply_pair, bind_assoc]
  step with flat_spec v.slice (by omega) as ⟨f, _, lf⟩
  step as ⟨i, ei⟩
  step as ⟨s, hs⟩
  have : f.length = s.length := by rw [Slice.length, Slice.length, lf, lv, hs, List.slice, List.length_take, List.length_drop]; omega
  step as ⟨s3, h3⟩
  step as ⟨j, ej⟩
  step as ⟨s5, h5⟩
  refine spec_bind (toVec_spec _ (fun _ => rfl) _) fun o ho => (spec_ok _).2 ?_
  simp only [Matches, orElse, logIn, Prod.mk.injEq, Log.mk.injEq, vec_mk_val, Slice.from_val]
  refine ⟨⟨List.ext_getElem (by simp [lv]) fun k k1 k2 => ?_, by rw [ho, h5, List.slice, bytes_take, bytes_drop]; congr 2 <;> omega⟩, by omega⟩
  have : k < count.val := by simpa using k2
  simp only [List.getElem_map, List.getElem_mapIdx, List.getElem_range]
  rw [dif_pos (by simp [h3, hs, List.slice]; omega)]
  simp only [Array.from_val, h3, hs, List.slice, bytes_take, bytes_drop, List.drop_take, List.take_take, List.drop_drop]
  congr 1
  simp; omega
theorem shades {views u r m x} (hm : m ⦃ (M : firm.mirror.Mirror) => IsMirror M (.onReplies P u) ∧ M.provers.val = 0 ∧ M.words.val = [] ⦄)
    (hx : x ⦃ (y : core.result.Result Record Abort) => Matches (logIn · = ·) y (orElse .Order (logAt P views u r)) ⦄) : (do
      let m ← m
      let r ← x
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue val => ok (core.result.Result.Ok (m, val))
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual _ (core.convert.FromSame Abort) residual) ⦃ Shades P views u r ⦄ := by
  refine spec_bind hm fun M hM => spec_bind hx fun y hy => ?_
  unfold Shades
  generalize logAt P views u r = o at hy
  cases y <;> cases o <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, spec_ok]
  exacts [hy.elim, ⟨hM, hy⟩, hy, hy.elim]
theorem message_spec (c : relay.Relay) (r j : Usize) : relay.firm.Relay.message c r j ⦃ b => bytes b.val = if j.val ∈ members (preparers c.plan) then
    ((c.desk.log.val.map (Rust.owned ·.val)).getD r.val []).getD (members (preparers c.plan % 2 ^ j.val)).card [] else [] ⦄ := by
  have none : Shared0Slice.Insts.CoreDefaultDefault.default U8 ⦃ b => bytes b.val = [] ⦄ := spec_mono (empty_spec _) fun _ h => by simp [h]
  unfold relay.firm.Relay.message
  step as ⟨i, hi⟩
  have : i.val < 32 := by omega
  step as ⟨i1, h1⟩
  have : 2 ^ i.val < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) this
  have h1 : i1.val = 2 ^ i.val := by rw [h1, Nat.one_shiftLeft, U32.size, U32.numBits]; exact Nat.mod_eq_of_lt this
  have := Nat.one_le_two_pow (n := i.val)
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨k, hk⟩
  have hk : k.val = (members (preparers c.plan % 2 ^ i.val)).card := by
    rw [hk, U32.cast_Usize_val_eq, h4, h3, UScalar.val_and, h2, h1, Nat.and_two_pow_sub_one_eq_mod]; rfl
  refine spec_bind (Pₘ := fun x => x.1 = c.desk ∧ (x.2 = true ↔ j.val ∈ members (preparers c.plan) ∧ r.val < c.desk.log.val.length)) ?_ ?_
  · simp only [SeedEngine.members, Finset.mem_filter, Finset.mem_range]
    split
    · step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      have e := bit_one ha hb
      have lt : j.val < 32 := by scalar_tac
      split <;> rename_i d <;> rw [UScalar.eq_equiv, e] at d <;> cases t : c.plan.parties.preparers.val.testBit j.val <;> simp_all [preparers]
    · simp; scalar_tac
  rintro ⟨d, sent⟩ ⟨rfl, hs⟩
  simp only [uncurry_apply_pair]
  split
  · obtain ⟨m, lt⟩ := hs.1 ‹_›
    have : i.val = j.val := by have := Finset.mem_range.1 (Finset.mem_filter.1 m).1; omega
    rw [if_pos m, ← this, ← hk]
    step as ⟨v, hv⟩
    split
    · step as ⟨v1, hv1⟩
      step as ⟨v2, hv2⟩
      have : k.val < c.desk.log.val[r.val].val.length := by rw [← hv, ← vec_len_val]; assumption
      simp [List.getD_eq_getElem?_getD, lt, Rust.owned, this, hv2, hv1]
    · have : c.desk.log.val[r.val].val.length ≤ k.val := by rw [← hv, ← vec_len_val]; exact not_lt.1 ‹_›
      simpa [List.getD_eq_getElem?_getD, lt, Rust.owned, this] using none
  · split
    · have : c.desk.log.val.length ≤ r.val := by simpa [*] using mt hs.2 ‹_›
      simpa [List.getD_eq_getElem?_getD, this] using none
    · exact none

end Record
open Record

theorem records_holds : Records := by
  refine fun W => ⟨fun _ => opensOk W, fun r h => ?_, encode_spec W, decode_spec W, fun P u done h => ⟨fun r s e1 e2 hu => ?_, fun c e hu => ?_⟩⟩
  · have := List.length_pos_iff.2 h
    unfold firm.account.record.Record.done
    step as ⟨n, hn⟩
    simp [logIn, Log.done, hn]
  · simp only [firm.account.record.Record.of_run, run.firm.Run.views, run.firm.Run.state, e1, e2, bind_tc_ok]
    exact deref_val s.views ▸ of_spec W h _ _ (by simpa using hu) done
  · simp only [firm.account.record.Record.of_relay, relay.Relay.impl.plan, relay.Relay.impl.publics, relay.firm.Relay.views, e, bind_tc_ok]
    exact deref_val c.desk.views ▸ of_spec W h _ _ (by simpa using hu) done

theorem sources_holds : Sources := by
  refine fun W => ⟨⟨⟨rfl, fun _ _ => spec_mono (empty_spec _) fun _ h => by simp [h]⟩, fun _ => rfl⟩, fun r s e => ⟨⟨?_, fun a _ => ?_⟩,
    fun u done h k hu => shades ((mirrors_holds W _ h).2.1 r u rfl hu) (((records_holds W).2.2.2.2 _ u done k).1 r s rfl e hu)⟩, fun c => ⟨⟨rfl, message_spec c⟩,
    fun u done h k hu => shades ((mirrors_holds W _ h).2.2.1 c u rfl hu) (((records_holds W).2.2.2.2 _ u done k).2 c rfl hu)⟩⟩
  · simp only [run.Run.Insts.Seed_engineFirmAccountRecordSent.closed, run.firm.Run.phase, run.firm.Run.state, e,
      run.Stage.Insts.CoreCmpPartialEqStage.eq, run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq, bind_tc_ok]
    cases r.stage <;> cases s.phase <;> simp [read_discriminant, run.Stage.read_discriminant, run.firm.Phase.read_discriminant]
  · simp only [run.Run.Insts.Seed_engineFirmAccountRecordSent.message, run.firm.Run.sent, run.firm.Run.state, e, bind_tc_ok]
    split
    · have : a.val < s.sent.val.length := by scalar_tac
      step as ⟨v, hv⟩
      simp [List.getD_eq_getElem?_getD, Rust.owned, this, hv]
    · have : s.sent.val.length ≤ a.val := by scalar_tac
      exact spec_mono (empty_spec _) fun _ h => by simp [h, List.getD_eq_getElem?_getD, Rust.owned, this]

end Refine.SeedEngineFirm.Proof
