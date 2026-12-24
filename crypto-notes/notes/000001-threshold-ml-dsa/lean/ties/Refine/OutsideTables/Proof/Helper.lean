import Refine.OutsideTables.Statement.Helper
import Refine.OutsideTables.Proof.Calls.Profile
import Refine.OutsideTables.Proof.Hand
import Refine.OutsideTables.Proof.Keys
import Refine.OutsideTables.Proof.Pairs
import Refine.Frazil.Proof.Batch.Lifted
import Refine.Frazil.Proof.Profile
import Refine.SeedEngine.Proof.Name
/-! # The calls of a helper -/
noncomputable section
namespace Refine.OutsideTables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Classical
open outside_tables.helper (Helper)
open Refine.Frazil.Batch (passed_on)

namespace Helping
theorem setOf_range (n : ℕ) : setOf (List.range n) = 2 ^ n - 1 := by
  rw [setOf, List.toFinset_range, Nat.geomSum_eq le_rfl]; simp
theorem inner_n {p : profile.Profile} (h : Row p) : p.inner.n.val = p.m.val := by
  have := h.base.2.2.2
  simp only [nats, List.map_cons, List.map_nil, List.cons.injEq] at this
  exact this.2.1
theorem all_helpers {p : profile.Profile} (h : Row p) : frazil.profile.Profile.all p.inner ⦃ r => r.val = setOf (everyone p) ⦄ :=
  spec_mono (Frazil.Proof.all_spec h.base.1) fun _ e => by rw [e, Frazil.everyone, Helping.inner_n h, everyone, Helping.setOf_range]
theorem layer_keys (H : Helper) : keysOf H.layer.val.deref = layerKeys H := by simp [keysOf, layerKeys, keyList, alloc.vec.Vec.deref]
theorem _root_.Refine.OutsideTables.FitHelper.width {H : Helper} (h : FitHelper H) : H.layer.val.deref.val.length = parties (pro H.share) := by
  simpa [alloc.vec.Vec.deref] using h.layer
theorem ordered_fits {p : profile.Profile} {b o} (e : orderOf p b = .ok o) : Fits p o := by
  unfold orderOf at e
  split_ifs at e with a c
  cases e; exact c.choose_spec.1
theorem ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl
theorem error_bind {ε α β : Type} (e : ε) (f : α → Except ε β) : (Except.error e >>= f) = .error e := rfl
theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b} (e : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ => cases e
  | ok a => exact ⟨a, rfl, e⟩
theorem need_ok {c : Prop} {e u} (h : need c e = .ok u) : c := by
  by_contra n; simp [need, n] at h
/-- What a request that is admitted has. -/
theorem joined_ok {H : Helper} {b r o s} (e : OutsideTables.joined H b = .ok (r, o, s)) : H.salt = some s ∧ H.work = none ∧ SeedEngine.Formed r ∧
    requestBytes r = b ∧ SeedEngine.Admits r H.keys s ∧ orderOf (pro H.share) (bytes r.body.val) = .ok o ∧
    r.preparers.val = setOf (everyone (pro H.share)) := by
  unfold OutsideTables.joined at e
  obtain ⟨s', es, e⟩ := bind_ok e
  dsimp only at e
  split at e
  swap
  · cases e
  rename_i c
  obtain ⟨_, ea, e⟩ := bind_ok (ok_bind .. ▸ e)
  obtain ⟨o', eo, e⟩ := bind_ok e
  obtain ⟨_, ep, e⟩ := bind_ok e
  cases e
  have hs : H.salt.filter (fun _ => H.work = none) = some s := by revert es; cases H.salt.filter _ <;> simp [orElse]
  obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 hs
  exact ⟨h1, by simpa using h2, c.choose_spec.1, c.choose_spec.2, need_ok ea, eo, need_ok ep⟩
end Helping
open Helping

theorem helperStarts_holds : HelperStarts := by
  intro W sh k x hs hk hx
  unfold Helper.new
  refine spec_bind (profile_fits_spec W sh.record.profile k.terms) fun a ha => ?_
  split
  swap
  · exact (spec_ok _).2 ((if_neg fun c => ‹¬ _› (ha.2 c.1)).mpr rfl)
  have sv := ha.1 ‹_›
  refine spec_bind ((((@shared_holds W).1 sh).2 hs).2.2 k x hk hx).1 fun b hb => ?_
  split
  · have on := hb.1 ‹_›
    refine spec_bind ((((stored_holds W).2.2.1 x).2.2.2.2 hx).2 sh.record.kid) fun l hl => (spec_ok _).2 ((if_pos ⟨sv, on⟩).mpr
      ⟨_, rfl, ⟨hs, ⟨hk, on.2.2.1⟩, ?_, nofun⟩, rfl, rfl, hl, rfl, rfl, rfl, rfl⟩)
    have := congrArg List.length hl
    simp only [keyList, layerOf, List.length_map, List.length_mapIdx] at this
    exact this.trans (hx.keys.trans (congrArg parties on.1.symm))
  · exact (spec_ok _).2 ((if_neg fun c => ‹¬ _› (hb.2 c.2)).mpr rfl)

theorem Helping.salt_eq (a b : alloc.vec.Vec U8) : alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 a b = ok (decide (a.val = b.val)) := by
  rw [show alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 a b = core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a.deref b.deref by
    simp [alloc.vec.partial_eq.PartialEqVec.eq, core.slice.cmp.PartialEqSlice.eq, UScalar.eq_equiv], slice_eq]
  simp
theorem Helping.join_spec (W : Words64) (H : Helper) (h : FitHelper H) (b : Slice U8) : match OutsideTables.joined H (bytes b.val) with
    | .error e => Helper.join H b = .ok (.Err e, H)
    | .ok (r, o, s) => ∀ y, batch.Batch.start H.share H.keys s (r, o) H.without = .ok y → match y with
      | .Err e => Helper.join H b = .ok (.Err e, { H with salt := none })
      | .Ok (B, out) => (∀ x ∈ H.used.val, x.val < 2 ^ 63) → Helper.join H b ⦃ y H' => y = .Ok out ∧
          H' = { H with salt := none, work := some B, used := H'.used } ∧ nats H'.used.val = List.zipWith (· + ·) (nats H.used.val) [1, count o 0] ⦄ := by
  have row : Row H.share.record.profile := h.share.record.row
  have hk := h.keys.1
  obtain ⟨sh, k, ly, salt, drawn, work, used, wo⟩ := H
  unfold Helper.join OutsideTables.joined
  dsimp only at row hk ⊢
  rcases salt with _ | s
  · simp [orElse, error_bind]
  rcases work with _ | B₀
  swap
  · simp [orElse, error_bind]
  obtain ⟨y, ey, hy⟩ := spec_imp_exists ((SeedEngine.Proof.requests_holds W).2.1 b)
  simp only [core.option.Option.is_none, Option.isNone_none, if_true, ey, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, Option.filter_some,
    decide_true, orElse, ok_bind, need]
  rcases y with r | e
  swap
  · obtain ⟨rfl, no⟩ := hy
    simp [dif_neg no, passed_on, error_bind]
  have ex : ∃ r, SeedEngine.Formed r ∧ requestBytes r = bytes b.val := ⟨r, hy⟩
  have one : ex.choose = r := ((SeedEngine.Proof.requests_holds W).2.2.2 _ _ [] [] ex.choose_spec.1 hy.1
    (by rw [nameInput, nameInput, ex.choose_spec.2, hy.2])).1
  obtain ⟨a, ea, rfl⟩ := spec_imp_exists (SeedEngine.Proof.admission_holds r k s hk).2
  simp only [dif_pos ex, one, ea, bind_tc_ok, orOrder]
  by_cases ad : SeedEngine.Admits r k s
  swap
  · simp [ad, passed_on, error_bind]
  obtain ⟨z, ez, hz⟩ := spec_imp_exists (order_decode_spec W row r.body.deref)
  rw [show r.body.deref.val = r.body.val by simp [alloc.vec.Vec.deref]] at hz
  simp only [if_pos ad, ez, bind_tc_ok, ok_bind]
  rcases z with o | e <;> rcases eo : orderOf sh.record.profile (bytes r.body.val) with e' | o' <;> rw [eo] at hz <;> try exact hz.elim
  swap
  · obtain rfl : e = e' := hz
    simp [passed_on, error_bind]
  obtain rfl : o = o' := hz
  obtain ⟨i, ei, hi⟩ := spec_imp_exists (all_helpers row)
  simp only [ei, bind_tc_ok, ← hi, ok_bind]
  by_cases al : r.preparers = i
  swap
  · simp [al, mt UScalar.eq_of_val_eq al]
  simp only [al, bne_self_eq_false, Bool.false_eq_true, if_false, if_true, ok_bind, pure, Except.pure, core.option.Option.take, uncurry_apply_pair]
  intro y e
  rcases y with ⟨B, out⟩ | x
  swap
  · simp [e, passed_on]
  intro small
  have := (ordered_fits eo).1
  have c0 : (o.counts.val[0]!).val = count o 0 := (SeedEngine.Proof.Gr.nats_at ..).symm
  obtain ⟨u, v, eu⟩ : ∃ u v, used.val = [u, v] := List.length_eq_two.1 used.property
  have hu := small u (by simp [eu])
  have hv := small v (by simp [eu])
  simp only [e, bind_tc_ok, uncurry_apply_pair, SeedEngine.Proof.Gr.aget used 0#usize (by simp), SeedEngine.Proof.Gr.aget used 1#usize (by simp),
    SeedEngine.Proof.Gr.aget o.counts 0#usize (by simp), lift, eu]
  have wide : (UScalar.cast .U64 (o.counts.val[0]!)).val = count o 0 := by rw [UScalar.cast_val_eq, c0]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)
  refine spec_bind (U64.add_spec (x := u) (y := 1#u64) (by scalar_tac)) fun i2 e2 => ?_
  refine spec_bind (U64.add_spec (x := v) (y := UScalar.cast .U64 (o.counts.val[0]!)) (by rw [wide]; scalar_tac)) fun i6 e6 => (spec_ok _).2 ⟨rfl, rfl, ?_⟩
  rw [wide] at e6
  simp [nats, e2, e6]

variable [X : Ext]
theorem helperJoins_holds : HelperJoins := by
  intro aes R H h
  have W := R.words
  refine ⟨rfl, rfl, rfl, fun S => ?_, fun fresh => ?_, Helping.join_spec W H h⟩
  · obtain ⟨a, ea, ha⟩ := spec_imp_exists (admits_spec W h.share.record.row S)
    unfold Helper.enrol
    simp only [ea, bind_tc_ok]
    split
    · intro b e
      rw [if_pos (ha.2 ‹_›)]
      simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
      exact spec_bind ((hands_holds aes R H.share _ h.share h.width).1 S b (layer_keys H ▸ e)) fun v hv => (spec_ok _).2 ⟨v, rfl, hv⟩
    · rw [if_neg fun c => ‹¬ _› (ha.1 c)]
  · unfold Helper.impl.salt
    rcases ew : H.work with _ | B
    · obtain ⟨s, es, hs⟩ := spec_imp_exists (SeedEngine.Proof.drawSalt_spec H.keys H.share.record.kid fresh)
      simp only [ne_eq, not_true_eq_false, if_false, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, es, bind_tc_ok,
        seed_engine.name.Salt.impl.bytes, lift, Helping.salt_eq, vec_clone]
      refine spec_bind (to_vec_spec _) fun v hv => ?_
      have hv : v.val = s.bytes.val := by simpa using hv
      simp only [hv, decide_eq_true_eq]
      split <;> rename_i c
      · exact (spec_ok _).2 ⟨s, rfl, h, Frazil.Keygen.Proof.setup_iff hs.2.1, (if_pos c).mpr ⟨rfl, rfl⟩⟩
      · refine (spec_ok _).2 ⟨s, rfl, ⟨h.share, h.keys, h.layer, ?_⟩, Frazil.Keygen.Proof.setup_iff hs.2.1,
          (if_neg c).mpr ⟨v, rfl, hv, by rw [← ew]⟩⟩
        rintro _ ⟨⟩; exact hs.1
    · rw [if_pos nofun]; simp only [core.option.Option.is_some, Option.isSome_some, if_true]

theorem helperHands_holds : HelperHands := by
  intro aes R H b fresh h
  unfold Helper.waits_for_verdict Helper.step Helper.verdict
  refine ⟨fun e => by obtain ⟨_, _, _, _, _, _, _, _⟩ := H; cases e; simp [core.option.Option.take], fun B e => ⟨by simp [e], fun y B' s => ?_, fun y s => ?_⟩⟩
  · cases y <;> simp [e, s, core.result.Result.is_err]
  · simp only [e, core.option.Option.take, uncurry_apply_pair, s, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    cases y with
    | Err x => simp [passed_on]
    | Ok m =>
      intro fm sent es
      simp only [bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
      exact spec_bind ((hands_holds aes R H.share _ h.share h.width).2.1 m fresh H.without sent fm (layer_keys H ▸ es)) fun v hv =>
        (spec_ok _).2 ⟨⟨v, rfl, hv⟩, rfl⟩

end Refine.OutsideTables.Proof
