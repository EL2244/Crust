import Refine.NunatakCores.Proof.Coordinator.Resume
import Refine.NunatakCores.Proof.Coordinator.Sums
import Refine.Mldsa.Proof.Hash
/-! # Rounds of signing -/
noncomputable section
namespace Refine.NunatakCores.Proof.Coord
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.coordinator (Coordinator)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (real)

theorem closeIf_same (b : Board) (f : Option Live) : (b.closeIf f).spent = b.spent ∧ (b.closeIf f).counts = b.counts ∧
    (b.closeIf f).current = b.current := by
  rcases f with _ | f <;> exact ⟨rfl, rfl, rfl⟩

theorem begin_spec (W : Words64) (c : Coordinator) (ctx M : Slice U8) (hc : FitCoordinator c) (hr : Room (board c)) :
    Coordinator.begin c ctx M ⦃ r c' => Turns c ((board c).begin c (bytes ctx.val) (bytes M.val)) r c' ⦄ := by
  unfold Coordinator.begin Board.begin
  have big := usize_big
  obtain ⟨r1, -, r3⟩ := hr
  step as ⟨o, ho, hmu⟩
  rcases o with _ | mu
  · have : 255 < (bytes ctx.val).length := by simpa using ho
    rw [if_pos this]
    exact (spec_ok _).mpr ⟨rfl, same_refl c, hc, rfl⟩
  have few : ctx.val.length ≤ 255 := by simpa using ho
  rw [if_neg (by simpa using few)]
  step with close_flights_spec c hc (by simp only [board, List.length_map] at r1; omega)
    (by simp only [board, List.length_map] at r1; omega) as ⟨d, hd, _⟩
  obtain ⟨sd, fd, ed⟩ := hd
  step as ⟨d', ed'⟩
  have fm : FitCoordinator { d with mu := some mu } :=
    ⟨fd.group, fd.key, fd.limits, fd.roles, fd.approvers, fd.asked, fd.parts, fd.ready, fd.current, fd.ahead, fd.macs, fd.work, fd.ended⟩
  obtain ⟨s', f', e'⟩ := unapproved_becomes fm
  rw [← ed'] at s' f' e'
  have eb : board { d with mu := some mu } = { (board c).closeFlights with
      mu := some (real.h (bytes c.group.tr.val ++ (le 1 0 ++ le 1 (bytes ctx.val).length ++ bytes ctx.val ++ bytes M.val)) 64) } := by
    rw [← ed]
    have := hmu mu rfl
    simp only [board, Option.map_some, this, bytes_length]
    rfl
  rw [eb] at e'
  have k : (board d').spent = (board c).spent ∧ (board d').counts = (board c).counts ∧ (board d').current = none := by
    rw [e']
    exact closeFlights_same _
  refine spec_mono (go_on_spec W d' f' ⟨?_, ?_, ?_⟩ ?_) fun x h => turns_of (sd.trans s') e' h
  · rw [k.1]; omega
  · rw [k.2.1]; omega
  · rw [k.2.1]; omega
  · simp [k.2.2]

theorem approved_spec (W : Words64) (c : Coordinator) (answers : Messages) (hc : FitCoordinator c) (hr : Room (board c)) :
    Coordinator.impl.approved c answers ⦃ r c' => Turns c ((board c).approve c (strings answers.val)) r c' ⦄ := by
  unfold Coordinator.impl.approved Board.approve
  have ht := T_bounds hc.group.row
  obtain ⟨r1, r2, r3⟩ := hr
  step with t_spec hc.group.row as ⟨t, et⟩
  step as ⟨i, hi⟩
  simp only [lift, bind_tc_ok]
  step as ⟨j, hj⟩
  step as ⟨b, hb⟩
  have card : (UScalar.cast .Usize i).val = (members c.approvers.val).card := by
    rw [← hi]; have := usize_big; scalar_tac
  have few : (members c.approvers.val).card ≤ 32 := (Finset.card_filter_le ..).trans (by simp)
  rw [card, hj, et] at hb
  split
  · rename_i hb'
    have sz := hb.mp hb'
    simp only [if_pos sz]
    step as ⟨o, ho⟩
    step with by_signer_spec answers t (by omega) _ few (by rw [et]; exact sz) as ⟨v, ev, sv⟩
    have fd : FitCoordinator { c with approved := o, macs := v } := by
      refine ⟨hc.group, hc.key, hc.limits, hc.roles, hc.approvers, hc.asked, hc.parts, hc.ready, hc.current, hc.ahead, .inr ⟨?_, ?_⟩,
        hc.work, hc.ended⟩
      · show (strings v.val).length = _
        rw [ev]; simp [et]
      · intro m hm
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
        have := sv x hx
        simp; omega
    have l := r1
    simp only [board, List.length_map] at l
    refine spec_mono (resume_spec W _ fd ⟨?_, ?_, ?_⟩ (fun f hf => ?_) (by simp; omega) (by simp; omega)) fun x h => ?_
    · show (board c).spent.length < _; omega
    · show (board c).counts.started < _; omega
    · show (board c).counts.tried < _; omega
    · have := r2 f hf; omega
    · rw [← ho, ← et, ← ev]; exact h
  · rename_i hb'
    simp only [if_neg (mt hb.mpr hb')]
    exact (spec_ok _).mpr ⟨rfl, same_refl c, hc, rfl⟩

theorem close_of {f f' : coordinator.Live} (e : f'.of = f.of) (b : Board) : b.close (live f') = b.close (live f) := by
  have : (live f').of = (live f).of := congrArg due e
  unfold Board.close; rw [this]

theorem giveUp_of {f f' : coordinator.Live} (e : f'.of = f.of) (b : Board) : b.giveUp (live f') = b.giveUp (live f) := by
  have : (live f').of = (live f).of := congrArg due e
  unfold Board.giveUp; rw [this, close_of e]

theorem take_ahead_spec (W : Words64) (c : Coordinator) (answers : Messages) (i : Usize) (hc : FitCoordinator c)
    (hl : c.closing.val.length < 2 ^ 30) (ht : answers.val.length = T c.group.profile) (hi : i.val < 2 ^ 20)
    (ha : c.ahead_due = true → ∀ a ∈ answers.val, i.val + 768 ≤ a.val.length) :
    Coordinator.take_ahead c answers i ⦃ c' => Becomes c c' ((board c).takeAhead c (strings answers.val) i.val) ∧
      c'.closing.val.length ≤ c.closing.val.length + 1 ⦄ := by
  have big := usize_big
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ahead, due, _, _, _, _, _, _⟩ := c
  unfold Coordinator.take_ahead
  rcases due with _ | _
  · refine (spec_ok _).mpr ⟨⟨same_refl _, hc, ?_⟩, by simp⟩
    rcases ahead with _ | f <;> rfl
  rcases ahead with _ | f
  · exact (spec_ok _).mpr ⟨⟨same_refl _, hc, rfl⟩, by simp⟩
  obtain ⟨hf, z⟩ := hc.ahead f rfl
  refine spec_bind (add_live_spec W _ f answers i hc.group.row hc.limits hf (by omega) ht hi fun a h => by
    rw [z]; simpa [sentBytes, replyBytes] using ha rfl a h) fun ⟨r, f'⟩ ⟨e1, e2, e3⟩ => ?_
  have closes := spec_mono (close_becomes _ f' hc.noAhead (by simp at hl ⊢; omega)) fun d (h : _ ∧ _) => And.intro (close_of e1 _ ▸ h.1) h.2.le
  simp only [Board.takeAhead, board, Option.map_some, Option.filter, if_true] at e3 ⊢
  split at e3
  · rename_i s passes e
    obtain ⟨rfl, rfl, fit⟩ := e3
    rcases passes with _ | _
    · simp only [e]; exact closes
    · simp only [e]
      exact (spec_ok _).mpr ⟨⟨same_refl _, ⟨hc.group, hc.key, hc.limits, hc.roles, hc.approvers, hc.asked, hc.parts, hc.ready, hc.current,
        fun x hx => by cases hx; exact ⟨fit, e2 ▸ z⟩, hc.macs, hc.work, hc.ended⟩, rfl⟩, by simp⟩
  · rename_i why e
    subst e3
    simp only [e]; exact closes

theorem refuse_spec (c : Coordinator) (f : coordinator.Live) (e : Abort) (hc : FitCoordinator c) (hl : c.closing.val.length < 2 ^ 31)
    (hf : f.of.names.val.length ≤ 7) (hd : c.dropped.val.length < 2 ^ 31) :
    Coordinator.refuse c f ⦃ c' => Becomes c c' ((board c).refuse (live f) e).2 ⦄ := by
  have big := usize_big
  unfold Coordinator.refuse Board.refuse
  refine spec_bind (give_up_spec c f hc hf (by omega) hd) fun d ⟨⟨sd, fd, ed⟩, ld⟩ => ?_
  rw [← ed]
  have second : (if d.ahead_due then
      match (core.option.Option.take d.ahead) with
      | (o, o1) => match o with
        | none => ok { d with ahead := o1 }
        | some ahead => Coordinator.close { d with ahead := o1 } ahead
      else ok d : Result Coordinator) ⦃ d' =>
        Becomes d d' (if (board d).due then { board d with ahead := none }.closeIf (board d).ahead else board d) ⦄ := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ahead, due, _, _, _, _, _, _⟩ := d
    rcases due with _ | _
    · exact (spec_ok _).mpr ⟨same_refl _, fd, rfl⟩
    rcases ahead with _ | a
    · exact (spec_ok _).mpr ⟨same_refl _, fd, rfl⟩
    · exact spec_mono (close_becomes _ a fd.noAhead (by simp at ld ⊢; omega)) fun _ h => h.1
  refine spec_bind second fun d' ⟨s', f', e'⟩ => spec_mono (unapprove_spec d') fun x hx => ?_
  obtain ⟨s'', f'', e''⟩ := unapproved_becomes f'
  rw [hx]
  exact ⟨(sd.trans s').trans s'', f'', by rw [e'', e']⟩

/-- What take leaves for round, on a coordinator whose attempt in flight was taken out. -/
structure Took (c : Coordinator) (f : coordinator.Live) (answers : List Bytes)
    (r : core.result.Result (Bool × Option (alloc.vec.Vec U8)) Abort) (c' : Coordinator) (f' : coordinator.Live) : Prop where
  same : Same c c'
  fit : FitCoordinator c'
  sent : f'.sent = f.sent
  closing : c'.closing.val.length ≤ c.closing.val.length + 1
  spare : Spare (board c') ∧ (board c').current = none
  spec : let s := Board.answered c { board c with current := some (live f) } answers
    match r with
    | .Ok (true, _) => FitLive c.group.profile f' ∧ s = Board.goOn c { board c' with current := some (live f') }
    | .Ok (false, some sig) => s = (.ok (.signed (bytes sig.val)), { board c' with mu := none })
    | .Ok (false, none) => s = Board.goOn c (if f.sent.val ≤ c.group.profile.stages.val + 1 then (board c').close (live f') else board c')
    | .Err e => f'.of = f.of ∧ c'.dropped = c.dropped ∧ s = (board c').refuse (live f') e

theorem takeAhead_same (c : Coordinator) (b : Board) (answers i) : (b.takeAhead c answers i).spent = b.spent ∧
    (b.takeAhead c answers i).counts = b.counts ∧ (b.takeAhead c answers i).current = b.current := by
  unfold Board.takeAhead
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl⟩

theorem round_eq (c : Coordinator) (b : Board) (f : Live) (mu : Bytes) (answers : List Bytes) (hm : b.mu = some mu) (h0 : b.current = none) :
    Board.answered c { b with current := some f } answers =
      let p := c.group.profile
      if ¬ Sizes answers (T p) (sentBytes p f.sent + if b.due then 768 else 0) then b.refuse f .Malformed
      else if p.stages.val + 1 < f.sent then
        let b := { b with counts := { b.counts with released := b.counts.released + 1 } }
        match f.finish c.group mu answers with
        | .ok (some sig) => (.ok (.signed sig), { b with mu := none })
        | .ok none => b.goOn c
        | .error e => b.refuse f e
      else
        let b := { b with counts := { b.counts with
          blocks := b.counts.blocks + if 0 < f.sent ∧ f.sent ≤ p.stages.val then 1 else 0,
          nonces := b.counts.nonces + if p.stages.val < f.sent then 1 else 0 } }
        match f.add c.group answers 0 with
        | .ok (f, passes) => let b := b.takeAhead c answers (sentBytes p f.sent)
          (if passes then { b with current := some f } else b.close f).goOn c
        | .error e => b.refuse f e := by
  cases b; cases hm; cases h0; rfl

theorem try_ok {α : Type} (x : α) : core.result.Result.Insts.CoreOpsTry.branch (.Ok x : core.result.Result α Abort) = ok (.Continue x) := rfl
theorem try_err {α : Type} (e : Abort) : core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result α Abort) = ok (.Break (.Err e)) := rfl
theorem residual {α : Type} (e : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α
    (core.convert.FromSame Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem bool_val (b : Bool) : (UScalar.cast_fromBool .U64 b).val = if b then 1 else 0 := by cases b <;> rfl

theorem take_live_spec (W : Words64) (c : Coordinator) (f : coordinator.Live) (mu : Array U8 64#usize) (answers : Messages)
    (hc : FitCoordinator c) (hr : Room (board c)) (hf : FitLive c.group.profile f) (hm : c.mu = some mu) (h0 : c.current = none)
    (hg : c.group.profile.stages.val + 1 < f.sent.val → 1280 ≤ f.g.val.length) :
    Coordinator.take c f mu answers ⦃ r c' f' => Took c f (strings answers.val) r c' f' ⦄ := by
  have big := usize_big
  have hp := hc.group.row
  have hb := hp.block_eq
  have hs := (sentBytes_le hp f.sent.val).2
  obtain ⟨r1, -, r3⟩ := hr
  have hm' : (board c).mu = some (bytes mu.val) := by simp [board, hm]
  have h0' : (board c).current = none := by simp [board, h0]
  have req := round_eq c (board c) (live f) _ (strings answers.val) hm' h0'
  have sp : Spare (board c) := ⟨by omega, by omega, by omega⟩
  simp only [board, List.length_map] at r1 r3
  unfold Coordinator.take
  step with sent_bytes_spec W f.sent hp hc.limits as ⟨first, e1⟩
  simp only [lift, bind_tc_ok]
  step with sent_bytes_spec W 0#usize hp hc.limits as ⟨top, e2⟩
  have e2 : top.val = 768 := by rw [e2]; simp [sentBytes, replyBytes]
  have due : (UScalar.cast_fromBool .Usize c.ahead_due).val = if c.ahead_due then 1 else 0 := by cases c.ahead_due <;> simp
  step as ⟨i2, hi2⟩
  · rw [due, e2]; split <;> scalar_tac
  have e3 : i2.val = if (board c).due then 768 else 0 := by
    rw [hi2, due, e2]; show _ = if c.ahead_due then _ else _; split <;> rfl
  step as ⟨len, e4⟩
  · rw [e1, e3]; split <;> omega
  step with t_spec hp as ⟨t, et⟩
  step as ⟨b, hb'⟩
  rw [et, e4, e1, e3] at hb'
  split
  swap
  · rename_i nb
    refine (spec_ok _).mpr ⟨same_refl c, hc, rfl, by omega, ⟨sp, h0'⟩, ?_⟩
    have := mt hb'.mpr nb
    exact ⟨rfl, rfl, req.trans (if_pos this)⟩
  rename_i yb
  have sz := hb'.mp yb
  have len : ∀ a ∈ answers.val, a.val.length = sentBytes c.group.profile f.sent.val + if (board c).due then 768 else 0 := fun a h => by
    simpa using sz.2 (bytes a.val) (List.mem_map_of_mem h)
  have cnt : answers.val.length = T c.group.profile := by rw [← strings_length]; exact sz.1
  step as ⟨i4, e5⟩
  split
  · rename_i gt
    have gt : c.group.profile.stages.val + 1 < f.sent.val := by scalar_tac
    step as ⟨i5, e6⟩
    have fd : FitCoordinator { c with counts := { c.counts with released := i5 } } :=
      ⟨hc.group, hc.key, hc.limits, hc.roles, hc.approvers, hc.asked, hc.parts, hc.ready, hc.current, hc.ahead, hc.macs, hc.work, hc.ended⟩
    have eb : board { c with counts := { c.counts with released := i5 } } =
        { board c with counts := { (board c).counts with released := (board c).counts.released + 1 } } := by simp [board, e6]
    refine spec_bind (finish_live_spec W _ f mu answers hc.group hc.key hc.limits hf (hg gt) fun a h => ?_) fun r hr => ?_
    · have := len a h
      simp only [sentBytes] at this ⊢
      rw [if_neg (by omega), if_neg (by omega)] at this ⊢
      omega
    have spec : Board.answered c { board c with current := some (live f) } (strings answers.val) =
        match (live f).finish c.group (bytes mu.val) (strings answers.val) with
        | .ok (some sig) => (.ok (.signed sig), { board { c with counts := { c.counts with released := i5 } } with mu := none })
        | .ok none => Board.goOn c (board { c with counts := { c.counts with released := i5 } })
        | .error e => (board { c with counts := { c.counts with released := i5 } }).refuse (live f) e := by
      rw [eb]; exact req.trans ((if_neg (not_not.mpr sz)).trans (if_pos gt))
    rcases r with o | e <;> rcases e' : (live f).finish c.group (bytes mu.val) (strings answers.val) with why | s <;>
      rw [e'] at hr spec <;> simp only [Matches] at hr
    · subst hr
      simp only [try_ok, try_err, residual, bind_tc_ok]
      refine (spec_ok _).mpr ⟨same_refl c, fd, rfl, by simp, ⟨sp, h0'⟩, ?_⟩
      rcases o with _ | sig
      · exact spec.trans (congrArg (Board.goOn c) (if_neg (not_le.mpr gt)).symm)
      · exact spec
    · subst hr
      simp only [try_ok, try_err, residual, bind_tc_ok]
      exact (spec_ok _).mpr ⟨same_refl c, fd, rfl, by simp, ⟨sp, h0'⟩, rfl, rfl, spec⟩
  rename_i le
  have le : f.sent.val ≤ c.group.profile.stages.val + 1 := by scalar_tac
  have flag : (if 0#usize < f.sent then ok (decide (f.sent ≤ c.group.profile.stages)) else ok false : Result Bool) =
      ok (decide (0 < f.sent.val ∧ f.sent.val ≤ c.group.profile.stages.val)) := by
    split <;> rename_i h <;> simp only [UScalar.lt_equiv, UScalar.le_equiv] at h ⊢ <;> simp at h <;> simp [h]
  rw [flag]
  simp only [bind_tc_ok]
  step as ⟨i6, e6⟩
  · rw [bool_val]; split <;> scalar_tac
  step as ⟨i8, e8⟩
  · rw [bool_val]; split <;> scalar_tac
  rw [bool_val] at e6 e8
  have fd : FitCoordinator { c with counts := { c.counts with blocks := i6, nonces := i8 } } :=
    ⟨hc.group, hc.key, hc.limits, hc.roles, hc.approvers, hc.asked, hc.parts, hc.ready, hc.current, hc.ahead, hc.macs, hc.work, hc.ended⟩
  have eb : board { c with counts := { c.counts with blocks := i6, nonces := i8 } } =
      { board c with counts := { (board c).counts with
        blocks := (board c).counts.blocks + if 0 < (live f).sent ∧ (live f).sent ≤ c.group.profile.stages.val then 1 else 0,
        nonces := (board c).counts.nonces + if c.group.profile.stages.val < (live f).sent then 1 else 0 } } := by
    simp [board, e6, e8, live]
    exact ⟨by congr, by congr⟩
  refine spec_bind (add_live_spec W _ f answers 0#usize hp hc.limits hf le cnt (by simp) fun a h => ?_) fun ⟨r, f'⟩ ⟨a1, a2, a3⟩ => ?_
  · rw [len a h]; simp
  have spec : Board.answered c { board c with current := some (live f) } (strings answers.val) =
      match (live f).add c.group (strings answers.val) 0 with
      | .ok (s, passes) =>
        let b := (board { c with counts := { c.counts with blocks := i6, nonces := i8 } }).takeAhead c (strings answers.val)
          (sentBytes c.group.profile s.sent)
        Board.goOn c (if passes then { b with current := some s } else b.close s)
      | .error e => (board { c with counts := { c.counts with blocks := i6, nonces := i8 } }).refuse (live f) e := by
    rw [eb]; exact req.trans ((if_neg (not_not.mpr sz)).trans (if_neg (not_lt.mpr le)))
  change match (live f).add c.group (strings answers.val) 0 with | .ok (s, passes) => _ | .error e => _ at a3
  rcases e' : (live f).add c.group (strings answers.val) 0 with why | ⟨s, passes⟩ <;> rw [e'] at a3 spec
  · cases a3
    refine spec_bind (Pₘ := fun x => x = .Break (.Err why)) ((spec_ok _).mpr rfl) fun _ e => ?_
    subst e
    refine spec_bind (Pₘ := fun x => x = .Err why) (by rw [residual]; exact (spec_ok _).mpr rfl) fun _ e => ?_
    subst e
    refine (spec_ok _).mpr ⟨same_refl c, fd, a2, by simp, ⟨sp, h0'⟩, a1, rfl, ?_⟩
    rw [spec]; simp only [Board.refuse, giveUp_of a1]
  obtain ⟨a3, rfl, fit⟩ := a3
  cases a3
  refine spec_bind (Pₘ := fun x => x = .Continue passes) ((spec_ok _).mpr rfl) fun _ e => ?_
  subst e
  refine spec_bind (take_ahead_spec W _ answers first fd (by simp; omega) cnt (by omega) fun d a h => ?_) fun d ⟨⟨sd, fd', ed⟩, ld⟩ => ?_
  · rw [len a h, e1, if_pos (show (board c).due = true from d)]
  have k := takeAhead_same c (board { c with counts := { c.counts with blocks := i6, nonces := i8 } }) (strings answers.val) first.val
  change board d = Board.takeAhead c _ _ _ at ed
  have e1' : sentBytes c.group.profile (live f').sent = first.val := by rw [e1, ← a2]; rfl
  simp only [e1'] at spec
  rw [← ed] at k spec
  refine (spec_ok _).mpr ⟨sd, fd', a2, ld, ⟨⟨k.1 ▸ sp.1, k.2.1 ▸ sp.2.1, k.2.1 ▸ sp.2.2⟩, k.2.2 ▸ h0'⟩, ?_⟩
  rcases passes with _ | _
  · simp only [if_pos le]; exact spec
  · exact ⟨fit, spec⟩

end Refine.NunatakCores.Proof.Coord
