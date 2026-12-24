import Refine.RimeEarned.Proof.Coordinator.Next
import Refine.RimeEarned.Proof.Admit
/-! # Flagged and Ask -/
noncomputable section
namespace Refine.RimeEarned.Co
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq vi IsMatrix)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group} {T : Type}
variable {y : coordinator.Coordinator} {s : Group} {F : File} {u : coordinator.Session} {t : Desk}

theorem take_flags_spec (u : coordinator.Session) {f} (hu : Plays φ ρ u.attempts.val f) (live : Slice Bool) (hn : live.val.length = ρ.K)
    (b : Slice U8) : coordinator.Session.take_flags u live b ⦃ z => z.2 = { u with attempts := z.2.attempts } ∧
      (z.1 = true ↔ ∃ y ∈ takeBits ρ.K (bytes b.val), ∀ j < ρ.K, y[j]! → live.val[j]!) ∧
      ∃ f', Plays φ ρ z.2.attempts.val f' ∧ (z.1 = true → ∀ j < ρ.K, f' j = if ((takeBits ρ.K (bytes b.val)).getD [])[j]! then f j else none) ⦄ := by
  unfold coordinator.Session.take_flags
  refine spec_bind (take_bits_spec b _) fun r hr => ?_
  rw [slen, hn] at hr
  rcases gives_must hr with ⟨flags, y, rfl, e, rfl⟩ | ⟨_, rfl, e⟩
  swap
  · exact (spec_ok _).2 ⟨rfl, by simp [e], f, hu, by simp⟩
  have lk := (takeBits_length e).1
  simp only [e, Option.mem_def, Option.some.injEq, exists_eq_left', Option.getD_some]
  unfold coordinator.Session.take_flags_loop
  refine index_loop _ (fun k (s : coordinator.Session × Bool) => s.1 = { u with attempts := s.1.attempts } ∧
    (s.2 = true ↔ ∀ j < k, flags.val[j]! → live.val[j]!) ∧ Plays φ ρ s.1.attempts.val fun j => if j < k ∧ ¬ flags.val[j]! then none else f j)
    _ _ _ _ (by simp) ⟨rfl, by simp, by simpa using hu⟩ ?_ ?_
  · rintro j it it' ⟨w, fine⟩ hj e' ⟨i1, i2, i3⟩
    have hj : j.val < ρ.K := by rwa [slen, hn] at hj
    dsimp only at i1 i2 i3
    have more {Q : ℕ → Prop} : (∀ i < j.val + 1, Q i) ↔ (∀ i < j.val, Q i) ∧ Q j.val := Nat.forall_lt_succ_right
    unfold coordinator.Session.take_flags_loop.body
    simp only [e', bind_tc_ok]
    refine spec_bind (slice_index live j (by omega)) fun a ha => ?_
    refine spec_bind (Pₘ := fun c : Bool => c = true ↔ (flags.val[j.val]! = true → live.val[j.val]! = true)) ?_ fun c hc => ?_
    · split <;> rename_i d
      · exact (spec_ok _).2 (by simp [← ha, d])
      · exact spec_bind (vec_index flags j (by omega)) fun k hk => (spec_ok _).2 (by simp [← ha, ← hk, d])
    refine spec_bind (vec_index flags j (by omega)) fun k hk => ?_
    split <;> rename_i d
    · refine (spec_ok _).2 ⟨_, rfl, i1, by rw [more, ← i2, Bool.and_eq_true, hc], i3.congr fun i _ => if_congr ⟨fun z => ⟨by omega, z.2⟩, fun z => ⟨?_, z.2⟩⟩ rfl rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 z.1 with c | rfl
      · exact c
      · exact absurd (hk ▸ d) z.2
    · refine spec_bind (vec_index_mut w.attempts j (by rw [i3.1]; exact hj)) ?_
      rintro ⟨o, back⟩ ⟨-, hb⟩
      refine (spec_ok _).2 ⟨_, rfl, by rw [i1], by rw [more, ← i2, Bool.and_eq_true, hc], ?_⟩
      show Plays _ _ (back none).val _
      rw [hb]
      refine (i3.set hj .none).congr fun i _ => ?_
      by_cases c : i = j.val
      · subst c; rw [Function.update_self, if_pos ⟨by omega, hk ▸ d⟩]
      · rw [Function.update_of_ne c]; exact if_congr ⟨fun z => ⟨by omega, z.2⟩, fun z => ⟨by omega, z.2⟩⟩ rfl rfl
  · rintro it it' ⟨w, fine⟩ e' ⟨i1, i2, i3⟩
    unfold coordinator.Session.take_flags_loop.body
    simp only [e', bind_tc_ok]
    rw [slen, hn] at i2 i3
    exact (spec_ok _).2 ⟨_, rfl, i1, i2, _, i3, fun _ j hj => by by_cases c : flags.val[j]! = true <;> simp [c, hj]⟩


theorem usable_spec (h : IsGroup gx g) (u : coordinator.Session) {f} (hu : Plays φ g.ρ u.attempts.val f) (j : Usize) (hj : j.val < g.ρ.K) :
    coordinator.Session.usable u gx j ⦃ (Option.Rel (fun r y => Same r (picked y.ctilde y.c) ∧ r.length ≤ 320) ·
      ((f j.val).bind fun x => x.pick.filter (Admits g.ρ x.I ·.c))) ⦄ := by
  unfold coordinator.Session.usable
  refine spec_bind (vec_index u.attempts j (hu.1 ▸ hj)) fun o ho => ?_
  have r := ho ▸ hu.2 j.val hj
  generalize f j.val = a at r
  simp only [core.option.Option.as_ref, bind_tc_ok]
  cases r with
  | none => exact try_none rfl ((spec_ok _).2 .none)
  | @some p a r =>
    refine try_some ?_
    have c := r.pick
    simp only [Option.bind_some]
    generalize p.pick = o, a.pick = o' at c
    cases c with
    | none => exact try_none rfl ((spec_ok _).2 .none)
    | @some w z c =>
      have lc : w.ctilde.val.length ≤ 64 := by have := h.row.sizes.shape; rw [← bytes_length, c.ctilde.1, c.ctilde.2]; omega
      refine try_some (spec_bind (put_pick_spec w.ctilde.deref (by simpa using lc) c.fit.1.1 _ (by simp)) fun out ⟨e1, e2⟩ => ?_)
      refine spec_bind (admits_spec h w.fit.spec c.fit.1.2.1 c.fit.1.2.2.2 r.places) fun b hb => ?_
      rw [Option.filter_some]
      split <;> rename_i d
      · rw [if_pos (by simpa using hb.1 d)]
        exact (spec_ok _).2 (.some ⟨by rw [deref_val, c.ctilde.1] at e1; exact e1, by simp at e2 ⊢; omega⟩)
      · rw [if_neg (by simpa using mt hb.2 d)]; exact (spec_ok _).2 .none

theorem flagged_spec (h : IsCoordinator y s F) (hu : IsDesk φ s F u t) (v : Slice (alloc.vec.Vec U8)) :
    coordinator.Session.flagged u y v ⦃ (Gives (IsDesk φ s F) · (t.flagged s (owned v.val))) ⦄ := by
  have ⟨_, _⟩ := h.row.sizes.T
  unfold coordinator.Session.flagged Desk.flagged
  simp only [takes_eq, owned_length]
  refine spec_bind (advance_at h hu .Sign .Ask v.len (st := .sign) (m := v.val.length) rfl (by simp)) ?_
  rintro ⟨r, u'⟩ hr
  simp only [uncurry_apply_pair]
  refine try_bind hr (fun _ => passed_on _) ?_
  rintro _ _ - ⟨⟨st, lv⟩, rfl⟩
  refine bodies_bind hu v lv (fun _ => passed_on _) fun o lo => ?_
  have pl := hu.attempts (rank_ge st (by decide))
  refine spec_bind (playing_spec _) fun live hn => ?_
  replace hn := hn.trans pl.playing
  let P (l : ℕ) : Prop := ∃ y ∈ takeBits s.ρ.K (owned o.val)[l - 1]!, ∀ j < s.ρ.K, y[j]! → (t.attempts j).isSome
  let I (k : ℕ) (z : coordinator.Session × Usize) : Prop := z.1 = { u with stage := .Ask, attempts := z.1.attempts } ∧ z.2.val = least P k ∧
    ∃ f, Plays φ s.ρ z.1.attempts.val f ∧ (z.2.val = 0 → ∀ j < s.ρ.K,
      f j = if ∀ b ∈ (owned o.val).take k, ((takeBits s.ρ.K b).getD [])[j]! then t.attempts j else none)
  refine spec_bind (Pₘ := I s.ρ.T) ?_ ?_
  · unfold coordinator.Session.flagged_loop
    refine index_loop _ I _ _ _ _ (by simp) ⟨rfl, rfl, _, pl, fun _ j _ => by simp⟩ ?_ ?_
    · rintro l it it' ⟨w, f⟩ hl e ⟨i1, i2, f', i3, i4⟩
      have hl : l.val < o.val.length := by simpa using hl
      dsimp only at i1 i2 i3 i4
      unfold coordinator.Session.flagged_loop.body
      simp only [e, bind_tc_ok, lift]
      refine spec_bind (vec_index o l hl) fun c hc => ?_
      have ec : (owned o.val)[l.val]! = bytes c.val := by rw [owned_get _ hl, hc]
      refine spec_bind (take_flags_spec w i3 live.deref (by simp [hn]) c.deref) ?_
      rintro ⟨fine, w'⟩ ⟨j1, j2, f'', j3, j4⟩
      simp only [uncurry_apply_pair]
      dsimp only at j1 j2 j3 j4
      have k1 : w' = { u with stage := .Ask, attempts := w'.attempts } := by rw [j1, i1]
      have k2 : fine = true ↔ P (l.val + 1) := by
        simp only [P, Nat.add_sub_cancel, ec, j2, deref_val]
        refine exists_congr fun y => and_congr_right fun _ => forall₂_congr fun j hj => ?_
        rw [hn, getElem!_pos (List.map _ _) j (by simpa using hj)]; simp
      split <;> rename_i d
      · refine (spec_ok _).2 ⟨_, rfl, k1, least_keep i2 (.inr (k2.1 d)), f'', j3, fun z j hj => ?_⟩
        rw [List.take_succ_eq_append_getElem (by rwa [owned_length]), j4 d j hj, ← getElem!_pos (owned o.val) _ (by rwa [owned_length]),
          ec, deref_val, i4 z j hj]
        simp only [List.forall_mem_append, List.forall_mem_singleton]
        split_ifs <;> first | rfl | tauto
      split <;> rename_i d'
      · refine note_spec l (by omega) i2 d' (fun z => d (k2.2 z)) (fun f => cont (it', w', f)) fun f hf => ⟨_, rfl, k1, hf, f'', j3, fun z => ?_⟩
        exact absurd (k2.2 (least_eq_zero.1 (hf ▸ z) _ (by omega) le_rfl)) d
      · exact (spec_ok _).2 ⟨_, rfl, k1, least_keep i2 (.inl d'), f'', j3, fun z => absurd (zero_of z) d'⟩
    · rintro it it' z e hI
      unfold coordinator.Session.flagged_loop.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [lo] using hI⟩
  rintro ⟨w, f⟩ ⟨i1, i2, f', i3, i4⟩
  simp only [uncurry_apply_pair]
  dsimp only at i1 i2 i3 i4
  refine fits_bind _ (by rw [i1]; exact hu.party) f i2 (fun _ => passed_on _) fun all _ => (spec_ok _).2 ?_
  rw [List.take_of_length_le (by rw [owned_length, lo])] at i4
  have rd := hu.rounds.2
  simp only [st, Stage.rank] at rd
  rw [i1]
  exact next hu (rank_ge st (by decide)) (st := .ask) ⟨rfl, by decide⟩ ⟨hu.rounds.1, by simp only [Stage.rank]; omega⟩ hu.asks hu.echoes hu.vw
    ⟨hu.high.1, fun _ => hu.high.2 (rank_ge st (by decide))⟩ (i3.congr (i4 all)) hu.ctx hu.msg hu.asked (idle hu (by simp [Stage.Asking]))

theorem waits_spec (C : Laws φ) (rq : Slice (alloc.vec.Vec U8)) (h : ∀ b ∈ owned rq.val, b.length ≤ 2 ^ 31) :
    coordinator.waits rq ⦃ e => e.val.map (bytes ·.val) = (owned rq.val).map (wait φ) ⦄ := by
  unfold coordinator.waits coordinator.waits_loop
  refine index_loop _ (fun k (e : alloc.vec.Vec (Array U8 16#usize)) => e.val.map (bytes ·.val) = ((owned rq.val).take k).map (wait φ))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro l it it' e hi ei he
    have hi : l.val < rq.val.length := by simpa using hi
    have le : e.val.length = l.val := by have := congrArg List.length he; simp [owned_length] at this; omega
    have := rq.property
    unfold coordinator.waits_loop.body
    simp only [ei, bind_tc_ok]
    refine spec_bind (slice_index rq l hi) fun c hc => ?_
    have ec : (owned rq.val)[l.val]! = bytes c.val := by rw [owned_get _ hi, hc]
    have lc := h _ (Basics.get_mem (j := l.val) (by rwa [owned_length]))
    rw [ec, bytes_length] at lc
    refine spec_bind (wait_spec C c.deref (by simpa using lc)) fun a ha => ?_
    refine spec_bind (alloc.vec.Vec.push_spec e a (by omega)) fun e' he' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [he', List.map_append, he, map_take _ _ (by rwa [owned_length]), ec, List.map_singleton, ha, deref_val]
  · intro it it' e ei he
    unfold coordinator.waits_loop.body
    simp only [ei, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [owned_length])] at he⟩

theorem ask_spec (C : Laws φ) (h : IsCoordinator y s F) (hu : IsDesk φ s F u t) :
    coordinator.Session.ask u y ⦃ (Option.Rel (Asks (IsDesk φ s F)) · (t.ask φ s)) ⦄ := by
  have big := usize_big; have sz := h.row.sizes; have ⟨_, _⟩ := sz.T; have ⟨_, _⟩ := sz.K
  have rv : params.RESPONSES.val = 4 := by simp [params.RESPONSES]
  have ⟨k1, k2⟩ := hu.asks
  unfold coordinator.Session.ask Desk.ask
  refine spec_bind (advance_at h hu .Ask .Respond _ (st := .ask) rfl h.row.t) ?_
  rintro ⟨r, u'⟩ hr
  simp only [uncurry_apply_pair]
  by_cases st : t.stage = .ask
  swap
  · rw [need_neg fun z => st z.1] at hr
    rw [if_pos (.inl st)]
    cases r with
    | Ok _ => exact hr.elim
    | Err e => simp only [core.result.Result.ok, bind_tc_ok]; exact try_none rfl ((spec_ok _).2 .none)
  rw [need_pos ⟨st, rfl⟩] at hr
  obtain ⟨_⟩ | _ := r
  swap; · exact hr.elim
  obtain ⟨-, rfl⟩ := hr
  simp only [core.result.Result.ok, bind_tc_ok]
  refine try_some ?_
  have pl := hu.attempts (rank_ge st (by decide))
  have la : u.attempts.len.val = s.ρ.K := by simpa using pl.1
  let U (j : ℕ) : Option Challenge := (t.attempts j).bind fun x => x.pick.filter (Admits s.ρ x.I ·.c)
  let I (j : Usize) (o : Option (alloc.vec.Vec U8)) : Prop := j.val ≤ s.ρ.K ∧ (o = none ∧ (∀ i < j.val, U i = none) ∨
    ∃ b z, o = some b ∧ t.asks < 4 ∧ 1 ≤ j.val ∧ (∀ i < j.val - 1, U i = none) ∧ U (j.val - 1) = some z ∧ Same b (picked z.ctilde z.c) ∧
      b.length ≤ 320)
  refine spec_bind (Pₘ := fun r => ∃ j o, r = (u.fd, coordinator.Stage.Respond, u.set, u.signers, u.seed, u.rounds, u.echoes, u.commits, u.list,
    u.vw, u.sums, u.low_seeds, u.high_seeds, u.attempts, u.ctx, u.msg, u.asks, u.last, u.waits, u.given, j, o) ∧ I j o ∧
      (o = none → 4 ≤ t.asks ∨ j.val = s.ρ.K)) ?_ ?_
  · unfold coordinator.Session.ask_loop
    refine loop.spec_decr_nat (fun z : Usize × Option (alloc.vec.Vec U8) => s.ρ.K - z.1.val) (fun z => I z.1 z.2) _ _ _ ?_
      ⟨by simp, .inl ⟨rfl, by simp⟩⟩
    rintro ⟨j, o⟩ hI
    unfold coordinator.Session.ask_loop.body
    dsimp only at hI ⊢
    split <;> rename_i c'
    swap; · exact (spec_ok _).2 ⟨j, o, rfl, hI, fun _ => .inl (by rw [← k1, ← rv]; exact not_lt.1 c')⟩
    have c' : t.asks < 4 := by rw [← k1, ← rv]; exact c'
    split <;> rename_i c
    swap; · exact (spec_ok _).2 ⟨j, o, rfl, hI, fun _ => .inr (le_antisymm hI.1 (la ▸ not_lt.1 c))⟩
    have c : j.val < s.ρ.K := la ▸ c
    obtain ⟨i1, ⟨rfl, i2⟩ | i2⟩ := hI
    swap
    · obtain ⟨b, z, rfl, -⟩ := id i2
      exact (spec_ok _).2 ⟨j, _, rfl, ⟨i1, .inr i2⟩, fun e => by cases e⟩
    refine spec_bind (usable_spec h.group _ (by exact pl) j c) fun o ho => ?_
    refine spec_bind (Usize.add_spec (x := j) (y := 1#usize) (by simp; omega)) fun j' hj' => (spec_ok _).2 ?_
    have hj' : j'.val = j.val + 1 := by simpa using hj'
    refine ⟨⟨by show j'.val ≤ _; omega, ?_⟩, by show _ - j'.val < _ - j.val; omega⟩
    change Option.Rel _ o (U j.val) at ho
    generalize e : U j.val = z at ho
    cases ho with
    | none => exact .inl ⟨rfl, fun i hi => by rcases Nat.lt_succ_iff_lt_or_eq.1 (hj' ▸ hi) with d | rfl; exacts [i2 i d, e]⟩
    | some d => exact .inr ⟨_, _, rfl, c', by show 1 ≤ j'.val; omega, by show ∀ i < j'.val - 1, _; rwa [hj'], by rw [← e, hj']; rfl, d⟩
  rintro _ ⟨j, o, rfl, ⟨j1, j2⟩, j3⟩
  simp only [uncurry_apply_pair]
  change _ ⦃ (Option.Rel _ · (if t.stage ≠ .ask ∨ 4 ≤ t.asks then none else
    ((List.range s.ρ.K).find? (U · |>.isSome)).bind fun j => (U j).bind fun z =>
      let r := Desk.send φ s { t with stage := .respond, asked := j, asks := t.asks + 1 } 6 (fun _ => le 2 j) (picked z.ctilde z.c)
      some ({ r.1 with last := r.2, waits := r.2.map (wait φ), given := List.replicate s.ρ.T [] }, r.2))) ⦄
  obtain ⟨rfl, j2⟩ | ⟨b, z, rfl, b0, b1, b2, b3, b4, b5⟩ := j2
  · refine try_none rfl ((spec_ok _).2 ?_)
    rcases j3 rfl with d | d
    · rw [if_pos (.inr d)]; exact .none
    · rw [List.find?_eq_none.2 fun i hi => by simp [j2 i (by rw [d]; simpa using hi)]]
      split <;> exact .none
  rw [if_neg (by rw [st]; simp; omega), List.find?_range_eq_some.2 ⟨by rw [b3]; rfl, List.mem_range.2 (show j.val - 1 < _ by omega),
    fun i hi => by simp [b2 i hi]⟩, Option.bind_some, b3, Option.bind_some]
  refine try_some (spec_bind (Usize.sub_spec (x := j) (y := 1#usize) (by simpa using b1)) fun a ⟨ha, _⟩ => ?_)
  replace ha : a.val = j.val - 1 := by simpa using ha
  rw [← ha]
  refine spec_bind (Usize.add_spec (x := u.asks) (y := 1#usize) (by simp; omega)) fun n hn => ?_
  replace hn : n.val = t.asks + 1 := by simpa [k1] using hn
  simp only [lift, bind_tc_ok]
  have : (UScalar.cast .U16 a).val = a.val := by scalar_tac
  have rd := hu.rounds.2
  simp only [st, Stage.rank] at rd
  refine spec_bind (requests_spec C (t := t) ‹_› (by exact hu.count) (by exact hu.seed) (by exact ⟨hu.rounds.1, hu.few sz⟩) _
    step_vals.2.2.2.2.2 _ h.gid (fun _ => by exact ⟨hu.list.1, hu.listed (rank_ge st (by decide))⟩) _ (by simp) (picked z.ctilde z.c)) ?_
  rintro ⟨rq, _⟩ ⟨r1, ⟨r0, r2⟩, i, hi, rfl⟩
  rw [to_slice_val, u16_to_le, this] at r1
  have r2 (b) (hb : b ∈ owned rq.deref.val) : b.length = 75 := by simpa using r2 b (by simpa using hb)
  simp only [uncurry_apply_pair]
  refine spec_bind (expect_spec C _ rq.deref b.deref fun c hc => by have : b.val.length ≤ 320 := b5; rw [r2 c hc, deref_val]; omega) ?_
  rintro _ ⟨e, rfl, he⟩
  rw [deref_val, deref_val, b4, r1] at he
  refine spec_bind (waits_spec C rq.deref fun c hc => by rw [r2 c hc]; omega) fun w hw => ?_
  rw [deref_val, r1] at hw
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (vec_clone _)) fun gi ⟨hg, _⟩ => ?_
  rw [Basics.vec_clone' _ vec_clone, bind_tc_ok]
  refine (spec_ok _).2 (.some ⟨next hu (rank_ge st (by decide)) (st := .respond) (J := a.val) (n := t.rounds + 1) (A := t.asks + 1)
    ⟨rfl, by decide⟩ ⟨hi, by simp only [Stage.rank]; omega⟩ ⟨hn, by omega⟩ ⟨he, by simp [Desk.send]⟩ hu.vw
    ⟨hu.high.1, fun _ => hu.high.2 (rank_ge st (by decide))⟩ pl hu.ctx hu.msg ⟨rfl, by omega⟩
    ⟨r1, hw, by simp [hg, owned, r0, bytes], fun _ => by simp [send_length]⟩, r1⟩)
end Refine.RimeEarned.Co
