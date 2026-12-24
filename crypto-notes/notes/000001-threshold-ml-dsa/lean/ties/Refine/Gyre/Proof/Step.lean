import Gyre.Party.Proof.Lists
import Refine.Gyre.Proof.Handle
import Refine.Gyre.Proof.Calls
/-! # A whole delivery, and the claim on members -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common gyre Rust
open _root_.Gyre
variable [gyre.Ext] {O : Party.Oracles}
abbrev LoopState := member.Member × core.result.Result (alloc.vec.Vec U8) message.Abort × Usize
abbrev LoopOut := member.Member × core.result.Result (alloc.vec.Vec U8) message.Abort
set_option maxHeartbeats 1600000 in
theorem deliver_loop_spec (hW : Words64) (hA : Answers O) (S : Singles O) (me : Option task.Identity) (d : Slice U8)
    (x₁ : member.Member) (keyed : Bool) (hk : keyed = false → me = none) (F : Except Party.Abort Bytes × Party.Member)
    (self : member.Member) (res : core.result.Result (alloc.vec.Vec U8) message.Abort) (at' : Usize) (y' : Party.Member)
    (hat : at'.val ≤ d.val.length) (hI : Inv O keyed self y') (hh : self.hedge = x₁.hedge)
    (hF : y'.frames O H E Ends (me.map (caller x₁)) (d.val.length - at'.val) (outcome (bytes ·.val) res)
      ((bytes d.val).drop at'.val) = F) :
    member.Member.deliver_loop self me d res at' ⦃ p => outcome (bytes ·.val) p.2 = F.1 ∧ Inv O keyed p.1 F.2 ∧ p.1.hedge = x₁.hedge ⦄ := by
  unfold member.Member.deliver_loop
  refine loop.spec_decr_nat (fun s => d.val.length - s.2.2.val)
    (fun s => ∃ y', s.2.2.val ≤ d.val.length ∧ Inv O keyed s.1 y' ∧ s.1.hedge = x₁.hedge ∧
      y'.frames O H E Ends (me.map (caller x₁)) (d.val.length - s.2.2.val) (outcome (bytes ·.val) s.2.1) ((bytes d.val).drop s.2.2.val) = F)
    _ _ _ ?_ ⟨y', hat, hI, hh, hF⟩
  clear hat hI hh hF self res at' y'
  rintro ⟨self, res, at'⟩ ⟨y', hat, hI, hh, hF⟩
  dsimp only at hat hI hh hF
  unfold member.Member.deliver_loop.body
  dsimp only
  by_cases hc : at'.val < d.val.length
  swap
  · -- the end of the delivery
    rw [if_neg (by scalar_tac)]
    have : at'.val = d.val.length := by omega
    rw [this, Nat.sub_self, List.drop_of_length_le (by simp)] at hF
    rw [← hF]
    simp only [spec_ok, Party.Member.frames]
    exact ⟨trivial, hI, hh⟩
  rw [if_pos (by scalar_tac)]
  have hlt := hc
  step with frame_spec d at' hlt as ⟨num, len, hfr1, hfr2, hfr3⟩
  obtain ⟨a, t, hrem⟩ : ∃ a t, (bytes d.val).drop at'.val = a :: t :=
    List.exists_cons_of_ne_nil (by simp [List.drop_eq_nil_iff]; omega)
  obtain ⟨n, hn⟩ : ∃ n, d.val.length - at'.val = n + 1 := ⟨d.val.length - at'.val - 1, by omega⟩
  rw [hrem] at hfr1 hfr2 hfr3
  rw [hrem, hn] at hF
  simp only [Party.Member.frames] at hF
  have hL' : (a :: t).length = d.val.length - at'.val := by rw [← hrem, List.length_drop, bytes_length]
  have hcont : ∀ (s : member.Member) (r : core.result.Result (alloc.vec.Vec U8) message.Abort) (y'' : Party.Member),
      Inv O keyed s y'' → s.hedge = x₁.hedge → (outcome (bytes ·.val) r, y'') = F →
      (ok (ControlFlow.cont ((s, r, Slice.len d) : LoopState)) : Result (ControlFlow LoopState LoopOut)) ⦃ r' => match r' with
        | .done (y : LoopOut) => outcome (bytes ·.val) y.2 = F.1 ∧ Inv O keyed y.1 F.2 ∧ y.1.hedge = x₁.hedge
        | .cont (x' : LoopState) => (∃ y', x'.2.2.val ≤ d.val.length ∧ Inv O keyed x'.1 y' ∧ x'.1.hedge = x₁.hedge ∧
            y'.frames O H E Ends (me.map (caller x₁)) (d.val.length - x'.2.2.val) (outcome (bytes ·.val) x'.2.1)
              ((bytes d.val).drop x'.2.2.val) = F) ∧ d.val.length - x'.2.2.val < d.val.length - at'.val ⦄ := by
    intro s r y'' hs hsh hsF
    simp only [spec_ok]
    refine ⟨⟨y'', by simp, hs, hsh, ?_⟩, by simp; omega⟩
    simp only [Slice.len_val, Nat.sub_self, List.drop_of_length_le (show (bytes d.val).length ≤ d.val.length by simp)]
    rw [← hsF]; simp [Party.Member.frames]
  by_cases hbad : (a :: t).length < 9 ∨ Party.number (Party.cut (a :: t) 4 4) = 0 ∨
      (a :: t).length < 8 + Party.number (Party.cut (a :: t) 4 4)
  · rw [if_pos hbad] at hF
    have hl0 : len.val = 0 := by
      by_cases h9 : (a :: t).length < 9
      · exact hfr1 h9
      by_cases h8 : (a :: t).length < 8 + Party.number (Party.cut (a :: t) 4 4)
      · exact hfr2 (by omega) h8
      · rw [(hfr3 (by omega) (by omega)).2]; omega
    rw [if_neg (by scalar_tac), if_pos (by scalar_tac)]
    exact spec_mono (hcont self (.Err .Malformed) y' hI hh (by rw [← hF]; rfl)) fun r h => by cases r <;> exact h
  rw [if_neg hbad] at hF
  simp only [not_or, not_lt] at hbad
  obtain ⟨h9, hN0, h8⟩ := hbad
  obtain ⟨hnum, hlen⟩ := hfr3 h9 h8
  have hN32 := number_cut4 (a :: t)
  set N := Party.number (Party.cut (a :: t) 4 4) with hNdef
  set M := Party.number (List.take 4 (a :: t)) with hMdef
  have hseen : self.seen.val = y'.seen := hI.1.seen
  have hnext : ∀ (s : member.Member) (r : core.result.Result (alloc.vec.Vec U8) message.Abort) (y'' : Party.Member) (at1 : Usize),
      at1.val = at'.val + (8 + N) → Inv O keyed s y'' → s.hedge = x₁.hedge →
      y''.frames O H E Ends (me.map (caller x₁)) n (outcome (bytes ·.val) r) ((a :: t).drop (8 + N)) = F →
      (∃ y', at1.val ≤ d.val.length ∧ Inv O keyed s y' ∧ s.hedge = x₁.hedge ∧
        y'.frames O H E Ends (me.map (caller x₁)) (d.val.length - at1.val) (outcome (bytes ·.val) r)
          ((bytes d.val).drop at1.val) = F) ∧ d.val.length - at1.val < d.val.length - at'.val := by
    intro s r y'' at1 e hs hsh hsF
    refine ⟨⟨y'', by omega, hs, hsh, ?_⟩, by omega⟩
    rw [← hsF, e, ← List.drop_drop, hrem]
    exact frames_fuel O _ _ _ _ _ _ (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
  rw [if_pos (by scalar_tac)]
  by_cases hmax : M = 2 ^ 32 - 1
  · rw [if_pos hmax] at hF
    rw [if_pos (by apply UScalar.eq_of_val_eq; rw [hnum, hmax, max_u32_val])]
    step*
    refine spec_bind (S.attest hW hA keyed self y' me s hI (by scalar_tac)) fun r hr => ?_
    refine spec_mono (hcont self r y' hI hh ?_) fun r h => by cases r <;> exact h
    rw [← hF, hr, caller_eq hh]
    congr 2
    rw [s_post, i1_post, i3_post, i2_post, ← hrem, ← hlen, bytes_slice]
  rw [if_neg hmax] at hF
  rw [if_neg (by intro e; apply hmax; rw [← hnum, e, max_u32_val]), if_neg (by scalar_tac)]
  by_cases hbig : y'.seen < M ∨ M = 2 ^ 32 - 2
  · rw [if_pos hbig] at hF
    by_cases hgt : y'.seen < M
    · rw [if_pos (by scalar_tac)]
      exact spec_mono (hcont self (.Err .Malformed) y' hI hh (by rw [← hF]; rfl)) fun r h => by cases r <;> exact h
    · rw [if_neg (by scalar_tac)]
      refine spec_bind max_sub_one fun i1 hi1 => ?_
      rw [if_pos (by apply UScalar.eq_of_val_eq; scalar_tac)]
      exact spec_mono (hcont self (.Err .Malformed) y' hI hh (by rw [← hF]; rfl)) fun r h => by cases r <;> exact h
  rw [if_neg hbig] at hF
  simp only [not_or, not_lt] at hbig
  rw [if_neg (by scalar_tac)]
  refine spec_bind max_sub_one fun i1 hi1 => ?_
  rw [if_neg (by intro e; have := congrArg UScalar.val e; scalar_tac)]
  by_cases hold : M < y'.seen
  · rw [if_pos hold] at hF
    rw [if_pos (by scalar_tac)]
    step as ⟨i2, hi2⟩
    step as ⟨at1, hat1⟩
    exact hnext self res y' at1 (by scalar_tac) hI hh hF
  rw [if_neg hold] at hF
  rw [if_neg (by scalar_tac)]
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  step as ⟨i8, hi8⟩
  step as ⟨i9, hi9⟩
  step as ⟨s, hs, hsl⟩
  have hdl : d.len.val = d.val.length := by simp
  have hlast : decide (i3 = d.len) = decide ((a :: t).length = 8 + N) :=
    decide_eq_decide.2 ⟨fun e => by have := congrArg UScalar.val e; omega, fun e => UScalar.eq_of_val_eq (by omega)⟩
  have hkind : i6.val = (List.headD (Party.cut (a :: t) 8 N) 0).val := by
    rw [← hrem, head_cut d.val at'.val N (by omega) (by omega), hi6]; simp only [hi5]
  have hbody : bytes s.val = (Party.cut (a :: t) 8 N).tail := by
    rw [hs, hi7, hi9, hi8, hlen, ← hrem, bytes_slice9]
  have hI' : Inv O keyed { self with last := decide (i3 = d.len) } { y' with last := decide (i3 = d.len) } :=
    inv_update hI self.seen _ y'.seen hseen
  step with handle_spec hW hA S me i6 s hI' hk (by scalar_tac) as ⟨r1, self1, hG⟩
  rw [caller_eq (x := x₁) (x' := { self with last := decide (i3 = d.len) }) hh, hkind, hbody, hlast] at hG
  generalize Party.Member.handle O H E Ends _ (me.map (caller x₁)) _ _ = q at hG hF
  rcases r1 with b | e <;> rcases q with e' | ⟨reply, y2⟩ <;> simp only [Gives] at hG
  · obtain ⟨hs1, hh1, hb, hI2⟩ := hG
    have hs1' : self1.seen.val = y'.seen := by rw [hs1]; exact hseen
    have hM := number_take4 (a :: t)
    simp only [core.result.Result.is_ok, bind_tc_ok, if_true]
    step as ⟨i10, hi10⟩
    step as ⟨i11, hi11⟩
    step as ⟨at1, hat1⟩
    have hI3 := inv_update hI2 i10 self1.last (y2.seen + 1) (by rw [hi10, hI2.1.seen])
    refine hnext _ _ { y2 with seen := y2.seen + 1, last := self1.last } at1 (by scalar_tac) hI3 (hh1.trans hh) ?_
    rw [← hF, hI2.1.last]
    exact congrArg (fun z => Party.Member.frames O H E Ends _ n _ (.ok z) _) hb
  · obtain ⟨he, -, hh1, hI2⟩ := hG
    simp only [core.result.Result.is_ok, bind_tc_ok, Bool.false_eq_true, if_false]
    exact spec_mono (hcont self1 (.Err e) _ hI2 (hh1.trans hh) (by rw [← hF, ← he]; rfl)) fun r h => by cases r <;> exact h

theorem deliver_spec (hW : Words64) (hA : Answers O) (S : Singles O) {keyed : Bool} {x : member.Member} {y : Party.Member}
    (me : Option task.Identity) (b : Slice U8) (hI : Inv O keyed x y) (hk : keyed = false → me = none) :
    member.Member.deliver x me b ⦃ r x' => outcome (bytes ·.val) r = (y.step O H E Ends (me.map (identity · [])) (bytes b.val)).1 ∧
      Inv O keyed x' (y.step O H E Ends (me.map (identity · [])) (bytes b.val)).2 ⦄ := by
  unfold member.Member.deliver
  step as ⟨i, hi⟩
  have hi' : i.val = (y.calls + 1) % 2 ^ 64 := by rw [hi, ← hI.1.calls]; simp [U64.size, U64.numBits]
  refine spec_bind (hA.hedge x.hedge_seed i) fun a ha => ?_
  rw [hI.1.hedge, hi'] at ha
  have hI1 : Inv O keyed { x with calls := i, hedge := a } { y with calls := (y.calls + 1) % 2 ^ 64 } :=
    ⟨{ hI.1 with calls := hi' }, by
      have := phase_congr x.seen x.last y.seen i a x.approved x.stored x.certificate ((y.calls + 1) % 2 ^ 64) y.approved y.stored hI.2
      rw [hI.1.last] at this ⊢; exact this⟩
  have hme : (me.map (identity · [])).map (fun id => { id with fresh := O.hedge y.hedge ((y.calls + 1) % 2 ^ 64) }) =
      me.map (caller { x with calls := i, hedge := a }) := by
    cases me <;> simp [caller, identity, ha]
  have first : ∀ e : Bool, (e = true ↔ b.val = []) → (if e then (do
        let v ← member.Member.count { x with calls := i, hedge := a } message.SEEN
        ok (core.result.Result.Ok v)) else ok (core.result.Result.Err message.Abort.OutOfTurn) :
        Result (core.result.Result (alloc.vec.Vec U8) message.Abort)) ⦃ r => outcome (bytes ·.val) r =
        if bytes b.val = [] then pure (9 :: Party.word y.seen) else throw .outOfTurn ⦄ := by
    intro e he
    by_cases hb : b.val = []
    · rw [if_pos (he.2 hb), if_pos (by simp [hb])]
      refine spec_bind (S.count _ _) fun v hv => (spec_ok _).2 ?_
      rw [outcome, hv, ← hI.1.seen]; unfold message.SEEN; rfl
    · rw [if_neg (fun h => hb (he.1 h)), if_neg (by simpa [bytes] using hb)]
      exact (spec_ok _).2 rfl
  have hempty : core.slice.Slice.is_empty b ⦃ e => e = true ↔ b.val = [] ⦄ := by
    simp [core.slice.Slice.is_empty, List.length_eq_zero_iff]
  refine spec_bind hempty fun e he => spec_bind (first e he) fun r0 h0 => ?_
  step with deliver_loop_spec hW hA S me b _ keyed hk _ _ r0 0#usize _ (by simp) hI1 rfl rfl as ⟨x1, r1, h1, h2, h3⟩
  simp only [Party.Member.step, hme, bytes_length]
  rw [h0] at h1 h2
  simp only [show (0#usize).val = 0 from rfl, Nat.sub_zero, List.drop_zero] at h1 h2
  generalize Party.Member.frames O H E Ends _ _ _ _ _ = F at h1 h2 ⊢
  obtain ⟨F1, F2⟩ := F
  dsimp only at h1 h2
  subst h1
  have lack : member.Member.count x1 message.LACK ⦃ v => bytes v.val = 13 :: Party.word F2.seen ⦄ :=
    spec_mono (S.count _ _) fun v hv => by rw [hv, ← h2.1.seen]; unfold message.LACK; rfl
  rcases r1 with v | (_ | _ | _ | _)
  · exact (spec_ok _).2 ⟨rfl, h2⟩
  · exact (spec_ok _).2 ⟨rfl, h2⟩
  · exact (spec_ok _).2 ⟨rfl, h2⟩
  · exact spec_bind lack fun v hv => (spec_ok _).2 ⟨congrArg Except.ok hv, h2⟩
  · exact spec_bind lack fun v hv => (spec_ok _).2 ⟨congrArg Except.ok hv, h2⟩
theorem lists_spec {keyed : Bool} {x : member.Member} {y : Party.Member} (me : Option task.Identity) (hI : Inv O keyed x y) :
    member.Member.lists x me ⦃ r => r = true ↔ ∀ id ∈ me.map (identity · []), y.Lists id ⦄ := by
  unfold member.Member.lists
  cases me with
  | none => exact (spec_ok _).2 (iff_of_true rfl nofun)
  | some id =>
    have ht := hI.1.task
    obtain ⟨em, hm⟩ := hI.1.me
    have hi : 1 ≤ y.me ∧ y.me ≤ x.task.committee.keys.val.length := by
      rw [ht.who] at hm; simp [Party.Committee.all, Party.upTo, committee, strings] at hm; omega
    dsimp only
    step as ⟨j, ej⟩
    have ej' : j.val = y.me := by rw [ej, ← em]; simp
    step as ⟨k, ek⟩; step as ⟨vk, evk⟩
    have e2 : y.task.who.keys.getD (y.me - 1) [] = bytes vk.val := by
      rw [ht.who, evk, show y.me - 1 = k.val by omega]; exact strings_getD _ (by omega)
    rw [vec_eq]
    refine (spec_ok _).2 ?_
    simp only [decide_eq_true_eq, Option.map_some, Option.mem_def, Option.some.injEq, forall_eq', Party.Member.Lists, e2, identity, bytes_inj]
theorem step_spec (hW : Words64) (hA : Answers O) (S : Singles O) {keyed : Bool} {x : member.Member} {y : Party.Member}
    (me : Option task.Identity) (b : Slice U8) (hI : Inv O keyed x y) (hk : keyed = false → me = none) :
    member.Member.step x me b ⦃ r x' => outcome (bytes ·.val) r = (y.stepOwn O H E Ends (me.map (identity · [])) (bytes b.val)).1 ∧
      Inv O keyed x' (y.stepOwn O H E Ends (me.map (identity · [])) (bytes b.val)).2 ⦄ := by
  unfold member.Member.step
  refine spec_bind (lists_spec me hI) fun c hc => ?_
  split <;> rename_i q
  · rw [Party.stepOwn_eq (hc.1 q)]
    exact deliver_spec hW hA S me b hI hk
  · rw [Party.Member.stepOwn, if_neg fun z => q (hc.2 z)]
    exact (spec_ok _).2 ⟨rfl, hI⟩
theorem request_is (hW : Words64) (context m : Slice U8) (hm : m.val.length < 2 ^ 62) : online.request context m ⦃ r =>
    r.map (bytes ·.val) = (if context.val.length ≤ 255 then some (Party.formatted (bytes context.val) (bytes m.val)) else none) ⦄ :=
  spec_mono (online_request_spec context m (by have := links_max hW; omega)) fun r hr => by simpa [Party.formatted] using hr
theorem record_spec (hA : Answers O) {keyed : Bool} {x : member.Member} {y : Party.Member} (hI : Inv O keyed x y) :
    task.Committee.name x.task.committee ⦃ r => bytes r.val = y.task.who.name O ⦄ :=
  hI.1.task.who ▸ committee_name_spec _ (Keyed.of_valid (hI.1.task.who ▸ hI.1.valid.1)) hA
theorem approve_spec (hW : Words64) (hA : Answers O) {keyed : Bool} {x : member.Member} {y : Party.Member} (record) (context m : Slice U8)
    (hI : Inv O keyed x y) (hm : m.val.length < 2 ^ 62) : online.Member.approve x record context m ⦃ ok x' =>
      (bytes record.val = y.task.who.name O → (ok = true ↔ context.val.length ≤ 255) ∧ Inv O keyed x' (y.approve O (bytes context.val) (bytes m.val))) ∧
      (bytes record.val ≠ y.task.who.name O → ok = false ∧ x' = x) ⦄ := by
  unfold online.Member.approve
  refine spec_bind (record_spec hA hI) fun nm en => ?_
  rw [array_ne, bind_tc_ok]
  split <;> rename_i q
  · exact (spec_ok _).2 ⟨fun e => absurd (array_bytes.1 (e.trans en.symm)) (of_decide_eq_true q), fun _ => ⟨rfl, rfl⟩⟩
  refine spec_mono (P₀ := fun r : Bool × member.Member => (r.1 = true ↔ context.val.length ≤ 255) ∧
    Inv O keyed r.2 (y.approve O (bytes context.val) (bytes m.val))) ?_
    fun _ h => ⟨fun _ => h, fun e => absurd (not_not.1 (mt decide_eq_true q) ▸ en) e⟩
  have keep (o : Option (Array U8 64#usize)) (o') (h : named o = o') : Inv O keyed { x with approved := o } { y with approved := o' } :=
    ⟨{ hI.1 with approved := h }, by
      have := phase_congr x.seen x.last y.seen x.calls x.hedge o x.stored x.certificate y.calls o' y.stored hI.2
      rw [hI.1.last] at this ⊢; exact this⟩
  refine spec_bind (request_is hW context m hm) fun o ho => ?_
  unfold Party.Member.approve
  by_cases hc : context.val.length ≤ 255
  · rw [if_pos hc] at ho
    obtain ⟨v, rfl, hv⟩ := Option.map_eq_some_iff.1 ho
    simp only [bind_assoc_eq, bind_tc_ok]
    refine spec_bind (hA.digest _ _) fun a ha => (spec_ok _).2 ⟨by simp [hc], keep _ _ ?_⟩
    rw [if_pos (by simpa using hc), named, Option.map_some, ha]
    have e : message.OF_REQUEST.val = 20 := by unfold message.OF_REQUEST; rfl
    rw [e, show (alloc.vec.Vec.deref v).val = v.val by simp [alloc.vec.Vec.deref], hv, Party.formatted]
  · rw [if_neg hc] at ho
    obtain rfl := Option.map_eq_none_iff.1 ho
    simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨by simp [hc], keep _ _ (by rw [if_neg (by simpa using hc)]; rfl)⟩
theorem take_spec {keyed : Bool} {x : member.Member} {y : Party.Member} (share : Option task.Share) (held : Option Party.Share)
    (hI : Inv O keyed x y) (hh : Option.Rel ShareIs share held) : online.Member.take_share x (heldAs share) ⦃ r x' =>
      Option.Rel (fun a b => ShareIs a.1 b.1 ∧ bytes a.2.val = b.2) r (y.takeShare held).1 ∧ Inv O keyed x' (y.takeShare held).2 ⦄ := by
  unfold online.Member.take_share Party.Member.takeShare
  have keep (c) : Inv O keyed { x with stored := none, certificate := c } { y with stored := none } :=
    ⟨{ hI.1 with stored := .none }, by
      have := phase_congr x.seen x.last y.seen x.calls x.hedge x.approved none c y.calls y.approved none hI.2
      rw [hI.1.last] at this ⊢; exact this⟩
  have hs := hI.1.stored
  generalize x.stored = a at hs ⊢
  generalize y.stored = c at hs ⊢
  cases hs <;> cases hh <;>
    simp [heldAs, core.option.Option.take, core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.mem.take,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, keep, alloc.vec.Vec.Insts.CoreDefaultDefault.default, *]
theorem take_damaged {keyed : Bool} {x : member.Member} {y : Party.Member} (hI : Inv O keyed x y) :
    online.Member.take_share x .Damaged ⦃ r x' => r = none ∧ Inv O keyed x' { y with stored := none } ⦄ := by
  unfold online.Member.take_share
  have keep : Inv O keyed { x with stored := none } { y with stored := none } :=
    ⟨{ hI.1 with stored := .none }, by
      have := phase_congr x.seen x.last y.seen x.calls x.hedge x.approved none x.certificate y.calls y.approved none hI.2
      rw [hI.1.last] at this ⊢; exact this⟩
  generalize x.stored = a
  cases a <;> simp [core.option.Option.take, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, keep]
/-- The claim on members, from the lemmas on single messages. -/
theorem members_of (hW : Words64) (hA : Answers O) (S : Singles O) : Simulates O (Inv O) where
  join := S.join hW hA
  replay := S.replay hW hA
  step _ _ _ me b hI hk := step_spec hW hA S me b hI hk
  record _ _ _ hI := record_spec hA hI
  approve _ _ _ record context m hI hm := approve_spec hW hA record context m hI hm
  take _ _ _ share held hI hh := take_spec share held hI hh
  damaged := ⟨fun _ _ _ _ _ => (spec_ok _).2 rfl, fun _ _ _ hI => take_damaged hI⟩
end Refine.Gyre
