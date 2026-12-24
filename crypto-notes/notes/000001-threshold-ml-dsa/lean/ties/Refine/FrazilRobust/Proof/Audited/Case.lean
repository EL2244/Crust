import Refine.FrazilRobust.Proof.Audited.Sums
import Refine.FrazilRobust.Proof.Holder
/-! # A dead batch, accounts and questions -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result frazil_robust Refine.SeedEngine Refine.Frazil Classical
open Rust hiding vec
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open seed_engine.run (Run)
open seed_engine.run.firm (Phase)
open Common (Bytes)
open Refine.SeedEngine.Large (P)
open frazil_robust.holder (Holder)
open frazil_robust.ahead (Ahead Nonce)
open frazil_robust.batch (Layout Opening)
open Refine.Frazil.Script (word vec)
open Refine.Frazil.Batch (at_slice passed_on)
open seed_engine.firm.account.sheet (Sheet)

theorem aid_of {h s Y A} (e : IsAid h s Y A) : epsilon (IsAid h s Y) = A := by
  have z := epsilon_spec ⟨A, e⟩
  generalize epsilon (IsAid h s Y) = B at z
  have cast : Function.Injective fun x : U64 => (x.val : Zn 64) := fun x y c =>
    UScalar.eq_of_val_eq (by simpa [ZMod.val_cast_of_lt x.hBounds, ZMod.val_cast_of_lt y.hBounds] using congrArg ZMod.val c)
  have onVec {α β : Type} {f : α → β} (hf : f.Injective) : Function.Injective fun v : alloc.vec.Vec α => v.val.map f := fun _ _ c =>
    alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 hf c)
  cases B; cases A
  congr 1
  exacts [z.1.trans e.1.symm, onVec (Function.injective_id.prodMap (onVec (Function.injective_id.prodMap (onVec (cast.prodMap cast))))) (z.2.trans e.2.symm)]
theorem open_refused {r e r'} (h : seed_engine.run.dead.Run.open_batch r = ok (.Err e, r')) : r' = r := by
  unfold seed_engine.run.dead.Run.open_batch at h
  dsimp only at h
  split_ifs at h
  · exact (Prod.mk.inj (ok_inj h)).2.symm
  · exact (Prod.mk.inj (ok_inj h)).2.symm
  iterate 7 obtain ⟨_, -, h⟩ := ok_of_bind h
  split_ifs at h
  · obtain ⟨⟨_, _⟩, -, h⟩ := ok_of_bind h
    iterate 3 obtain ⟨_, -, h⟩ := ok_of_bind h
    cases ok_inj h
  · exact (Prod.mk.inj (ok_inj h)).2.symm
theorem first_eq (v : Slice U8) (h : 0 < v.val.length) (k : U8) (n : Fin 256) (e : byte k = n) : v.val[0] = k ↔ (bytes v.val).head? = some n := by
  obtain ⟨x, l, hl⟩ := List.exists_cons_of_length_pos h
  simp [hl, ← e, bytes, byte, UScalar.eq_equiv]
theorem only_eq (v : Slice U8) (n : Fin 256) : bytes v.val = [n] ↔ v.val.length = 1 ∧ (bytes v.val).head? = some n := by
  rcases v.val with _ | ⟨x, _ | _⟩ <;> simp [bytes]
theorem sent_eq (s : Slice audit.Sums) : ahead.sent s ⦃ _ => True ⦄ := by
  unfold ahead.sent ahead.sent_loop
  refine span_scan stepsSize _ (fun _ => True) _ _ _ trivial (fun i it it' _ hi en _ => ?_) fun it it' en _ => ?_
  · simp only [ahead.sent_loop.body, en, bind_tc_ok, uncurry_apply_pair, at_slice s i (by simpa using hi), open_slice_eq, core.slice.raw.from_ref]
    step*
  · simp only [ahead.sent_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, trivial⟩
theorem before_ok (G views e) : (beforeCommit G views).run ≠ ok (.error e) := fun h => by
  obtain ⟨_, u, -⟩ | ⟨_, -, h⟩ := bind_ok h
  · obtain ⟨_, _, ⟨⟩⟩ := ask_ok u
  obtain ⟨_, u, -⟩ | ⟨_, -, h⟩ := bind_ok h
  · obtain ⟨_, ⟨⟩⟩ := demand_ok u
  · cases ok_inj h
/-- A case with its shadow and what goes beside it. -/
def IsMade (a : alloc.vec.Vec U8 × Sheet × alloc.vec.Vec U8) (y : (Bytes × Sheet) × Bytes) : Prop := ((bytes a.1.val, a.2.1), bytes a.2.2.val) = y
theorem made {c : Result (Res (alloc.vec.Vec U8 × Sheet))} {x} (h : Runs IsCase c x) (v : alloc.vec.Vec U8) {k} (ho : ∀ a s, k (.Ok (a, s)) = ok (.Ok (a, s, v)))
    (he : ∀ e, k (.Err e) = ok (.Err e)) : Tracks (c >>= k) (Matches IsMade) ((·, bytes v.val) <$> x) := by
  refine .map (.both h (fun _ a m => .pure ?_) fun _ e m => ?_)
  · obtain ⟨⟨u, s⟩, rfl, m⟩ := matches_ok' m
    rw [ho]; exact (spec_ok _).2 (Prod.ext (Prod.ext m.1 m.2) rfl)
  · rw [matches_err' m, he]; exact (spec_ok _).2 rfl

variable [X : Ext] [L : Laws]
theorem kill_spec (W : Words64) {b : Bench} (H : FitHolder b.holder) (B : FitBench b) :
    Follows (Ahead.kill b.work) (fun y x => Matches (· = ·) y.1 x.1 ∧ x.2 = { b with work := y.2 } ∧ FitBench x.2) killed b := by
  have R := holder_row H
  unfold killed Ahead.kill
  refine .get ?_
  simp only [core.mem.replace, uncurry_apply_pair]
  cases S : b.work.stage with
  | Batch r Y =>
    have fit : Shaped b.work.source Y := (show _ ∧ _ by simpa only [S] using B.stage).1
    have same : ({ b with work.stage := .Batch r Y } : Bench) = b := by rw [← S]
    have buried (r' aid) : FitBench { b with work := { b.work with stage := .Dead r' ⟨aid, b.work.kits⟩, nonces := vec [], kits := ⟨vec []⟩ } } :=
      ⟨B.shelf, ⟨B.source.1, by rintro _ ⟨⟩; simp [vec_nil]⟩, ⟨.inl vec_nil, fun y n hn => by rw [held_nil vec_nil] at hn; cases hn⟩, by simp [vec_nil], B.audited, trivial⟩
    unfold Ahead.bury ahead.opened phaseOf
    refine .ask fun φ e => ?_
    simp only [e, bind_tc_ok, phase_eq, phase_ne, done_eq, plan_eq, seed_engine.program.Plan.impl.rounds, decide_eq_true_eq, rewrap_eq, take_vec, wrap_eq,
      uncurry_apply_pair, dead.Aid.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, ← toVec_nil, Bool.not_eq_true',
      decide_eq_false_iff_not]
    by_cases c : φ = .Apart
    · simp only [if_pos c, bind_tc_ok, uncurry_apply_pair]
      exact .tail (.becomes (.pure ((spec_ok _).2 ⟨trivial, rfl, buried _ _⟩)))
    rw [if_neg c, if_neg c]
    refine .test (fun d => .demand fun rep => .ask fun ⟨x, r'⟩ u => ?_) fun d => ?_
    swap
    · split_ifs with d1 d2 <;> simp only [bind_tc_ok, uncurry_apply_pair] <;> first | exact (spec_ok _).2 ⟨rfl, same.symm, B⟩ | skip
      exact absurd ⟨by tauto, by scalar_tac⟩ d
    rw [if_neg (· d.1), if_neg (by scalar_tac), bind_assoc]
    refine .step (((L.describes W _ _ r _ _ _ _ (L.hearing.1 r) R.robust B.source.1 0#usize).1 Y fit).2.2 rep) fun aid ha => ?_
    rw [aid_of ha]
    rcases x with _ | err <;> simp only [u, bind_tc_ok, uncurry_apply_pair, go_on, stop_at, passed_on]
    · exact .tail (.becomes (.pure ((spec_ok _).2 ⟨trivial, rfl, buried _ _⟩)))
    · obtain rfl := open_refused u
      exact .becomes (fun _ e => ok_inj e ▸ (spec_ok _).2 ⟨rfl, rfl, same.symm ▸ B⟩)
  | _ => exact .pure ((spec_ok _).2 ⟨trivial, by rw [← S], B⟩)

theorem case_spec {aes} (E : Sound aes) {b : Bench} (H : FitHolder b.holder) (B : FitBench b) (v : Slice U8) :
    Tracks (Ahead.case b.work b.holder v) (Matches IsMade) (caseFor aes b (bytes v.val)) := by
  have W := E.words
  have R := holder_row H
  have I := B.source.1
  have N := counts_of W R.robust I
  have early (last texts) := L.early aes E _ _ b.holder.keys.me _ last texts H.holds.share.group R.valid R.serves I
  have told := (L.reruns aes E _ _ H.holds).2.2.1 b.work
  unfold caseFor Ahead.case
  cases S : b.work.stage with
  | Passed =>
    obtain ⟨-, -, F⟩ := show b.Tied ∧ _ by simpa only [S] using B.stage
    have K := (early · · |>.1 b.work.audited.deref (by simpa using B.audited.2.1) (by simpa using B.audited.2.2))
    simp only [Ahead.on_audit, only_eq]
    by_cases one : v.val.length = 1
    swap; · rw [if_neg (by scalar_tac), if_neg (by scalar_tac), if_neg (one ·.1), if_neg (one ·.1.1)]; exact .plainly ((spec_ok _).2 rfl)
    simp only [show v.len = 1#usize by scalar_tac, if_true, at_slice v 0#usize (by simp [one]), bind_tc_ok, one, true_and,
      show (0#usize : Usize).val = 0 from rfl, first_eq v (by omega) case.AUDIT 3 (by simp [case.AUDIT]; rfl), first_eq v (by omega) case.KEYS 4 (by simp [case.KEYS]; rfl)]
    split
    · unfold Ahead.on_sums
      rcases b.work.late with _ | late
      · exact .clear (by rintro _ ⟨⟩) (by rintro _ ⟨⟩; exact (spec_ok _).2 rfl)
      refine .clear ?_ (by rintro _ ⟨⟩)
      rintro _ ⟨⟩
      refine .rich fun z hz => ?_
      simp only [lift_eq, bind_tc_ok, group_eq, me_eq]
      refine .step (summed_spec E H (core_of B) F _ (z := z) (by simpa using hz)) ?_
      rintro _ ⟨sums, rfl, hs, fit, -⟩
      simp only [go_on, bind_tc_ok]
      refine .step (sent_eq _) fun _ _ => .step (told _ B.source.2 (by have := B.audited.2.1; simp; omega)) fun texts ht => ?_
      have := (K b.work.last texts.deref).1 late.to_slice sums.deref z (by simpa using hs) fit
      simp only [deref_val, to_slice_val] at this ht
      rw [show describedIn b.work b.audited = _ from ht.symm]
      exact made this texts (fun _ _ => by simp only [go_on, bind_tc_ok, uncurry_apply_pair]) fun _ => by simp only [stop_at, bind_tc_ok, passed_on]
    · split_ifs with c d e e <;> first | exact .plainly ((spec_ok _).2 rfl) | exact absurd ⟨c, d⟩ e | tauto | skip
      unfold Ahead.on_keys
      refine .step (points_spec E H (core_of B)) fun x hx => ?_
      have := (K b.work.last v).2 x.k.deref
      simp only [deref_val, hx.1] at this
      simp only [open_slice_eq, bind_tc_ok, group_eq, me_eq]
      exact made this (alloc.vec.Vec.new U8) (fun _ _ => by simp only [go_on, bind_tc_ok, uncurry_apply_pair]) fun _ => by simp only [stop_at, bind_tc_ok, passed_on]
  | Run r O =>
    obtain ⟨F, -, pos, -⟩ := show b.AllFormed ∧ _ ∧ _ ∧ _ by simpa only [S] using B.stage
    obtain ⟨l, hl, ll, -⟩ := formed_list (core_of B) F pos
    have len : b.work.nonces.len.val = b.work.source.order.attempts.val := by simp [hl, ll]
    have := N.attempts
    simp only [Ahead.on_run, only_eq]
    refine .test (fun ⟨one, c⟩ => ?_) fun c => ?_
    swap
    · split
      · exact (spec_ok _).2 rfl
      have one : v.val.length = 1 := by scalar_tac
      rw [at_slice v 0#usize (by simp [one]), bind_tc_ok, if_pos (bne_iff_ne.2 fun d => c ⟨one, (first_eq v (by omega) case.CHECK 5 (by simp [case.CHECK]; rfl)).1 d⟩)]
      exact (spec_ok _).2 rfl
    rw [if_neg (by scalar_tac), at_slice v 0#usize (by simp [one]), bind_tc_ok,
      if_neg (bne_iff_ne.1 · ((first_eq v (by omega) case.CHECK 5 (by simp [case.CHECK]; rfl)).2 c))]
    refine .step ((L.sources W).2.1 _ (by omega)) fun all ha => .step (told _ B.source.2 (by have := congrArg List.length ha; rw [len] at this; simp at this ⊢; omega)) fun texts ht => ?_
    obtain ⟨check, sheet⟩ := (early b.work.digest texts.deref).2.2 _ _ r
    rw [deref_val, ha, len] at ht
    rw [deref_val, ht] at check
    refine .both check (fun _ x m => ?_) fun _ e m => by rw [matches_err' m]; simp only [stop_at, bind_tc_ok, passed_on]; exact (spec_ok _).2 rfl
    obtain ⟨⟨u, rows⟩, rfl, rfl⟩ := matches_ok' m
    simp only [go_on, bind_tc_ok, uncurry_apply_pair, me_eq, sheet]
    refine .call (fun s e => .pure ?_) fun err e => ?_ <;> obtain ⟨⟨_, _⟩, e, ⟨⟩⟩ := thenMap_ok e <;>
      simp only [e, bind_tc_ok, uncurry_apply_pair, go_on, stop_at, passed_on]
    exacts [(spec_ok _).2 (by rw [← ht]; rfl), (spec_ok _).2 rfl]
  | Dead r own =>
    obtain ⟨row, last, basic⟩ := (L.dead W).2 b.work.source r.plan
    simp only [Ahead.on_dead, uncurry_apply_pair, core.slice.Slice.is_empty, bind_tc_ok, plan_eq, me_eq]
    refine .test (fun c => ?_) fun c => ?_
    swap
    · split
      · exact (spec_ok _).2 rfl
      have pos : 0 < v.val.length := by scalar_tac
      rw [at_slice v 0#usize pos, bind_tc_ok, if_pos (by exact bne_iff_ne.2 fun d => c ((first_eq v pos case.BASIC 6 (by simp [case.BASIC]; rfl)).1 d))]
      exact (spec_ok _).2 rfl
    have pos : 0 < v.val.length := List.length_pos_iff.2 fun d => by simp [d] at c
    rw [if_neg (by scalar_tac), at_slice v 0#usize pos, bind_tc_ok, if_neg (by exact (bne_iff_ne.1 · ((first_eq v pos case.BASIC 6 (by simp [case.BASIC]; rfl)).2 c))),
      ← List.drop_one]
    refine .bind (fun a e => .step (row v 1#usize _ pos e) ?_) fun err e => spec_bind (row v 1#usize _ pos e) ?_
    swap; · rintro ⟨_, _⟩ ⟨m, -⟩; rw [matches_err' m]; simp only [uncurry_apply_pair, stop_at, bind_tc_ok, passed_on]; exact (spec_ok _).2 rfl
    rintro ⟨_, r1⟩ ⟨m, at'⟩
    obtain ⟨_, rfl, rfl⟩ := matches_ok' m
    have ten : 10 ≤ v.val.length := by
      obtain ⟨_, -, ⟨⟩⟩ | ⟨_, u, -⟩ := bind_ok e
      obtain ⟨u, -⟩ | ⟨-, ⟨⟩⟩ := test_ok u
      simp at u; omega
    have at' : r1.val = 10 := at' ten
    simp only [uncurry_apply_pair, go_on, bind_tc_ok]
    refine .step (L.readers W r1 v (by omega)).2.1 fun x hx => .test (fun d => ?_) fun d => ?_
    swap; · rw [hx, if_neg (by simp at d ⊢; omega)]; simp only [stop_at, bind_tc_ok, passed_on]; exact (spec_ok _).2 rfl
    rw [hx, if_pos (by simp at d ⊢; omega)]
    refine .call (fun claim e => .ask fun views u => ?_) fun err e => ?_ <;> simp only [e, go_on, stop_at, bind_tc_ok, passed_on]
    swap; · exact (spec_ok _).2 rfl
    rw [u, bind_tc_ok]
    refine .bind (fun z e => .step (last views z e) fun d hd => ?_) fun err e => ?_
    · rw [digestOf_of hd]
      exact made (basic _ b.holder.keys.me d _ claim N.body) (alloc.vec.Vec.new U8) (fun _ _ => by simp only [go_on, bind_tc_ok, uncurry_apply_pair])
        fun _ => by simp only [stop_at, bind_tc_ok, passed_on]
    · exact absurd e (before_ok _ _ _)
  | _ => exact .plainly ((spec_ok _).2 rfl)

theorem account_tail {aes} (E : Sound aes) {b : Bench} (H : FitHolder b.holder) (B : FitBench b) (v : Slice U8) :
    Does (α := alloc.vec.Vec U8) (τ := Ahead × Holder) (bytes ·.val = ·) (fun y => Same b.holder y.1 y.2 b.shelf) (do
      let r ← Ahead.case b.work b.holder v
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue val =>
        let (c, shadow, beside) := val
        let (r1, h1) ← case.prove b.holder (c.deref, beside.deref) shadow (some { b.work with proved := true })
        ok (r1, { b.work with proved := true }, h1)
      | .Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual (alloc.vec.Vec U8) (core.convert.FromSame Abort) residual
        ok (r1, b.work, b.holder)) (do
      let b ← get
      let c ← inside (caseFor aes b (bytes v.val))
      let A := { b.work with proved := true }
      fun _ => thenMap (ownAccount aes b.holder c.1.1 c.2 c.1.2 (some A)) fun x => (x.1, { b with work := A, holder := x.2 })) b := by
  refine Follows.get (.inside (fun c e => .step (case_spec E H B v _ e) fun _ m => ?_) fun err e => spec_bind (case_spec E H B v _ e) fun _ m => ?_)
  swap; · rw [matches_err' m]; simp only [stop_at, bind_tc_ok, passed_on]; exact (spec_ok _).2 ⟨rfl, rfl, B, rfl⟩
  obtain ⟨⟨u, s, w⟩, rfl, rfl⟩ := matches_ok' m
  intro _ e'
  obtain ⟨x, e, rfl⟩ := thenMap_ok e'
  simp only [go_on, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind ((L.holding aes E u.deref w.deref _).2.2 b.holder s x H.holds (recalls_to B.source.2 rfl) (by simpa using e)) ?_
  rintro ⟨_, _⟩ ⟨m, rfl⟩
  obtain ⟨z, ez⟩ : ∃ z, x.2 = { b.holder with signer := z } := by
    obtain ⟨_ | _, -, e⟩ := ok_of_bind e
    · exact ⟨_, by rw [← ok_inj e]⟩
    · obtain ⟨_, -, e⟩ := ok_of_bind e; exact ⟨_, by rw [← ok_inj e]⟩
  exact (spec_ok _).2 ⟨m, rfl, ez ▸ ⟨B.shelf, ⟨B.source.1, recalls_to B.source.2 rfl⟩, B.nonces, B.kits, B.audited, B.stage⟩, by rw [ez]⟩
theorem account_spec {aes} (E : Sound aes) {b : Bench} (H : FitHolder b.holder) (B : FitBench b) (v : Slice U8) :
    Does (bytes ·.val = ·) (fun y => Same b.holder y.1 y.2 b.shelf) (Ahead.account b.work b.holder v) (accounting aes (bytes v.val)) b := by
  unfold accounting Ahead.account
  refine Follows.get (.test (fun c => ?_) fun c => ?_)
  swap; · rw [if_pos (not_not.1 c)]; exact (spec_ok _).2 ⟨rfl, rfl, B, rfl⟩
  simp only [if_neg c, core.slice.Slice.is_empty, bind_tc_ok]
  split
  · rw [if_neg (by simp [show v.val = [] from List.length_eq_zero_iff.1 (by scalar_tac)])]; exact account_tail E H B v
  have pos : 0 < v.val.length := by scalar_tac
  simp only [at_slice v 0#usize pos, bind_tc_ok, show (0#usize : Usize).val = 0 from rfl, first_eq v pos case.BASIC 6 (by simp [case.BASIC]; rfl)]
  split
  swap; · exact account_tail E H B v
  refine .both (kill_spec E.words H B) ?_ ?_ <;> rintro ⟨_, A⟩ _ _ ⟨m, rfl, B'⟩
  · obtain ⟨_, rfl, -⟩ := matches_ok' m
    simp only [uncurry_apply_pair, go_on, bind_tc_ok]
    exact account_tail E (b := { b with work := A }) H B' v
  · obtain rfl := matches_err' m
    simp only [uncurry_apply_pair, stop_at, bind_tc_ok, passed_on]
    exact (spec_ok _).2 ⟨rfl, rfl, B', rfl⟩
omit L in
/-- The test before a signed value passes just if share and seeds give their digest. -/
theorem intact_eq (W : Words64) {h : Holder} (H : FitHolder h) (v : Slice U8) :
    ahead.whole h v = ok (decide ((bytes v.val).head? = some 8 → MadeOn h.share h.keys)) := by
  have hs := H.holds.share
  have hk := H.holds.keys.1
  have fits := Proof.bool_eq ((((Frazil.Proof.shares_holds W).2.1 h.share (hs.mono hs.group.row.tabled)).2.2.1 none h.keys (.inl hk.by)))
  rw [(Frazil.Proof.shares_holds W).2.2.1 _ h.keys hk.either] at fits
  unfold ahead.whole
  simp only [core.slice.Slice.is_empty, bind_tc_ok]
  split
  · simp [show v.val = [] from List.length_eq_zero_iff.1 (by scalar_tac), bytes]
  have pos : 0 < v.val.length := by scalar_tac
  have e := first_eq v pos ahead.CLAIM 8 (by simp [ahead.CLAIM]; rfl)
  simp only [at_slice v 0#usize pos, bind_tc_ok, show (0#usize : Usize).val = 0 from rfl, bne_iff_ne, ne_eq, e, fits]
  split
  · next k => simp [k]
  · next k => simp [not_not.1 k, hs.group.row.kind.2.2.2.2.1, H.holds.keys.2.1]
theorem question_spec (W : Words64) {b : Bench} (H : FitHolder b.holder) (B : FitBench b) (v : Slice U8) :
    Does (bytes ·.val = ·) (fun y => Same b.holder y.1 y.2 b.shelf) (Ahead.question b.work b.holder v) (asking v) b := by
  unfold asking Ahead.question
  refine Follows.both (kill_spec W H B) ?_ ?_ <;> rintro ⟨_, A⟩ _ _ ⟨m, rfl, B'⟩
  swap
  · obtain rfl := matches_err' m
    simp only [uncurry_apply_pair, stop_at, bind_tc_ok, passed_on]
    exact (spec_ok _).2 ⟨rfl, rfl, B', rfl⟩
  obtain ⟨_, rfl, -⟩ := matches_ok' m
  simp only [uncurry_apply_pair, go_on, bind_tc_ok, share_group]
  simp only [intact_eq W H v, bind_tc_ok, decide_eq_true_eq]
  refine .get (.test (fun c => ?_) fun c => ?_)
  swap; · rw [if_neg c]; exact (spec_ok _).2 ⟨rfl, rfl, B', rfl⟩
  rw [if_pos c]
  cases S : A.stage with
  | Dead r own =>
    intro _ e'
    obtain ⟨⟨x, r', s⟩, e, rfl⟩ := thenMap_ok e'
    simp only [show seed_engine.run.dead.Run.claim _ r b.holder.keys (b.holder.signer, b.holder.share.group.kid) own v = _ from e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨by cases x <;> rfl, rfl, ⟨B'.shelf, ⟨B'.source.1, recalls_to B'.source.2 rfl⟩, B'.nonces, B'.kits, B'.audited, trivial⟩, rfl⟩
  | _ => exact .throw ((spec_ok _).2 ⟨rfl, rfl, B', rfl⟩)

end Refine.FrazilRobust.Proof.Ahead
