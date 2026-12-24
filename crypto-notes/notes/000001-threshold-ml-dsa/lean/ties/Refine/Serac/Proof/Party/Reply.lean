import Refine.Serac.Proof.Party.Start
import Refine.NunatakCores.Proof.Party.Reply
import Refine.NunatakCores.Proof.Party.Joins
import Refine.Serac.Proof.Answer.Locks
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.party (Party Approval Running)
open serac.profile (Profile)
open Refine.NunatakCores (block deg keyBytes Ident Stand out dropList need)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.NunatakCores (vec_get vec_get_mut rule_ok)
set_option linter.unusedSectionVars false
variable [X : serac.Ext] [G : Given]
omit X G in
/-- A reply to a stage keeps the challenge. -/
theorem take_keeps {p : Profile} {s s' : Shown} {step : ℕ} {b : Bytes} {t : Bool} (e : take p s step b = .ok (s', t)) (h : step ≠ 0) : s'.c = s.c := by
  unfold take at e
  split at e
  · cases e
  try rw [if_neg h] at e
  dsimp only at e
  cases c : unpackQ (block p.cores) (b.take ((block p.cores * 23 + 7) / 8)) with
  | none => rw [c] at e; cases e
  | some sums =>
    rw [c] at e
    split at e
    · cases d : unpackP 1 (b.drop ((block p.cores * 23 + 7) / 8)) <;> rw [d] at e <;> cases e
      rfl
    · cases e; rfl

/-- The end of a reply that is taken: the attempt goes on, or is closed. -/
theorem reply_end (W : Words64) {P : Party} (h : FitParty P) (i : Usize) {a : pool.Open} (ha : P.pool.attempts.val[i.val]? = some a)
    (g : pool.Flight) (hg : FitFlight P.share.group.profile a.signers.val g) (passes : Bool) :
    (if passes = true then ok { P.pool with attempts := P.pool.attempts.set i { a with flight := some g } }
      else do
        let _ ← rule.CLOSE
        pool.Pool.close { P.pool with attempts := P.pool.attempts.set i { a with flight := some g } } i : Result pool.Pool) ⦃ pl =>
      FitParty { P with pool := pl } ∧ (if passes = true then Signing.fly (stateOf P false) i.val (flying g) else Signing.close (stateOf P false) i.val) =
        ⟨memory flying pl, P.used.2.val, false⟩ ⦄ := by
  have hi := (List.getElem?_eq_some_iff.1 ha).1
  have gp := h.refly ha (some g) (by rintro _ ⟨⟩; exact hg)
  split
  · refine (spec_ok _).2 ⟨gp, ?_⟩
    rw [memory_refly flying ha]; rfl
  · unfold rule.CLOSE
    refine spec_bind (rule_ok _ (by decide) (by decide)) fun _ _ => ?_
    refine spec_mono (gp.close W i (by simpa using hi)) fun pl ⟨e1, e2⟩ => ⟨e2, ?_⟩
    rw [e1]
    dsimp only
    rw [memory_refly flying ha, refly_close]; rfl

theorem partyReply_spec (W : Words64) {P : Party} (h : FitParty P) (i : Usize) (b : Slice U8) (out : Bytes) {a : pool.Open} {f : pool.Flight}
    (ha : P.pool.attempts.val[i.val]? = some a) (hf : a.flight = some f) :
    Party.reply P i b ⦃ r P' => Did P out b.val.length (Signing.reply P (stateOf P false) i.val (flying f) (bytes b.val)) (counted r) P' out ⦄ := by
  obtain ⟨h1, -, -, h4⟩ := h.opened ha
  have ff := h4 f hf
  have big := @usize_big
  have hb := b.property
  have self : ({ P with pool := { P.pool with attempts := P.pool.attempts.set i a } } : Party) = P := by rw [set_self ha]
  have self' : ({ a with flight := some f } : pool.Open) = a := by rw [← hf]
  obtain ⟨n, en, hn⟩ := spec_imp_exists open_spec
  have es : (flying f).sent = f.sent.val := rfl
  have ev : (flying f).view = shown f.view := rfl
  have ep : (shown f.view).parts = blocks P.share.group.profile a.signers.val := ff.view.parts
  have st := h.row.stages
  generalize eo : Signing.reply P (stateOf P false) i.val (flying f) (bytes b.val) = o
  unfold Signing.reply at eo
  unfold Party.reply
  simp only [es, ev, ep, bytes_length] at eo
  simp only [vec_get_mut _ _ ha, bind_tc_ok, uncurry_apply_pair, hf, en, kindEq_eq, view.Limits.holds, if_true, self]
  split
  · rw [if_pos (by scalar_tac)] at eo
    split
    · rw [if_pos (.inl (by scalar_tac))] at eo
      subst eo
      exact (spec_ok _).2 ⟨⟨rfl, h⟩, rfl, Nat.le_succ _, rfl⟩
    have l : 69 ≤ b.val.length := by scalar_tac
    obtain ⟨s, e1, hs, -⟩ := spec_imp_exists (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨n⟩ b (by simp; omega))
    have bs : bytes s.val = (bytes b.val).take 69 := by rw [← hn, ← bytes_take, hs]; simp [List.slice]
    refine spec_bind (zeros_spec _ _) fun z hz => ?_
    simp only [core.slice.index.Slice.index, e1, bind_tc_ok]
    refine spec_bind (addBoth_spec W z s hz.1 (by simp) (by simp)) ?_
    rintro ⟨r, y⟩ ⟨-, hr⟩
    rw [bs, show ((1#usize).val, (1#usize).val) = (1, 1) from rfl] at hr
    cases c : Both.parse (1, 1) ((bytes b.val).take 69) with
    | none =>
      rw [c] at hr
      rw [if_pos (.inr c)] at eo
      obtain ⟨rfl, -⟩ := hr
      subst eo
      simp only [uncurry_apply_pair, NunatakCores.tryBranch, NunatakCores.residual, bind_tc_ok]
      exact (spec_ok _).2 ⟨⟨rfl, h⟩, rfl, Nat.le_succ _, rfl⟩
    | some e =>
      rw [c] at hr
      rw [if_neg (by rw [c]; simp; omega)] at eo
      obtain ⟨rfl, -⟩ := hr
      subst eo
      simp only [uncurry_apply_pair, NunatakCores.tryBranch, bind_tc_ok]
      step as ⟨v, hv⟩
      simp only [counted, hn]
      refine did_ok (h.refly ha _ ?_) ?_ l (by simp) (by simp)
      · rintro _ ⟨⟩
        exact ⟨ff.view, ff.sent, ff.rest, ff.kit, ff.values⟩
      · rw [memory_refly flying ha, ← bs, ← hv]; rfl
  have le : ¬ stages P.share.group.profile < f.sent.val := by scalar_tac
  rw [if_neg le] at eo
  refine spec_bind (Pₘ := fun tags : Bool => tags = true ↔ P.share.group.profile.kind = .First ∧ f.sent.val = stages P.share.group.profile) ?_
    fun tags ht => ?_
  · split
    · refine (spec_ok _).2 ?_
      simp_all [UScalar.eq_equiv]
    · refine (spec_ok _).2 ?_
      simp_all
  refine spec_bind (reply_bytes_spec W _ f.sent h.row h.limits (by simpa using ff.view.parts)) fun common hc => ?_
  have cb := replyBytes_le (S := a.signers.val) h.row f.sent.val
  rw [← hc] at cb eo
  simp only [← ht] at eo
  obtain ⟨x, ex, hx⟩ : ∃ x : Usize, (64#usize * UScalar.cast_fromBool .Usize tags : Result Usize) = ok x ∧ x.val = if tags = true then 64 else 0 := by
    have v : (UScalar.cast_fromBool .Usize tags).val = if tags = true then 1 else 0 := by cases tags <;> simp
    refine (spec_imp_exists (Usize.mul_spec (x := 64#usize) (y := _) (by rw [v]; split <;> scalar_tac))).imp fun x e => ⟨e.1, ?_⟩
    rw [e.2, v]; split <;> rfl
  obtain ⟨len, el, hl⟩ := spec_imp_exists (Usize.add_spec (x := common) (y := x) (by rw [hx]; split <;> omega))
  rw [← hx, ← hl] at eo
  simp only [lift, bind_tc_ok, ex, el]
  split
  · rw [if_pos (by scalar_tac)] at eo
    subst eo
    exact (spec_ok _).2 ⟨⟨rfl, h⟩, rfl, Nat.le_succ _, rfl⟩
  have lb : len.val ≤ b.val.length := by scalar_tac
  rw [if_neg (by omega)] at eo
  obtain ⟨s, es, hs, -⟩ := spec_imp_exists (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨common⟩ b (by simp; omega))
  have bs : bytes s.val = (bytes b.val).take common.val := by rw [hs, ← bytes_take]; simp [List.slice]
  obtain ⟨⟨r, v⟩, et, hv, hk⟩ := spec_imp_exists (take_spec W f.view f.sent s h.row h.limits ff.view)
  obtain ⟨d, ed, hd⟩ := spec_imp_exists (G.digests.2.2.1 P.limits f.d s)
  rw [bs] at hk hd
  have back : ({ P with pool := { P.pool with attempts := P.pool.attempts.set i { a with flight := some f } } } : Party) = P := by rw [self', self]
  have goes {passes : Bool} (c : take P.share.group.profile (shown f.view) f.sent.val ((bytes b.val).take common.val) = .ok (shown v, passes)) :
      FitFlight P.share.group.profile a.signers.val { f with view := v } ∧
      FitFlight P.share.group.profile a.signers.val { f with view := v, d := d, waits := false } := by
    have k : ∀ y ∈ f.kit, IsStatistic y.2.2 P.share.group.profile.scale.val (chal (shown v).c) := fun y hy => by
      rw [take_keeps c (by have := ff.kit.1.1 (by rw [hy]; rfl); omega)]
      exact (ff.kit.2 y hy).2.2
    exact ⟨⟨hv, ff.sent, ff.rest, ⟨ff.kit.1, fun y hy => ⟨(ff.kit.2 y hy).1, (ff.kit.2 y hy).2.1, k y hy⟩⟩, ff.values⟩,
      ⟨hv, ff.sent, ff.rest, ⟨ff.kit.1, fun y hy => ⟨(ff.kit.2 y hy).1, (ff.kit.2 y hy).2.1, k y hy⟩⟩, ff.values⟩⟩
  have eg : flying { f with view := v, d := d, waits := false } =
      { flying f with view := shown v, d := next (flying f).d ((bytes b.val).take common.val), waits := false } := by
    simp only [flying, hd]
  cases tags
  · simp only [Bool.false_eq_true, if_false, false_and] at eo ex ⊢
    simp only [core.slice.index.Slice.index, es, bind_tc_ok, et, uncurry_apply_pair, ed, ex, el]
    cases c : take P.share.group.profile (shown f.view) f.sent.val ((bytes b.val).take common.val) with
    | error e =>
      rw [c] at hk eo
      obtain ⟨rfl, rfl⟩ := hk
      subst eo
      simp only [NunatakCores.tryBranch, NunatakCores.residual, bind_tc_ok, back]
      exact (spec_ok _).2 ⟨⟨rfl, h⟩, rfl, Nat.le_succ _, rfl⟩
    | ok y =>
      obtain ⟨sh, passes⟩ := y
      rw [c] at hk eo
      obtain ⟨rfl, rfl⟩ := hk
      subst eo
      simp only [NunatakCores.tryBranch, bind_tc_ok]
      refine spec_bind (reply_end W h i ha _ (goes c).2 passes) fun pl ⟨g, e⟩ => (spec_ok _).2 ?_
      rw [eg] at e
      exact did_ok g e lb (by simp) (by simp)
  simp only [if_true, true_and] at eo ex hx ⊢
  obtain ⟨j, ej, hj⟩ := spec_imp_exists (Usize.add_spec (x := common) (y := 32#usize) (by scalar_tac))
  have hj : j.val = common.val + 32 := by simpa using hj
  obtain ⟨s1, e1, hs1, -⟩ := spec_imp_exists (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨common, j⟩ b (by simp; omega) (by simp; omega))
  obtain ⟨s2, e2, hs2, -⟩ := spec_imp_exists (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨j⟩ b (by simp; omega))
  have bs1 : bytes s1.val = ((bytes b.val).drop common.val).take 32 := by rw [hs1, ← bytes_drop, ← bytes_take]; simp [List.slice, hj]
  obtain ⟨k, ek, hkk⟩ := spec_imp_exists (decodeK_spec s2 (by rw [hs2, List.length_drop]; simp; omega))
  rw [hs2, bytes_drop, hj] at hkk
  simp only [core.slice.index.Slice.index, es, e1, e2, ej, bind_tc_ok, et, ek, uncurry_apply_pair, ed, ex, el]
  refine spec_bind (take_f_spec W s1) fun r1 hr1 => ?_
  rw [bs1] at hr1
  cases u : unpackQ 11 (((bytes b.val).drop common.val).take 32) with
  | none =>
    rw [u] at hr1 eo
    cases r1 with
    | Ok _ => exact hr1.elim
    | Err e =>
      cases (show e = .Malformed from hr1)
      subst eo
      simp only [NunatakCores.tryBranch, NunatakCores.residual, bind_tc_ok]
      exact (spec_ok _).2 ⟨⟨rfl, h⟩, rfl, Nat.le_succ _, rfl⟩
  | some y =>
  rw [u] at hr1 eo
  cases r1 with
  | Err _ => exact hr1.elim
  | Ok z =>
  have ez : nats z.val = y := hr1
  have red : Red z.val := fun w hw => NunatakCores.unpackQ_red u _ (ez ▸ List.mem_map_of_mem hw)
  cases c : take P.share.group.profile (shown f.view) f.sent.val ((bytes b.val).take common.val) with
  | error e =>
    rw [c] at hk eo
    obtain ⟨rfl, rfl⟩ := hk
    subst eo
    simp only [NunatakCores.tryBranch, NunatakCores.residual, bind_tc_ok, back]
    exact (spec_ok _).2 ⟨⟨rfl, h⟩, rfl, Nat.le_succ _, rfl⟩
  | ok w =>
  obtain ⟨sh, passes⟩ := w
  rw [c] at hk eo
  obtain ⟨rfl, rfl⟩ := hk
  simp only [NunatakCores.tryBranch, bind_tc_ok, rule.TAGS]
  refine spec_bind (rule_ok _ (by decide) (by decide)) fun _ _ => ?_
  refine spec_bind (G.checks W P.share _ v f.own (z, k) (flying f).own (fOf y, kOf (((bytes b.val).drop (common.val + 32)).take 32)) h.share
    (ht.1 rfl).1 hv ⟨⟨ff.values.2, rfl⟩, rfl⟩ ⟨⟨red, by rw [← ez]; rfl⟩, hkk⟩) fun good hg => ?_
  dsimp only at eo
  split
  · rw [if_neg (not_not.2 (hg.1 ‹_›))] at eo
    subst eo
    refine spec_bind (reply_end W h i ha _ (goes c).2 passes) fun pl ⟨g, e⟩ => (spec_ok _).2 ?_
    rw [eg] at e
    exact did_ok g e lb (by simp) (by simp)
  · rw [if_pos (mt hg.2 ‹_›)] at eo
    subst eo
    refine spec_bind (discard_spec (h.refly ha _ (by rintro _ ⟨⟩; exact (goes c).1))) fun Q ⟨⟨e1, _, e3⟩, e4⟩ => (spec_ok _).2 ⟨⟨?_, e3⟩, ?_, ?_, rfl⟩
    · rw [e1]; rfl
    · rw [stateOf, e4, e1]; rfl
    · rw [e1]; exact Nat.le_succ _

end Refine.Serac.Proof
