import Refine.NunatakCores.Proof.Party.Start
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.party (Party Approval)
open nunatak_cores.profile (Profile)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.NunatakCores.Proof
set_option linter.unusedSectionVars false
variable [X : nunatak_cores.Ext]

omit X in
theorem unpackQ_red {n : ℕ} {b : Bytes} {l : List ℕ} (h : unpackQ n b = some l) : ∀ x ∈ l, x < q := by
  unfold unpackQ at h
  have := (Option.filter_eq_some_iff.1 h).2
  simpa using this

/-- The end of a reply that is taken: the attempt goes on, or is closed. -/
theorem reply_end {P : Party} (h : FitParty P) (i len : Usize) (out : Bytes) {cap n : ℕ} {a : pool.Open} (ha : P.pool.attempts.val[i.val]? = some a)
    (g : pool.Flight) (hg : FitFlight P.share.group.profile g) (passes : Bool) (hn : len.val = n) (hc : n ≤ cap) :
    (if passes = true then Result.ok (core.result.Result.Ok len,
        ({ P with pool := { P.pool with attempts := P.pool.attempts.set i { a with flight := some g } } } : Party))
      else do
        let p ← pool.Pool.close { P.pool with attempts := P.pool.attempts.set i { a with flight := some g } } i
        Result.ok (core.result.Result.Ok len, ({ P with pool := p } : Party))) ⦃ r P' =>
      Did P out cap (.ok (n, []), if passes = true then Signer.fly (memory flying P.pool) i.val (flying g) else (memory flying P.pool).close i.val)
        (counted r) P' out ⦄ := by
  have hi := (List.getElem?_eq_some_iff.1 ha).1
  have gp := h.refly ha (some g) (by rintro _ ⟨⟩; exact hg)
  subst hn
  split
  · exact (spec_ok _).2 ⟨rfl, gp, rfl, hc, by simp, by simp, memory_refly flying ha _⟩
  · refine spec_bind (gp.close i (by simpa using hi)) fun pl ⟨e1, e2⟩ => (spec_ok _).2 ⟨rfl, e2, rfl, hc, by simp, by simp, ?_⟩
    rw [e1]
    exact (congrArg (Memory.close · i.val) (memory_refly flying ha _)).trans (Memory.refly_close ..)

theorem reply_spec (W : Words64) {P : Party} (h : FitParty P) (i : Usize) (b : Slice U8) (out : Bytes) {a : pool.Open} {f : pool.Flight}
    (ha : P.pool.attempts.val[i.val]? = some a) (hf : a.flight = some f) :
    Party.reply P i b ⦃ r P' => Did P out b.val.length (Signer.reply P (memory flying P.pool) i.val (flying f) (bytes b.val))
      (counted r) P' out ⦄ := by
  obtain ⟨-, -, -, -, -, h6⟩ := h.opened ha
  obtain ⟨f1, f2, f3, f4⟩ := h6 f hf
  have big := @usize_big
  have cb := replyBytes_le h.row f.sent.val
  have refuse : ∀ (g : pool.Flight) (e : Abort), FitFlight P.share.group.profile g →
      Did P out b.val.length (.error e, memory flying P.pool) (.error e)
        { P with pool := { P.pool with attempts := P.pool.attempts.set i { a with flight := some g } } } out := fun g e hg => by
    refine ⟨rfl, h.refly ha (some g) (by rintro _ ⟨⟩; exact hg), rfl, ?_⟩
    rw [memory_refly flying ha]
    exact Memory.refly_blank _ _ (memory_at flying ha) (by simp [opened, hf]) _
  have es : (flying f).sent = f.sent.val := rfl
  unfold Party.reply Signer.reply
  simp only [vec_get_mut _ _ ha, bind_tc_ok, uncurry_apply_pair, hf, es, bytes_length]
  refine spec_bind (reply_bytes_spec W f.sent h.row h.limits) fun common hc => ?_
  rw [← hc] at cb ⊢
  refine spec_bind (Pₘ := fun x : Bool × Usize => (x.1 = true ↔ P.share.group.profile.stages.val < f.sent.val) ∧
    x.2.val = if P.share.group.profile.stages.val < f.sent.val then common.val + 64 else common.val) ?_ ?_
  · split
    · have c : P.share.group.profile.stages.val < f.sent.val := by scalar_tac
      step as ⟨l, hl⟩
      simp [c, hl]
    · have c : ¬ P.share.group.profile.stages.val < f.sent.val := by scalar_tac
      simp [c]
  rintro ⟨last, len⟩ ⟨hlast, hlen⟩
  dsimp only at hlast hlen
  simp only [uncurry_apply_pair]
  rw [← hlen]
  have lc : common.val ≤ len.val := by rw [hlen]; split <;> omega
  split
  · rw [if_pos (by scalar_tac), set_self ha]
    exact (spec_ok _).2 ⟨rfl, h, rfl, rfl⟩
  have lb : len.val ≤ b.val.length := by scalar_tac
  rw [if_neg (by omega)]
  step as ⟨s, hs, _⟩
  have bs : bytes s.val = (bytes b.val).take common.val := by rw [hs, ← bytes_take]; simp [List.slice]
  refine spec_bind (take_spec W f.view f.sent s h.row h.limits f1) ?_
  rintro ⟨r, v⟩ ⟨hv, ht⟩
  rw [bs] at ht
  have ev : (flying f).view = shown f.view := rfl
  rw [ev]
  cases c : take P.share.group.profile (tOf P.share.group) (shown f.view) f.sent.val ((bytes b.val).take common.val) with
  | error e =>
    rw [c] at ht
    obtain ⟨rfl, rfl⟩ := ht
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact (spec_ok _).2 (refuse { f with waits := false } e ⟨f1, f2, f3, f4⟩)
  | ok y =>
    obtain ⟨sh, passes⟩ := y
    rw [c] at ht
    obtain ⟨rfl, rfl⟩ := ht
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step as ⟨s1, hs1, _⟩
    have bs1 : bytes s1.val = (bytes b.val).take common.val := by rw [hs1, ← bytes_take]; simp [List.slice]
    refine spec_bind (next_spec ..) fun d hd => ?_
    rw [bs1] at hd
    have fit : FitFlight P.share.group.profile { f with view := v, d := d, waits := false } := ⟨hv, f2, f3, f4⟩
    have fin := reply_end h i len out ha _ fit passes rfl lb
    have eg : flying { f with view := v, d := d, waits := false } =
        { flying f with view := shown v, d := next (flying f).d ((bytes b.val).take common.val), waits := false } := by
      simp only [flying, hd]
    rw [eg] at fin
    by_cases cl : last = true
    · rw [if_pos cl]
      have cl := hlast.1 cl
      rw [if_pos cl] at hlen
      rw [if_neg (show ¬ f.sent.val ≤ P.share.group.profile.stages.val by omega)]
      unfold rule.TAGS
      refine spec_bind (rule_ok _ (by decide) (by decide)) fun _ _ => ?_
      simp only [view.Limits.holds, bind_tc_ok, if_true]
      step as ⟨i2, hi2⟩
      step as ⟨s2, hs2, _⟩
      have bs2 : bytes s2.val = ((bytes b.val).drop common.val).take 32 := by
        rw [hs2, ← bytes_drop, ← bytes_take]; simp [List.slice, hi2]
      refine spec_bind (SeedEngine.Proof.take_f_spec W s2) fun r1 hr1 => ?_
      rw [bs2] at hr1
      cases u : unpackQ 11 (((bytes b.val).drop common.val).take 32) with
      | none =>
        rw [u] at hr1
        cases r1 with
        | Ok _ => exact hr1.elim
        | Err e =>
          cases (show e = .Malformed from hr1)
          simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
          exact (spec_ok _).2 (refuse _ _ fit)
      | some x =>
        rw [u] at hr1
        cases r1 with
        | Err _ => exact hr1.elim
        | Ok z =>
          have ez : nats z.val = x := hr1
          simp only [bind_tc_ok]
          step as ⟨i3, hi3⟩
          step as ⟨s3, hs3, l3⟩
          refine spec_bind (SeedEngine.Proof.decodeK_spec s3 (by rw [hs3, List.length_drop]; omega)) fun k hk => ?_
          rw [hs3, bytes_drop, hi3] at hk
          have red : Red z.val := fun w hw => unpackQ_red u _ (ez ▸ List.mem_map_of_mem hw)
          refine spec_bind (checks_holds W P.share P.limits _ v f.own (z, k) (flying f).own
            (fOf x, kOf (((bytes b.val).drop (common.val + 32)).take 32)) h.share h.limits hv ⟨⟨f2, rfl⟩, rfl⟩
            ⟨⟨red, by rw [← ez]; rfl⟩, hk⟩) fun ok hok => ?_
          by_cases co : ok = true
          · rw [if_pos co, if_pos (hok.1 co)]; exact fin
          · rw [if_neg co, if_neg (mt hok.2 co)]
            refine spec_bind (h.refly ha (some _) (by rintro _ ⟨⟩; exact fit)).clear fun pl ⟨e1, e2⟩ => (spec_ok _).2 ⟨rfl, e2, rfl, ?_⟩
            rw [e1]
    · rw [if_neg cl, if_pos (show f.sent.val ≤ P.share.group.profile.stages.val by have := mt hlast.2 cl; omega)]
      exact fin

end Refine.NunatakCores
