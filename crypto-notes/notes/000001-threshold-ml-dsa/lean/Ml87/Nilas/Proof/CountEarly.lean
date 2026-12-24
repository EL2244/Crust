import Ml87.Nilas.Proof.CountPlan
-- A copy of `Nilas.Proof.CountEarly` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The early steps of the bound with approvals counted at Answer

The box, the guess of the run and the counts, as in `Nilas.Proof.LeakCopies`. The event reads the
runs' parties, vouches and used-up nonces, which the veil keeps. -/
noncomputable section
namespace Nilas.Count
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps Nilas.Plan.Early Nilas.Steps.Early
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ}

/-! ## The veil keeps what the event reads -/
theorem veilRun_fields {C : Set ℕ} {runs : ℕ → Option (Run I.PK P.b)} {ℓ : ℕ} {r : Run I.PK P.b}
    (h : veilRuns C runs ℓ = some r) : ∃ r0, runs ℓ = some r0 ∧ r.p = r0.p ∧ r.opened = r0.opened ∧ r.key = r0.key ∧
      r.h = r0.h ∧ r.spent = r0.spent := by
  unfold veilRuns at h
  split_ifs at h
  · exact ⟨r, h, rfl, rfl, rfl, rfl, rfl⟩
  · rcases e : runs ℓ with _ | r0
    · rw [e] at h; cases h
    · rw [e] at h; cases h; exact ⟨r0, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem veilRun_of {C : Set ℕ} {runs : ℕ → Option (Run I.PK P.b)} {ℓ : ℕ} {r0 : Run I.PK P.b} (h : runs ℓ = some r0) :
    ∃ r, veilRuns C runs ℓ = some r ∧ r.p = r0.p ∧ r.opened = r0.opened ∧ r.key = r0.key ∧ r.h = r0.h ∧ r.spent = r0.spent := by
  unfold veilRuns
  split_ifs
  · exact ⟨r0, h, rfl, rfl, rfl, rfl, rfl⟩
  · rw [h]; exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem vouch_fields {a : Rho × Mat} {r r0 : Run I.PK P.b} (o : r.opened = r0.opened) (k : r.key = r0.key) (h : r.h = r0.h) :
    r.vouch a = r0.vouch a := by
  unfold Run.vouch; rw [o, k, h]
theorem alive_veil {C : Set ℕ} (a : Rho × Mat) (g : State P I) (v : Vouch) (mu : Bytes) (m ℓ : ℕ) :
    Alive a (veil C g) v (tried · mu < m) ℓ ↔ Alive a g v (tried · mu < m) ℓ := by
  constructor
  · rintro ⟨r, hr, hp, hv, t⟩
    obtain ⟨r0, e, p0, o0, k0, h0, s0⟩ := veilRun_fields (C := C) hr
    exact ⟨r0, e, p0 ▸ hp, (vouch_fields o0 k0 h0) ▸ hv, by unfold tried at t ⊢; beta_reduce; rwa [← s0]⟩
  · rintro ⟨r0, hr, hp, hv, t⟩
    obtain ⟨r, e, p0, o0, k0, h0, s0⟩ := veilRun_of (C := C) hr
    exact ⟨r, e, p0.symm ▸ hp, (vouch_fields o0 k0 h0).symm ▸ hv, by unfold tried at t ⊢; beta_reduce; rwa [s0]⟩
/-- The verdict reads none of the values that the veil hides. -/
theorem verdictFew_veil {C : Set ℕ} (runs : Finset ℕ) (out : Output I) (s : Held P I) :
    verdictFew P I U runs out (s.1, veil C s.2) = verdictFew P I U runs out s := by
  have e (v mu ℓ) : Alive s.1.1 (veil C s.2) v (tried · mu < out.sigs.length) ℓ =
      Alive s.1.1 s.2 v (tried · mu < out.sigs.length) ℓ := propext (alive_veil _ _ _ _ _ _)
  unfold verdictFew passesIf amongFew
  simp only [e]; rfl

/-! ## To the early box -/
/-- With at most `U` Offers, at most `U` runs are made, so the two events agree. -/
theorem amongFew_eq {n qS w : ℕ} {𝒜 : Nilas.Adversary P I} (hA : Nilas.Moves P I 𝒜 qS U w) :
    Leak.runC P I n U 𝒜 >>= passesIf P I (honestFew P I) =
      Leak.runC P I n U 𝒜 >>= passesIf P I (amongFew P I U (Finset.range U)) := by
  have l : Leaves (fun x : (Rho × Mat) × Output I × State P I => Numbered x.2.2 ∧ x.2.2.next ≤ U) (Leak.runC P I n U 𝒜) :=
    leaves_seq _ fun a => leaves_seq _ fun keys => Hop.leaves_bind
      (via_leaves _ _ (serve_leaves a _ U _ ((hA _).2.1) fun ℓ h => by simp at h)) fun r hr => ⟨hr.1, by simpa using hr.2⟩
  refine seq_congr l fun x hx => ?_
  have e (v X) : (∃ ℓ, Alive x.1 x.2.2 v X ℓ) = (x.2.2.next ≤ U ∧ ∃ ℓ ∈ Finset.range U, Alive x.1 x.2.2 v X ℓ) := by
    refine propext ⟨fun ⟨ℓ, h⟩ => ⟨hx.2, ℓ, ?_, h⟩, fun ⟨_, ℓ, _, h⟩ => ⟨ℓ, h⟩⟩
    obtain ⟨r, hr, -⟩ := h
    exact Finset.mem_range.2 ((hx.1 ℓ (by simp [hr])).trans_le hx.2)
  unfold passesIf honestFew amongFew
  simp only [e]
/-- Once more than `U` runs are made, the event fails. -/
theorem verdictFew_over {s : Held P I} (h : U < s.2.next) (runs) (out : Output I) :
    Leaves (· = false) (verdictFew P I U runs out s) := by
  refine Hop.leaves_bind (P := fun p => ¬ p) ?_ fun p hp => decide_eq_false hp
  refine leaves_seq _ fun _ => leaves_seq _ fun v => leaves_seq _ fun _ =>
    Hop.leaves_bind (P := fun p => ¬ p) (leaves_seq _ fun _ => ?_) fun e he w => he w.2.2
  exact fun c => absurd c.2.1 (not_le.2 h)
theorem toEarly : Count.ToEarly := by
  intro P I n qS U w qI 𝒜 giv
  have l : (real P I).prob (Leak.runC P I n U 𝒜 >>= passesIf P I (amongFew P I U (Finset.range U))) =
      (Game.on Point.law (Leak.firstC P I n U) (Plan.step P I) (verdictFew P I U (Finset.range U))).chance 𝒜 := by
    rw [chance_on]
    refine congrArg ENNReal.toReal ?_
    show lazy Point.law (Prog.via call (Leak.runC P I n U 𝒜 >>= passesIf P I (amongFew P I U (Finset.range U)))) (fun _ => none) True = _
    rw [via_self, ← lazy_decide, map_eq_bind, LawfulMonad.bind_assoc, Leak.run_playC]; rfl
  rw [amongFew_eq giv.2, l, ← on_via (relabel P I) keep]
  refine le_trans ?_ (comp_on (toBoxFew P I U n (Finset.range U)) _ _ _ _ 𝒜).ge
  refine on_le_until (V := Both P I) (bothLaw P I) (fun s : Held P I => s.2.Good ∧ U < s.2.next)
    (fun _ s (t : Held P I × Box P U) => s.2.Good ∧ ∃ C, Steps.Early.Inv C s.2 t.2 ∧ t.1 = (s.1, veil C s.2)) (fun g F F' h => ?_) (fun g x s b y hy => ?_)
    (fun g a s b => ?_) (fun g x s t F F' r nb z h => ?_) (fun g a s t r _ => ?_) 𝒜
  · rw [fixed_relabel]
    refine le_trans ?_ (le_of_eq (congrArg (avg · F') ((fixed_map g _ _).trans (congrArg _ (Steps.Early.boxed_code g _ _))).symm))
    refine le_trans ?_ ((Hop.avg_map ..).trans (Hop.avg_map ..)).ge
    refine avg_le_avg fun y hy => ?_
    obtain ⟨keys, e⟩ := fixed_leaves _ (Leak.first_startC n) y hy
    refine h y.1 y.2 _ ⟨?_, ∅, ?_, Prod.ext rfl ?_⟩ <;> rw [e]
    · exact fun _ _ n => by cases n
    · exact ⟨fun _ n => n.elim, fun _ n => (nomatch n), fun _ _ n => nomatch n⟩
    · exact congrArg (fun rs => State.mk keys [] rs 0 []) (funext fun ℓ => by simp [veilRuns])
  · rw [fixed_relabel] at hy
    obtain ⟨later, good⟩ := (fixed_leaves _ (leaves_step (onward_host x s.2)) y hy).2 b.1
    exact ⟨good, b.2.trans_le later.next⟩
  · rw [fixed_relabel, PMF.apply_eq_zero_iff]
    exact fun m => by cases fixed_leaves _ (verdictFew_over b.2 _ a) true m
  · obtain ⟨s', e⟩ := t
    obtain ⟨good, C, inv, rfl⟩ := r
    rw [fixed_relabel]
    refine le_trans (avg_le_avg (F' := fun y => if y.2.2.Good then F y else 0) fun y hy => ?_)
      ((along g good (not_lt.1 fun c => nb ⟨good, c⟩) inv x _ (fun r => F' (r.1.1, r.1.2, r.2)) (fun r s' c => ?_)
        fun r s' e' C' i => ?_).trans (le_of_eq ((congrArg (avg · F') (fixed_map g _ _)).trans (Hop.avg_map ..)).symm))
    · rw [if_pos ((fixed_leaves _ (leaves_step (onward_host x s.2)) y hy).2 good).2]
    · split_ifs with k
      · exact z r s' ⟨k, c⟩
      · rfl
    · dsimp only
      split_ifs with k
      · exact h r s' _ ⟨k, C', i, rfl⟩
      · exact zero_le
  · obtain ⟨s', e⟩ := t
    obtain ⟨-, C, -, rfl⟩ := r
    rw [fixed_relabel, ← verdictFew_veil (C := C)]
    refine le_of_eq (congrArg (fun p : PMF Bool => p true) ?_)
    refine Eq.symm ((fixed_bind g _ _).trans ((congrArg (PMF.bind · _) (Steps.Early.boxed_code g _ e)).trans ?_))
    rw [PMF.bind_map]
    refine Eq.trans (congrArg _ (funext fun b => ?_)) (PMF.bind_pure _)
    cases b <;> simp <;> rfl

/-! ## The guess of the run -/
/-- What the verdict computes before it reads the set of runs. -/
def beforeFew (out : Output I) (s : Held P I) :
    Code I.PK P.b ((Output I × Held P I) × Prop × Vouch × List (Vec 8 (ZMod 16)) × Bytes) := do
  let ok ← tests P I s.1.1 out
  let v ← certVouch P I s.1.1 out
  let pts ← out.sigs.mapM fun x => (·.2.1) <$> recompute hashH (out.c.pk s.1.1) (formatted out.ctx out.M) x
  let mu ← muOf P I s.1.1 out
  pure ((out, s), ok, v, pts, mu)
/-- The verdict as a test of that. -/
def afterFew (U : ℕ) (runs : Finset ℕ) (y : (Output I × Held P I) × Prop × Vouch × List (Vec 8 (ZMod 16)) × Bytes) : Prop :=
  y.2.1 ∧ y.1.1.sigs.Nodup ∧ y.2.2.2.1.Nodup ∧ y.1.2.2.next ≤ U ∧
    ∃ ℓ ∈ runs, Alive y.1.2.1.1 y.1.2.2 y.2.2.1 (tried · y.2.2.2.2 < y.1.1.sigs.length) ℓ
theorem verdictFew_eq (U : ℕ) (runs : Finset ℕ) (out : Output I) (s : Held P I) :
    verdictFew P I U runs out s = (fun y => decide (afterFew U runs y)) <$> beforeFew out s := by
  simp only [verdictFew, passesIf, amongFew, beforeFew, afterFew, _root_.map_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  rfl
theorem toBoxFew_eq (U n : ℕ) (runs : Finset ℕ) (𝒜 : Nilas.Adversary P I) : (toBoxFew P I U n runs).run 𝒜 = fun _ =>
    (fun y => decide (afterFew U runs y)) <$> aside Point.law ((Leak.firstC P I n U).via (routeOwn P I U) >>= fun y =>
      (𝒜 y.1).serve (boxHost P I U) y.2 >>= fun r => (beforeFew r.1 r.2).via (routeOwn P I U)) := by
  funext i
  rw [← aside_map]
  simp only [Layer.run, toBoxFew, verdictFew_eq, Hop.via_map, _root_.map_bind]
  rfl
theorem guesses : Count.Guesses := by
  intro P I n U 𝒜
  simp only [toBoxFew_eq]
  refine box_union _ _ _ _ _ _ _ (fun u => afterFew U {u}) fun y e => ?_
  obtain ⟨a, b, c, d, ℓ, hℓ, w⟩ := e
  exact ⟨ℓ, hℓ, a, b, c, d, ℓ, Finset.mem_singleton_self ℓ, w⟩

/-! ## The counts -/
/-- The verdict calls no point of a commitment. -/
theorem commit_verdictFew (runs : Finset ℕ) (out : Output I) (s : Held P I) :
    (verdictFew P I U runs out s).Calls isCommit 0 := by
  have hash := (marks_commit (IK := I.PK) (b := P.b)).hash
  refine Prog.Calls.map (Prog.Calls.bind (b := 0) (Prog.Calls.bind (b := 0)
    ((calls_mapM (c := 0) fun _ _ => (Prog.Calls.accepts hash ..).mono (by simp)).mono (by simp)) fun _ => trivial) fun _ =>
    Prog.Calls.bind (b := 0) (calls_certVouch marks_commit ..) fun _ => Prog.Calls.bind (b := 0)
      ((calls_mapM (c := 0) fun _ _ => ((Prog.Calls.recompute hash ..).mono (by simp)).map).mono (by simp)) fun _ =>
      Prog.Calls.bind (b := 0) (Prog.Calls.bind (b := 0) ((Prog.Calls.digest hash _ _).mono (by simp)) fun _ => trivial)
        fun _ => trivial)
theorem boxCounts : Count.BoxCounts := by
  intro P I n qS U w qI 𝒜 runs giv
  have fst : (Leak.firstC P I n U).Calls isCommit 0 := (Leak.calls_firstC marks_commit giv.1 n).mono (by simp)
  refine ⟨fun x s hx => ?_, ?_, ?_⟩
  · cases x with
    | point x =>
      refine ⟨route P I U x, rfl, fun k => ?_⟩
      cases x <;> first | exact weigh_side _ (le_max_right ..) | exact weigh_below rfl (le_max_left ..)
    | _ => cases hx
  · have sends : Sends Move.isOracle 𝒜 qS := fun i => (giv.2 i).1.law
    obtain ⟨own, -, -⟩ := owns _ _ _ _ _ _ _ _ (toBoxFew P I U n runs) Move.isOracle (onBelow Veiled.Call.isAsk) 𝒜 qS sends
    simpa using own (fun _ => True) 0 ⟨fun _ => spends_of (calls_viaOwn marks_ask fst).law (leaves_true _),
      fun x s hx _ => spends_of (calls_boxHost marks_ask giv.1 hx s).law (leaves_true _),
      fun a s _ => (calls_viaOwn marks_ask (commit_verdictFew runs a s)).law⟩
  · refine Prog.Calls.law (calls_aside _ ?_)
    refine Prog.Calls.bind_le (a := 0) (b := (P.T + 1) * qS) (calls_viaOwn marks_counts fst) (fun y => ?_) (by simp)
    refine Prog.Calls.bind_le (a := (P.T + 1) * qS) (b := 0) (Prog.Calls.serve (o := fun x => !x.isOracle)
      (fun x s => ?_) (giv.2 y.1).1 y.2) (fun r => calls_viaOwn marks_counts (commit_verdictFew runs r.1 r.2)) le_rfl
    by_cases hx : x.isOracle
    · cases x with
      | point x => refine Prog.Calls.map ?_; cases x <;> exact ⟨le_rfl, fun _ => trivial⟩
      | _ => cases hx
    · exact (calls_boxHost marks_counts giv.1 hx s).mono (by simp [hx])
end Nilas.Count
