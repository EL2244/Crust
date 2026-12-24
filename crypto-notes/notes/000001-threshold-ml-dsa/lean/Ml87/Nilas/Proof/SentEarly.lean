import Ml87.Nilas.Statement.Sent
import Ml87.Nilas.Proof.CountEarly
-- A copy of `Nilas.Proof.SentEarly` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Marks of the responses below `spread`, and the early steps

Below `spread` the host marks each response with its run and the digest to which its nonce was bound. -/
noncomputable section
namespace Nilas.Sent
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps Nilas.Plan.Early Nilas.Steps.Early Nilas.Count
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out}

abbrev Marks := List (ℕ × Bytes)
def digestOf (g : State P I) (ℓ n : ℕ) : Bytes := ((((g.runs ℓ).bind (·.nonces n)).bind (·.bound)).map (·.mu)).getD []
def mark : (x : Move P I) → x.Reply → State P I → Marks → Marks
  | .answer ℓ n _, r, g, D => if r.isOk then (ℓ, digestOf g ℓ n) :: D else D
  | _, _, _, D => D
variable (P I)
abbrev HeldD := Held P I × Marks
def firstD (n U : ℕ) : Code I.PK P.b (((Rho × Mat) × List I.PK) × HeldD P I) := (fun y => (y.1, y.2, [])) <$> Leak.firstC P I n U
def stepD (x : Move P I) (t : HeldD P I) : Code I.PK P.b (x.Reply × HeldD P I) :=
  (fun r => (r.1, r.2, mark x r.1 t.1.2 t.2)) <$> Plan.step P I x t.1
def amongD (U : ℕ) (runs : Finset ℕ) (D : Marks) : Event P I := fun a out g v pts => do
  let mu ← Count.muOf P I a out
  pure (pts.Nodup ∧ g.next ≤ U ∧ ∃ ℓ ∈ runs, Alive a g v (fun _ => True) ℓ ∧ D.count (ℓ, mu) < out.sigs.length)
variable (U : ℕ)
def verdictD (runs : Finset ℕ) (out : Output I) (t : HeldD P I) : Code I.PK P.b Bool :=
  (fun p : Prop => decide p) <$> passesIf P I (amongD P I U runs t.2) (t.1.1.1, out, t.1.2)
def boxHostD (x : Move P I) (t : HeldD P I) : Boxed P I U (x.Reply × HeldD P I) :=
  (fun r => (r.1, r.2, mark x r.1 t.1.2 t.2)) <$> boxHost P I U x t.1
def toBoxD (n : ℕ) (runs : Finset ℕ) :
    Layer ((Rho × Mat) × List I.PK) (Move.Reply (P := P) (I := I)) (Output I) Unit (BoxReply P U) Bool :=
  ⟨HeldD P I, Point I.PK P.b, Point.Ans, Point.law, fun _ => (firstD P I n U).via (routeOwn P I U), boxHostD P I U,
    fun out t => (verdictD P I U runs out t).via (routeOwn P I U)⟩
def gameD (n : ℕ) : Game ((Rho × Mat) × List I.PK) (Move.Reply (P := P) (I := I)) (Output I) :=
  Game.on Point.law (firstD P I n U) (stepD P I) (verdictD P I U (Finset.range U))
variable {P I U}

/-! ## The veil keeps what the marks and the verdict read -/
theorem mark_veil {C : Set ℕ} (x : Move P I) (r : x.Reply) (g : State P I) (D) : mark x r (veil C g) D = mark x r g D := by
  cases x <;> try rfl
  rename_i ℓ n ops
  have : digestOf (veil C g) ℓ n = digestOf g ℓ n := by
    unfold digestOf veil veilRuns
    dsimp only
    split_ifs
    · rfl
    · cases g.runs ℓ with
      | none => rfl
      | some q => simp only [Option.map_some, Option.bind_some, blankRun]; cases q.nonces n <;> simp [blankNonce]; split_ifs with c <;> simp [*]
  simp only [mark, this]
theorem alive_veil' {C : Set ℕ} (a : Rho × Mat) (g : State P I) (v : Vouch) (ℓ : ℕ) :
    Alive a (veil C g) v (fun _ => True) ℓ ↔ Alive a g v (fun _ => True) ℓ := by
  constructor
  · rintro ⟨r, hr, hp, hv, t⟩
    obtain ⟨r0, e, p0, o0, k0, h0, -⟩ := veilRun_fields (C := C) hr
    exact ⟨r0, e, p0 ▸ hp, (vouch_fields o0 k0 h0) ▸ hv, t⟩
  · rintro ⟨r0, hr, hp, hv, t⟩
    obtain ⟨r, e, p0, o0, k0, h0, -⟩ := veilRun_of (C := C) hr
    exact ⟨r, e, p0.symm ▸ hp, (vouch_fields o0 k0 h0).symm ▸ hv, t⟩
theorem verdictD_veil {C : Set ℕ} (runs : Finset ℕ) (out : Output I) (s : HeldD P I) :
    verdictD P I U runs out ((s.1.1, veil C s.1.2), s.2) = verdictD P I U runs out s := by
  have e (v ℓ) : Alive s.1.1.1 (veil C s.1.2) v (fun _ => True) ℓ = Alive s.1.1.1 s.1.2 v (fun _ => True) ℓ :=
    propext (alive_veil' _ _ _ _)
  unfold verdictD passesIf amongD
  simp only [e]; rfl
theorem verdictD_over {s : HeldD P I} (h : U < s.1.2.next) (runs) (out : Output I) :
    Leaves (· = false) (verdictD P I U runs out s) := by
  refine Hop.leaves_bind (P := fun p => ¬ p) ?_ fun p hp => decide_eq_false hp
  refine leaves_seq _ fun _ => leaves_seq _ fun v => leaves_seq _ fun _ =>
    Hop.leaves_bind (P := fun p => ¬ p) (leaves_seq _ fun _ => ?_) fun e he w => he w.2.2
  exact fun c => absurd c.2.1 (not_le.2 h)
theorem first_startD (n : ℕ) :
    Leaves (fun y => (∃ keys, y.2.1.2 = ⟨keys, [], fun _ => none, 0, []⟩) ∧ y.2.2 = []) (firstD P I n U) :=
  Leaves.map _ ((Leak.first_startC n).mono fun _ h => ⟨h, rfl⟩)

theorem toEarlyD (n : ℕ) (𝒜 : Nilas.Adversary P I) : (gameD P I U n).chance 𝒜 ≤
    (Veiled.early (Handle P U) Seed Dig Pair (Label.Pd P.b)).chance ((toBoxD P I U n (Finset.range U)).run 𝒜) := by
  rw [gameD, ← on_via (relabel P I) keep]
  refine le_trans ?_ (comp_on (toBoxD P I U n (Finset.range U)) _ _ _ _ 𝒜).ge
  refine on_le_until (V := Both P I) (bothLaw P I) (fun s : HeldD P I => s.1.2.Good ∧ U < s.1.2.next)
    (fun _ s (t : HeldD P I × Box P U) => s.1.2.Good ∧ ∃ C, Steps.Early.Inv C s.1.2 t.2 ∧ t.1 = ((s.1.1, veil C s.1.2), s.2))
    (fun g F F' h => ?_) (fun g x s b y hy => ?_)
    (fun g a s b => ?_) (fun g x s t F F' r nb z h => ?_) (fun g a s t r _ => ?_) 𝒜
  · rw [fixed_relabel]
    refine le_trans ?_ (le_of_eq (congrArg (avg · F') ((fixed_map g _ _).trans (congrArg _ (Steps.Early.boxed_code g _ _))).symm))
    refine le_trans ?_ ((Hop.avg_map ..).trans (Hop.avg_map ..)).ge
    refine avg_le_avg fun y hy => ?_
    obtain ⟨⟨keys, e⟩, -⟩ := fixed_leaves _ (first_startD n) y hy
    refine h y.1 y.2 _ ⟨?_, ∅, ?_, Prod.ext (Prod.ext rfl ?_) rfl⟩ <;> rw [e]
    · exact fun _ _ n => by cases n
    · exact ⟨fun _ n => n.elim, fun _ n => (nomatch n), fun _ _ n => nomatch n⟩
    · exact congrArg (fun rs => State.mk keys [] rs 0 []) (funext fun ℓ => by simp [veilRuns])
  · rw [fixed_relabel, stepD, fixed_map, PMF.mem_support_map_iff] at hy
    obtain ⟨y, hy, rfl⟩ := hy
    obtain ⟨later, good⟩ := (fixed_leaves _ (leaves_step (onward_host x s.1.2)) y hy).2 b.1
    exact ⟨good, b.2.trans_le later.next⟩
  · rw [fixed_relabel, PMF.apply_eq_zero_iff]
    exact fun m => by cases fixed_leaves _ (verdictD_over b.2 _ a) true m
  · obtain ⟨s', e⟩ := t
    obtain ⟨s, D⟩ := s
    obtain ⟨good, C, inv, rfl⟩ := r
    rw [fixed_relabel, stepD, fixed_map, Hop.avg_map]
    refine le_trans (avg_le_avg (F' := fun y => if y.2.2.Good then F (y.1, y.2, mark x y.1 s.2 D) else 0) fun y hy => ?_)
      ((along g good (not_lt.1 fun c => nb ⟨good, c⟩) inv x _ (fun r => F' (r.1.1, (r.1.2, mark x r.1.1 s.2 D), r.2)) (fun r s' c => ?_)
        fun r s' e' C' i => ?_).trans (le_of_eq ?_))
    · rw [if_pos ((fixed_leaves _ (leaves_step (onward_host x s.2)) y hy).2 good).2]; rfl
    · split_ifs with k
      · exact z r _ ⟨k, c⟩
      · rfl
    · dsimp only
      split_ifs with k
      · exact h r _ _ ⟨k, C', i, rfl⟩
      · exact zero_le
    · refine ((congrArg (avg · F') (fixed_map g _ _)).trans ((Hop.avg_map ..).trans ?_)).symm
      refine (congrArg (avg · _) (boxed_map g _ _ e)).trans ?_
      simp only [mark_veil]
      exact avg_bind' _ _ _ |>.trans (congrArg _ (funext fun y => avg_pure ..))
  · obtain ⟨s', e⟩ := t
    obtain ⟨-, C, -, rfl⟩ := r
    rw [fixed_relabel, ← verdictD_veil (C := C)]
    refine le_of_eq (congrArg (fun p : PMF Bool => p true) ?_)
    refine Eq.symm ((fixed_bind g _ _).trans ((congrArg (PMF.bind · _) (Steps.Early.boxed_code g _ e)).trans ?_))
    rw [PMF.bind_map]
    refine Eq.trans (congrArg _ (funext fun b => ?_)) (PMF.bind_pure _)
    cases b <;> simp <;> rfl

/-! ## The guess of the run -/
def afterD (U : ℕ) (runs : Finset ℕ)
    (y : ((Output I × Held P I) × Prop × Vouch × List (Vec 8 (ZMod 16)) × Bytes) × Marks) : Prop :=
  y.1.2.1 ∧ y.1.1.1.sigs.Nodup ∧ y.1.2.2.2.1.Nodup ∧ y.1.1.2.2.next ≤ U ∧
    ∃ ℓ ∈ runs, Alive y.1.1.2.1.1 y.1.1.2.2 y.1.2.2.1 (fun _ => True) ℓ ∧ y.2.count (ℓ, y.1.2.2.2.2) < y.1.1.1.sigs.length
theorem verdictD_eq (U : ℕ) (runs : Finset ℕ) (out : Output I) (s : HeldD P I) :
    verdictD P I U runs out s = (fun y => decide (afterD U runs y)) <$> ((·, s.2) <$> beforeFew out s.1) := by
  simp only [verdictD, passesIf, amongD, beforeFew, afterD, _root_.map_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  rfl
theorem toBoxD_eq (U n : ℕ) (runs : Finset ℕ) (𝒜 : Nilas.Adversary P I) : (toBoxD P I U n runs).run 𝒜 = fun _ =>
    (fun y => decide (afterD U runs y)) <$> aside Point.law ((firstD P I n U).via (routeOwn P I U) >>= fun y =>
      (𝒜 y.1).serve (boxHostD P I U) y.2 >>= fun r => ((·, r.2.2) <$> beforeFew r.1 r.2.1).via (routeOwn P I U)) := by
  funext i
  rw [← aside_map]
  simp only [Layer.run, toBoxD, verdictD_eq, Hop.via_map, _root_.map_bind]
  rfl
theorem guessesD (n : ℕ) (𝒜 : Nilas.Adversary P I) : (lateBox P U ∅).chance ((toBoxD P I U n (Finset.range U)).run 𝒜) ≤
    ∑ u ∈ Finset.range U, (lateBox P U ∅).chance ((toBoxD P I U n {u}).run 𝒜) := by
  simp only [toBoxD_eq]
  refine box_union _ _ _ _ _ _ _ (fun u => afterD U {u}) fun y e => ?_
  obtain ⟨a, b, c, d, ℓ, hℓ, w⟩ := e
  exact ⟨ℓ, hℓ, a, b, c, d, ℓ, Finset.mem_singleton_self ℓ, w⟩

/-! ## The counts -/
theorem commit_verdictD (runs : Finset ℕ) (out : Output I) (s : HeldD P I) :
    (verdictD P I U runs out s).Calls isCommit 0 := by
  have hash := (marks_commit (IK := I.PK) (b := P.b)).hash
  refine Prog.Calls.map (Prog.Calls.bind (b := 0) (Prog.Calls.bind (b := 0)
    ((calls_mapM (c := 0) fun _ _ => (Prog.Calls.accepts hash ..).mono (by simp)).mono (by simp)) fun _ => trivial) fun _ =>
    Prog.Calls.bind (b := 0) (calls_certVouch marks_commit ..) fun _ => Prog.Calls.bind (b := 0)
      ((calls_mapM (c := 0) fun _ _ => ((Prog.Calls.recompute hash ..).mono (by simp)).map).mono (by simp)) fun _ =>
      Prog.Calls.bind (b := 0) (Prog.Calls.bind (b := 0) ((Prog.Calls.digest hash _ _).mono (by simp)) fun _ => trivial)
        fun _ => trivial)
theorem boxCountsD {n qS w qI : ℕ} {𝒜 : Nilas.Adversary P I} (runs : Finset ℕ) (giv : Given P I qS U w qI 𝒜) :
    (toBoxD P I U n runs).Profile Move.isOracle Veiled.Call.isAsk (max · 1) ∧
    (toBoxD P I U n runs).Own Move.isOracle (onBelow Veiled.Call.isAsk) 𝒜 0 ∧
    Law.Calls Veiled.Call.counts ((toBoxD P I U n runs).run 𝒜 ()) ((P.T + 1) * qS) := by
  have fst : (firstD P I n U).Calls isCommit 0 := ((Leak.calls_firstC marks_commit giv.1 n).mono (by simp)).map
  refine ⟨fun x s hx => ?_, ?_, ?_⟩
  · cases x with
    | point x =>
      refine ⟨route P I U x, Functor.map_map .., fun k => ?_⟩
      cases x <;> first | exact weigh_side _ (le_max_right ..) | exact weigh_below rfl (le_max_left ..)
    | _ => cases hx
  · have sends : Sends Move.isOracle 𝒜 qS := fun i => (giv.2 i).1.law
    obtain ⟨own, -, -⟩ := owns _ _ _ _ _ _ _ _ (toBoxD P I U n runs) Move.isOracle (onBelow Veiled.Call.isAsk) 𝒜 qS sends
    simpa using own (fun _ => True) 0 ⟨fun _ => spends_of (calls_viaOwn marks_ask fst).law (leaves_true _),
      fun x s hx _ => spends_of (calls_boxHost marks_ask giv.1 hx s.1).map.law (leaves_true _),
      fun a s _ => (calls_viaOwn marks_ask (commit_verdictD runs a s)).law⟩
  · refine Prog.Calls.law (calls_aside _ ?_)
    refine Prog.Calls.bind_le (a := 0) (b := (P.T + 1) * qS) (calls_viaOwn marks_counts fst) (fun y => ?_) (by simp)
    refine Prog.Calls.bind_le (a := (P.T + 1) * qS) (b := 0) (Prog.Calls.serve (o := fun x => !x.isOracle)
      (fun x s => Prog.Calls.map ?_) (giv.2 y.1).1 y.2) (fun r => calls_viaOwn marks_counts (commit_verdictD runs r.1 r.2)) le_rfl
    by_cases hx : x.isOracle
    · cases x with
      | point x => refine Prog.Calls.map ?_; cases x <;> exact ⟨le_rfl, fun _ => trivial⟩
      | _ => cases hx
    · exact (calls_boxHost marks_counts giv.1 hx s.1).mono (by simp [hx])
end Nilas.Sent
