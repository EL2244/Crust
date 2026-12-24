import Ml87.Nilas.Statement.Leak
import Ml87.Nilas.Proof.Steps.All
-- A copy of `Nilas.Proof.LeakCopies` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The steps after the split, for a game that starts from copies of the identity keys

The steps of `Nilas.Proof.Steps.Plan` read the identity keys only through the first step of the game. Here they are joined again
for the first step that makes `U + 1` copies of the keys. -/
noncomputable section
namespace Nilas.Leak
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps Nilas.Plan.Early Nilas.Steps.Early
open scoped ENNReal
variable (P : Params) (I : SigScheme Bytes fun _ => Out)

def firstC (n U : ℕ) : Code I.PK P.b (((Rho × Mat) × List I.PK) × Held P I) := do
  let a ← sample (unif (Rho × Mat))
  let keys := copies U (List.ofFn (← each n fun _ => onH P I I.keygen))
  pure ((a, keys.map (·.1)), (a, keys), ⟨keys, [], fun _ => none, 0, []⟩)
def runC (n U : ℕ) (𝒜 : Nilas.Adversary P I) : Code I.PK P.b ((Rho × Mat) × Output I × State P I) := do
  let a ← sample (unif (Rho × Mat))
  let keys := copies U (List.ofFn (← each n fun _ => onH P I I.keygen))
  let r ← ((𝒜 (a, keys.map (·.1))).serve (Nilas.host P I a) ⟨keys, [], fun _ => none, 0, []⟩).via (signing P I keys)
  pure (a, r.1, r.2)
def toBoxC (U n : ℕ) (runs : Finset ℕ) :
    Layer ((Rho × Mat) × List I.PK) (Move.Reply (P := P) (I := I)) (Output I) Unit (BoxReply P U) Bool :=
  { toBox P I U n runs with first := fun _ => (firstC P I n U).via (routeOwn P I U) }
def coreLayerC (n U u : ℕ) : Layer ((Rho × Mat) × List I.PK) (Move.Reply (P := P) (I := I)) (Output I) (Rho × Mat)
    (ShortLived.Move.Reply (X := Pad P.b) (Off := Mat × Pad P.b)) (Bytes × List Sig) where
  σ := (Rho × Mat) × Desk P I
  Z := Priv I.PK P.b
  V := Priv.Ans
  ν := Priv.law
  first a := do
    let keys := copies U (List.ofFn (← each n fun _ => I.keygen.via fun y => core P I (.hash y)))
    pure ((a, keys.map (·.1)), (a, Desk.start P I keys))
  host := (coreLayer P I n U u).host
  last := (coreLayer P I n U u).last
variable {P I} {U : ℕ}
theorem run_playC {β : Type} (n : ℕ) (𝒜 : Nilas.Adversary P I) (l : (Rho × Mat) × Output I × State P I → Code I.PK P.b β) :
    runC P I n U 𝒜 >>= l = Hop.play (firstC P I n U) (Plan.step P I) (fun out s => l (s.1.1, out, s.2)) 𝒜 := by
  unfold runC Hop.play firstC
  simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine congrArg _ (funext fun a => congrArg _ (funext fun ks => ?_))
  have e := serve_const (fun (c : (Rho × Mat) × List (I.PK × I.SK)) x g => (Nilas.host P I c.1 x g).via (signing P I c.2))
    (a, copies U (List.ofFn ks)) (𝒜 (a, (copies U (List.ofFn ks)).map (·.1))) ⟨copies U (List.ofFn ks), [], fun _ => none, 0, []⟩
  rw [Hop.via_serve]
  have e' : Prog.serve (Plan.step P I) (𝒜 (a, (copies U (List.ofFn ks)).map (·.1))) ((a, copies U (List.ofFn ks)), ⟨copies U (List.ofFn ks), [], fun _ => none, 0, []⟩) =
    _ := e
  rw [e']
  exact (Law.map_bind (fun r : Output I × State P I => (r.1, (a, copies U (List.ofFn ks)), r.2)) _
    fun r : Output I × Held P I => l (r.2.1.1, r.1, r.2.2)).symm
theorem calls_firstC {o : Point I.PK P.b → Bool} {kH kC kO qI : ℕ} (m : Marks o kH kC kO) (hI : Bounded I qI) (n : ℕ) :
    (firstC P I n U).Calls o (n * (kH * qI)) :=
  Prog.Calls.sample_bind fun _ => Prog.Calls.bind_le (b := 0) (Prog.Calls.each fun _ => calls_onH m hI.1) (fun _ => trivial) le_rfl
theorem log_firstC (n : ℕ) : Leaves (fun y => y.2.2.log = []) (firstC P I n U) :=
  Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => rfl
theorem first_startC (n : ℕ) : Leaves (fun y => ∃ keys, y.2.2 = ⟨keys, [], fun _ => none, 0, []⟩) (firstC P I n U) :=
  leaves_seq _ fun _ => leaves_seq _ fun _ => ⟨_, rfl⟩

/-! ## Two messages with one digest -/
section Routed
variable {Q' Z β : Type} {R' : Q' → Type} {V : Z → Type}
variable (P I) in
def routedC (ν : (z : Z) → PMF (V z)) (r : (x : Point I.PK P.b) → Prog (Q' ⊕ Z) (Two R' V) x.Ans) (n U : ℕ)
    (l : Output I → Held P I → Code I.PK P.b β) : Layer ((Rho × Mat) × List I.PK) (Move.Reply (P := P) (I := I)) (Output I) Unit R' β :=
  { routed P I ν r n l with first := fun _ => (firstC P I n U).via r }
theorem profile_routedC (ν : (z : Z) → PMF (V z)) {r : (x : Point I.PK P.b) → Prog (Q' ⊕ Z) (Two R' V) x.Ans} (n : ℕ)
    (l : Output I → Held P I → Code I.PK P.b β) {o' : Q' → Bool} {c : ℕ → ℕ} (hr : ∀ x k, Hop.Weigh o' k (r x) (c k)) :
    (routedC P I ν r n U l).Profile Move.isOracle o' c := by
  intro x s hx
  cases x with
  | point x => exact ⟨r x, rfl, hr x⟩
  | _ => cases hx
theorem own_routedC (ν : (z : Z) → PMF (V z)) {r : (x : Point I.PK P.b) → Prog (Q' ⊕ Z) (Two R' V) x.Ans} {n qS w qI : ℕ}
    {l : Output I → Held P I → Code I.PK P.b β} {𝒜 : Nilas.Adversary P I} (giv : Given P I qS U w qI 𝒜) {c : Q' ⊕ Z → Bool}
    (hr : ∀ x, Law.Calls c (r x) 1) (hl : ∀ out s, out.sigs.length ≤ w → s.2.log.length ≤ qS →
      (l out s).Calls (fun _ => true) (2 + P.T * qI + w * 7 + (qS + 1) * 2)) :
    (routedC P I ν r n U l).Own Move.isOracle c 𝒜 (own P n qS w qI) := by
  have m := Marks.all (IK := I.PK) (b := P.b) fun _ => true
  have via {γ : Type} {p : Code I.PK P.b γ} {k : ℕ} (h : p.Calls (fun _ => true) k) : Law.Calls c (p.via r) k := by
    simpa using Hop.calls_via (k := 1) h.law fun x => by simpa using hr x
  intro i
  refine Hop.Pass.spends_up (Hop.spends_of (via (calls_firstC m giv.1 n)) (Plan.leaves_via (log_firstC n) r)) ?_ fun y j j' e e' =>
    Hop.Pass.mine_mono (mine_of (L := routedC P I ν r n U l) (fun s : Held P I => s.2.log.length) (·.sigs.length ≤ w)
      (w₀ := cost P.T 1 1 1 + 1 * qI) (N := qS) (fun x s hx => ?_) (fun out s h h' => via (hl out s h h'))
      (giv.2 y.1).2.2 (giv.2 y.1).1.law (by simp [e])) ?_
  · unfold own; nlinarith [Nat.zero_le (qS * P.T), Nat.zero_le (n * P.T), Nat.zero_le (w * qI), Nat.zero_le (qS * qI)]
  · refine Hop.spends_of (via (calls_step m giv.1 hx s)) (Plan.leaves_via (leaves_imp (log_step x s) fun y h => ?_) r)
    simpa [hx] using h
  · have : n * (1 * qI) + ((cost P.T 1 1 1 + 1 * qI) * qS + (2 + P.T * qI + w * 7 + (qS + 1) * 2)) ≤ own P n qS w qI := by
      unfold own cost; nlinarith [Nat.zero_le (qS * P.T), Nat.zero_le (n * P.T), Nat.zero_le (w * qI)]
    omega
end Routed
variable (P I) in
def clashGameC (n U : ℕ) : Game ((Rho × Mat) × List I.PK) (Move.Reply (P := P) (I := I)) (Output I) :=
  routedC P I Point.law (fun x => call (R := Two Nothing Point.Ans) (.inr x)) n U fun out s => clash P I (s.1.1, out, s.2)
theorem spreadC (n : ℕ) : Spread (clashGameC P I n U) isH head (1 / 2 ^ 512) := by
  intro z z' y' hz _ _
  cases z <;> cases hz
  exact head_mass _
theorem clash_leC {n qS w qI : ℕ} {𝒜 : Nilas.Adversary P I} (giv : Given P I qS U w qI 𝒜) {v : Gains}
    (hv : v.Bounds Move.isOracle 𝒜) : (clashGameC P I n U).chance 𝒜 ≤ v.collide 1 (own P n qS w qI) (1 / 2 ^ 512) := by
  obtain ⟨same, rest⟩ := Rule.collides plays fixes splits _ _ _ _ (clashGameC P I n U) Move.isOracle isH 𝒜
  refine le_trans ?_ (((rest v 1 (own P n qS w qI) (profile_routedC _ n _ fun x k => weigh_side x le_rfl) hv).1 _ head _
    (by positivity) (spreadC n)).1 (own_routedC _ giv (fun x => calls_one _) fun out s _ h => ?_))
  · rw [← same]
    refine on_le (V := Point.Ans) Point.law (fun _ s t => s = t) (fun g F F' h => avg_le_avg fun y _ => h y.1 y.2 _ rfl)
      (fun g x s t F F' e h => e ▸ avg_le_avg fun y _ => h y.1 y.2 _ rfl) (fun g out s t e => ?_) 𝒜
    subst e
    have e : raise ((clashGameC P I n U).last out s.1) = clash P I (s.1.1.1, out, s.1.2) := raise_lower _
    rw [e]
    exact logged_last g _ s.2 (fun _ h => @of_decide_eq_true _ (propDecidable _) h) fun _ h => @decide_eq_true _ (propDecidable _) h
  · have m := Marks.all (IK := I.PK) (b := P.b) fun _ => true
    exact Prog.Calls.bind_le (calls_certVouch m ..) (fun _ => Prog.Calls.bind (b := 0) (calls_apart m ..) fun _ => trivial)
      (by dsimp only; omega)
theorem collidesC {n qS w qI : ℕ} {𝒜 : Nilas.Adversary P I} {v : Rules} (giv : Given P I qS U w qI 𝒜) (hv : v.Bounds Move.isOracle 𝒜) :
    (real P I).prob (runC P I n U 𝒜 >>= passesIf P I (honest P I)) ≤
      (real P I).prob (runC P I n U 𝒜 >>= passesIf P I (honestApart P I)) + v.collide 1 (own P n qS w qI) (1 / 2 ^ 512) := by
  refine le_trans ?_ (add_le_add le_rfl (clash_leC (n := n) giv hv.1))
  have e : (clashGameC P I n U).chance 𝒜 = (lazy Point.law (runC P I n U 𝒜 >>= clash P I) (fun _ => none) true).toReal := by
    rw [run_playC]; exact chance_on ..
  have r (p : Code I.PK P.b Prop) :
      (real P I).prob p = (lazy Point.law ((fun e : Prop => decide e) <$> p) (fun _ => none) true).toReal := by
    rw [lazy_decide]; exact congrArg (fun t => (lazy Point.law t (fun _ => none) True).toReal) (via_self p)
  rw [e, r, r, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  simpa using lazy_le Point.law _ _ (runC P I n U 𝒜 >>= clash P I) 1 0 fun g => by
    simp only [fixed_bind, bind_true, one_mul, add_zero]
    rw [Hop.avg_eq_mean, Hop.avg_eq_mean, Hop.avg_eq_mean, ← mean_add]
    exact mean_mono _ fun x _ => fixed_split_passes g x

/-! ## Into the box -/
theorem among_eqC {n qS w : ℕ} {𝒜 : Nilas.Adversary P I} (hA : Nilas.Moves P I 𝒜 qS U w) :
    runC P I n U 𝒜 >>= passesIf P I (honestApart P I) = runC P I n U 𝒜 >>= passesIf P I (among P I U (Finset.range U)) := by
  have l : Leaves (fun x : (Rho × Mat) × Output I × State P I => Numbered x.2.2 ∧ x.2.2.next ≤ U) (runC P I n U 𝒜) :=
    leaves_seq _ fun a => leaves_seq _ fun keys => Hop.leaves_bind
      (via_leaves _ _ (serve_leaves a _ U _ ((hA _).2.1) fun ℓ h => by simp at h)) fun r hr => ⟨hr.1, by simpa using hr.2⟩
  refine seq_congr l fun x hx => ?_
  have e (v) : (∃ ℓ, WinningRun x.1 x.2.1 x.2.2 v ℓ) =
      (x.2.2.next ≤ U ∧ ∃ ℓ ∈ Finset.range U, WinningRun x.1 x.2.1 x.2.2 v ℓ) := by
    refine propext ⟨fun ⟨ℓ, h⟩ => ⟨hx.2, ℓ, ?_, h⟩, fun ⟨_, ℓ, _, h⟩ => ⟨ℓ, h⟩⟩
    obtain ⟨p, -, r, hr, -⟩ := h
    exact Finset.mem_range.2 ((hx.1 ℓ (by simp [hr])).trans_le hx.2)
  unfold passesIf honestApart among
  simp only [e]
theorem toEarlyC {n qS w qI : ℕ} {𝒜 : Nilas.Adversary P I} (giv : Given P I qS U w qI 𝒜) :
    (real P I).prob (runC P I n U 𝒜 >>= passesIf P I (honestApart P I)) ≤
      (Veiled.early (Handle P U) Seed Dig Pair (Label.Pd P.b)).chance ((toBoxC P I U n (Finset.range U)).run 𝒜) := by
  have l : (real P I).prob (runC P I n U 𝒜 >>= passesIf P I (among P I U (Finset.range U))) =
      (Game.on Point.law (firstC P I n U) (Plan.step P I) (verdict P I U (Finset.range U))).chance 𝒜 := by
    rw [chance_on]
    refine congrArg ENNReal.toReal ?_
    show lazy Point.law (Prog.via call (runC P I n U 𝒜 >>= passesIf P I (among P I U (Finset.range U)))) (fun _ => none) True = _
    rw [via_self, ← lazy_decide, map_eq_bind, LawfulMonad.bind_assoc, run_playC]; rfl
  rw [among_eqC giv.2, l, ← on_via (relabel P I) keep]
  refine le_trans ?_ (comp_on (toBoxC P I U n (Finset.range U)) _ _ _ _ 𝒜).ge
  refine on_le_until (V := Both P I) (bothLaw P I) (fun s : Held P I => s.2.Good ∧ U < s.2.next)
    (fun _ s (t : Held P I × Box P U) => s.2.Good ∧ ∃ C, Steps.Early.Inv C s.2 t.2 ∧ t.1 = (s.1, veil C s.2)) (fun g F F' h => ?_) (fun g x s b y hy => ?_)
    (fun g a s b => ?_) (fun g x s t F F' r nb z h => ?_) (fun g a s t r _ => ?_) 𝒜
  · rw [fixed_relabel]
    refine le_trans ?_ (le_of_eq (congrArg (avg · F') ((fixed_map g _ _).trans (congrArg _ (Steps.Early.boxed_code g _ _))).symm))
    refine le_trans ?_ ((Hop.avg_map ..).trans (Hop.avg_map ..)).ge
    refine avg_le_avg fun y hy => ?_
    obtain ⟨keys, e⟩ := fixed_leaves _ (first_startC n) y hy
    refine h y.1 y.2 _ ⟨?_, ∅, ?_, Prod.ext rfl ?_⟩ <;> rw [e]
    · exact fun _ _ n => by cases n
    · exact ⟨fun _ n => n.elim, fun _ n => (nomatch n), fun _ _ n => nomatch n⟩
    · exact congrArg (fun rs => State.mk keys [] rs 0 []) (funext fun ℓ => by simp [veilRuns])
  · rw [fixed_relabel] at hy
    obtain ⟨later, good⟩ := (fixed_leaves _ (leaves_step (onward_host x s.2)) y hy).2 b.1
    exact ⟨good, b.2.trans_le later.next⟩
  · rw [fixed_relabel, PMF.apply_eq_zero_iff]
    exact fun m => by cases fixed_leaves _ (verdict_over b.2 _ a) true m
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
    rw [fixed_relabel, ← verdict_veil (C := C)]
    refine le_of_eq (congrArg (fun p : PMF Bool => p true) ?_)
    refine Eq.symm ((fixed_bind g _ _).trans ((congrArg (PMF.bind · _) (Steps.Early.boxed_code g _ e)).trans ?_))
    rw [PMF.bind_map]
    refine Eq.trans (congrArg _ (funext fun b => ?_)) (PMF.bind_pure _)
    cases b <;> simp <;> rfl
theorem toBox_eqC (U n : ℕ) (runs : Finset ℕ) (𝒜 : Nilas.Adversary P I) : (toBoxC P I U n runs).run 𝒜 = fun _ =>
    (fun y => decide (after U runs y)) <$> aside Point.law ((firstC P I n U).via (routeOwn P I U) >>= fun y =>
      (𝒜 y.1).serve (boxHost P I U) y.2 >>= fun r => (before r.1 r.2).via (routeOwn P I U)) := by
  funext i
  rw [← aside_map]
  simp only [Layer.run, toBoxC, toBox, verdict_eq, Hop.via_map, _root_.map_bind]
  rfl

theorem guessesC (n : ℕ) (𝒜 : Nilas.Adversary P I) : (lateBox P U ∅).chance ((toBoxC P I U n (Finset.range U)).run 𝒜) ≤
    ∑ u ∈ Finset.range U, (lateBox P U ∅).chance ((toBoxC P I U n {u}).run 𝒜) := by
  simp only [toBox_eqC]
  refine box_union _ _ _ _ _ _ _ (fun u => after U {u}) fun y e => ?_
  obtain ⟨a, b, c, d, e, ℓ, hℓ, w⟩ := e
  exact ⟨ℓ, hℓ, a, b, c, d, e, ℓ, Finset.mem_singleton_self ℓ, w⟩
theorem boxCountsC {n qS w qI : ℕ} {𝒜 : Nilas.Adversary P I} (runs : Finset ℕ) (giv : Given P I qS U w qI 𝒜) :
    (toBoxC P I U n runs).Profile Move.isOracle Veiled.Call.isAsk (max · 1) ∧
    (toBoxC P I U n runs).Own Move.isOracle (onBelow Veiled.Call.isAsk) 𝒜 0 ∧
    Law.Calls Veiled.Call.counts ((toBoxC P I U n runs).run 𝒜 ()) ((P.T + 1) * qS) := by
  have fst : (firstC P I n U).Calls isCommit 0 := (calls_firstC marks_commit giv.1 n).mono (by simp)
  refine ⟨fun x s hx => ?_, ?_, ?_⟩
  · cases x with
    | point x =>
      refine ⟨route P I U x, rfl, fun k => ?_⟩
      cases x <;> first | exact weigh_side _ (le_max_right ..) | exact weigh_below rfl (le_max_left ..)
    | _ => cases hx
  · have sends : Sends Move.isOracle 𝒜 qS := fun i => (giv.2 i).1.law
    obtain ⟨own, -, -⟩ := owns _ _ _ _ _ _ _ _ (toBoxC P I U n runs) Move.isOracle (onBelow Veiled.Call.isAsk) 𝒜 qS sends
    simpa using own (fun _ => True) 0 ⟨fun _ => spends_of (calls_viaOwn marks_ask fst).law (leaves_true _),
      fun x s hx _ => spends_of (calls_boxHost marks_ask giv.1 hx s).law (leaves_true _),
      fun a s _ => (calls_viaOwn marks_ask (commit_verdict runs a s)).law⟩
  · refine Prog.Calls.law (calls_aside _ ?_)
    refine Prog.Calls.bind_le (a := 0) (b := (P.T + 1) * qS) (calls_viaOwn marks_counts fst) (fun y => ?_) (by simp)
    refine Prog.Calls.bind_le (a := (P.T + 1) * qS) (b := 0) (Prog.Calls.serve (o := fun x => !x.isOracle)
      (fun x s => ?_) (giv.2 y.1).1 y.2) (fun r => calls_viaOwn marks_counts (commit_verdict runs r.1 r.2)) le_rfl
    by_cases hx : x.isOracle
    · cases x with
      | point x => refine Prog.Calls.map ?_; cases x <;> exact ⟨le_rfl, fun _ => trivial⟩
      | _ => cases hx
    · exact (calls_boxHost marks_counts giv.1 hx s).mono (by simp [hx])

/-! ## The one-signer game -/
theorem toCore_eqC (n U u : ℕ) (𝒜 : Nilas.Adversary P I) : toCoreOn P I n U u 𝒜 = (coreLayerC P I n U u).run 𝒜 := by
  funext a
  unfold toCoreOn Layer.run coreLayerC coreLayer
  dsimp only
  congr 1
  rw [LawfulMonad.bind_assoc]
  refine congrArg (fun f => (each n fun _ => Prog.via (fun y => core P I (Move.hash y)) I.keygen) >>= f) (funext fun ks => ?_)
  rw [LawfulMonad.pure_bind]
  dsimp only
  rw [serve_const (fun c x d => coreHost P I U u c x d) a (𝒜 (a, List.map (fun x => x.1) (copies U (List.ofFn ks))))
    (Desk.start P I (copies U (List.ofFn ks)))]
  simp only [map_eq_bind_pure_comp, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, Function.comp]
  rfl

theorem profile_coreC (n U u : ℕ) :
    (coreLayerC P I n U u).Profile Move.isOracle ShortLived.Move.isHash (fun k => max k 2) := profile_core n U u
section Counts
variable {c : ShortLived.Move (Pad P.b) (Mat × Pad P.b) ⊕ Priv I.PK P.b → Bool} {kH kP kM qI : ℕ} (m : LowMarks c kH kP kM)
  (hI : Bounded I qI)
include m hI
theorem calls_coreFirstC (n U u a) : ((coreLayerC P I n U u).first a).Calls c (n * (kH * qI)) :=
  Prog.Calls.bind_le (b := 0) (Prog.Calls.each fun _ => Prog.Calls.via
    (fun y => (Prog.Calls.call (o := c) (.inl (.hash y))).mono (by simpa using m.hash y)) hI.1) (fun _ => trivial) le_rfl
/-- The layer's own calls under any such mark, for an adversary with at most `qS` messages. -/
theorem own_coreC (n U u) {𝒜 : Nilas.Adversary P I} {qS : ℕ} (h : ∀ i, (𝒜 i).Calls (!·.isOracle) qS) :
    (coreLayerC P I n U u).Own Move.isOracle c 𝒜 (n * (kH * qI) + coreCost P.T qI kH kP kM * qS) := by
  intro a
  refine Law.spends_of_calls (calls_coreFirstC m hI n U u a).law (Nat.le_add_right _ _) fun y j l =>
    Hop.Pass.mine_mono (mine_of (L := coreLayerC P I n U u) (fun _ => 0) (fun _ => True) (w₁ := 0) (N := qS)
      (fun x s hx => Hop.spends_of (calls_coreHost m hI U u s.1 hx s.2).map.law
        (leaves_imp (Hop.leaves_true _) fun _ _ => Nat.zero_le _))
      (fun _ _ _ _ => trivial) (Hop.leaves_true _) (h y.1).law (by simp)) (by omega)
end Counts
theorem leaves_toCoreC (n U u) {𝒜 : Nilas.Adversary P I} {w : ℕ} (h : ∀ i, Leaves (fun o => o.sigs.length ≤ w) (𝒜 i)) (a) :
    Leaves (fun r => r.2.length ≤ w) (toCoreOn P I n U u 𝒜 a) :=
  leaves_aside _ (Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (leaves_out (h _) _ _) fun _ h => h)
theorem coreRulesC {n qS w qI : ℕ} {𝒜 : Nilas.Adversary P I} {v : Rules} (giv : Given P I qS U w qI 𝒜) (hv : v.Bounds Move.isOracle 𝒜) (u : ℕ) :
    (v.under (fun k => max k 2) (own P n qS w qI)).Bounds ShortLived.Move.isHash (toCoreOn P I n U u 𝒜) ∧
    ∀ a, Leaves (fun r => r.2.length ≤ w) (toCoreOn P I n U u 𝒜 a) := by
  refine ⟨?_, leaves_toCoreC n U u fun i => (giv.2 i).2.2⟩
  rw [toCore_eqC]
  refine Hop.rulesPass _ _ _ _ _ _ _ _ (coreLayerC P I n U u) _ _ _ (profile_coreC n U u) ⟨((0, 0), Desk.start P I [])⟩ 𝒜 v _
    (fun a => Hop.Pass.spends_up (own_coreC lowMarks_H giv.1 n U u (fun i => (giv.2 i).1) a) ?_ fun _ _ _ e l =>
      Hop.Pass.mine_mono e (by omega)) hv
  unfold own coreCost; nlinarith [Nat.zero_le (qS * P.T), Nat.zero_le (n * P.T), Nat.zero_le ((w + P.T) * (12 + qI))]
theorem countsC {n q qS w qI : ℕ} {𝒜 : Nilas.Adversary P I} (hI : Bounded I qI) (hA : Counted P I 𝒜 q qS U w) (u : ℕ) :
    ShortLived.Plan.Counted (toCoreOn P I n U u 𝒜) (calls P n q qS w qI) w := by
  refine ⟨fun a => calls_aside _ ?_, leaves_toCoreC n U u fun i => (hA i).2.2.2⟩
  refine Prog.Calls.bind_le (Prog.Calls.each fun _ => Prog.Calls.via (k := 1) (fun _ => Prog.Calls.call_one _) hI.1)
    (fun ks => Prog.Calls.bind (b := 0) (Prog.Calls.serve_two (k := 1) (k' := coreCost P.T qI 1 0 0) (fun x d => ?_) (hA _).1
      (hA _).2.1 _) fun _ => trivial) ?_
  · split_ifs with h
    · cases x with
      | point x => rw [coreHost_point]; exact ((calls_answerG lowMarks_H d x).mono (by split_ifs <;> simp)).map
      | _ => cases h
    · exact calls_coreHost lowMarks_H hI U u a h d
  · unfold calls coreCost
    nlinarith [Nat.zero_le (qS * P.T), Nat.zero_le (n * P.T), Nat.zero_le ((w + P.T) * (12 + qI))]
theorem startsC {g : Table P I} {u : ℕ} (n : ℕ) (F : _ × Held P I × VBox P U → ℝ≥0∞) (F' : _ × ((Rho × Mat) × Desk P I) × CoreState P → ℝ≥0∞)
    (H : ∀ i s t, t.1.1 = s.1.1.1 ∧ t.2.1 = s.1.1.1 ∧ Match g (Exposed s.1.2) u s.1 s.2 t.1.2 t.2.2 → F (i, s) ≤ F' (i, t)) :
    avg (fixed g ((fun r => (r.1.1, r.1.2, r.2)) <$> ((firstC P I n U).via (routeOwn P I U)).serve
      (under Point.Ans (Veiled.lateHost (mine P U u))) ⟨[], fun _ => none, [], [], fun _ => none, False⟩)) F ≤
    avg (fixed (seenRight g) (second (coreFirst P) >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$>
      ((coreLayerC P I n U u).first y.1).serve (under Priv.Ans (coreStep P)) y.2)) F' := by
  have none' (ks) : (Desk.start P I ks).cells = fun _ => none := funext fun | (.share .., _) => rfl | (.nonce .., _) => rfl
  have r (a t) : right' g ((coreLayerC P I n U u).first a) t = (fixed (bare g) (each n fun _ => onH P I I.keygen)).map fun ks =>
      (((a, (copies U (List.ofFn ks)).map (·.1)), a, Desk.start P I (copies U (List.ofFn ks))), t) := by
    refine (Plan.right_bind g _ _ t).trans ?_
    rw [via_hash (Desk.start P I []), ← via_each, right_via, PMF.bind_map, none']
    rfl
  unfold right' at r
  rw [fixed_map, avg_map]
  refine (tracks_own g u (firstC P I n U) ⟨[], fun _ => none, [], [], fun _ => none, False⟩ _
    (fun y => F' (y.1, (y.2.1.1, Desk.start P I y.2.1.2), y.2.1.1, ⟨0, none, 0, fun _ => none⟩)) (fun _ b => b.elim)
    fun y a k => ?_).trans (le_of_eq ?_)
  · obtain ⟨m, L, rfl⟩ := k
    simp only [firstC, fixed_bind, PMF.mem_support_bind_iff, fixed_pure, PMF.mem_support_pure_iff] at m
    obtain ⟨a, -, ks, -, rfl⟩ := m
    refine H _ _ _ ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, fun _ _ e => (nomatch e), fun _ => rfl, fun _ _ e => (nomatch e), none' _,
      fun _ m => (nomatch m), fun _ _ _ _ e => (nomatch e), fun x _ _ e => ?_, fun _ _ _ m => (nomatch m),
      fun _ _ _ _ e => (nomatch e), fun _ => ⟨rfl, fun _ => rfl⟩, fun _ e => nomatch e⟩
    cases x <;> cases e
  · dsimp only
    simp only [fixed_map, fixed_bind, fixed_second, coreFirst, firstC, fixed_draw', fixed_pure, PMF.bind_bind, PMF.pure_bind,
      r, avg_bind', avg_pure]
    refine congrArg _ (funext fun a => Eq.symm ?_)
    exact (avg_map ..).trans (avg_map ..)
theorem fromLateC (n u : ℕ) (𝒜 : Nilas.Adversary P I) : (lateBox P U {h | h.1.val = u}).chance ((toBoxC P I U n {u}).run 𝒜) ≤
    ShortLived.chance (signer P) (toCoreOn P I n U u 𝒜) := by
  rw [toCore_eqC, core_chance, comp_on]
  refine le_trans ?_ (on_via (ν' := laws Point.law Veiled.Cell.law) (moved P I) (fun p => tables.1 _ _ _ _ _ _ _ (place P I)
    (cast' P I) p (place_injective P I) place_law) _ _ _ 𝒜).le
  refine (comp_on (toBoxC P I U n {u}) _ _ _ _ 𝒜).trans_le (on_le_until _ (fun s => s.2.lost ∨ Dead u s.1.2)
    (fun g s t => t.1.1 = s.1.1.1 ∧ t.2.1 = s.1.1.1 ∧ Match g (Exposed s.1.2) u s.1 s.2 t.1.2 t.2.2) (fun g F F' H => ?_)
    (fun g x s l y hy => ?_) (fun g out s l => ?_) (fun g x s t F F' R nl z H => ?_) (fun g out s t R nl => ?_) 𝒜)
  · exact (startsC n F F' H).trans (congrArg (avg · F') (fixed_moved g _)).ge
  · obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((fixed_map ..) ▸ hy :)
    exact l.imp (fun l => left_lost g u _ _ l z hz) fun l => left_leaves g u (stays_dead l x) _ z hz
  · refine not_not.1 fun n => ?_
    obtain ⟨nl, w⟩ := left_last out (fun _ => propDecidable _) n
    obtain ⟨-, r, hr, hp⟩ := l.resolve_left nl
    obtain ⟨-, -, -, p, ⟨-, -, -, -, np, -⟩, r', hr', rfl, -⟩ := win_facts _ w
    obtain rfl := Option.some.inj (hr.symm.trans hr')
    exact np hp
  · obtain ⟨s, b⟩ := s
    obtain ⟨⟨a, d⟩, a', st⟩ := t
    obtain ⟨rfl, rfl, R⟩ := R
    have k := follows_step R (fun k => nl (.inr k)) x (fun y => F (y.1.1, y.1.2, y.2))
      (fun y => F' (y.1.1, (s.1.1, y.1.2), y.2)) (fun y l => z _ _ l) fun y y' ⟨e1, e2, e3, m⟩ =>
        e1 ▸ H y.1.1 (y.1.2, y.2) ((_, y'.1.2), y'.2) ⟨e2.symm, e3.trans e2.symm, m⟩
    refine le_trans ?_ (congrArg (avg · F') (fixed_moved g _)).ge
    refine (congrArg (avg · F) (fixed_map ..)).trans_le (((avg_map ..).trans_le k).trans_eq ?_)
    refine ((congrArg (avg · F') (fixed_map ..)).trans ((avg_map ..).trans ?_)).symm
    exact (congrArg (avg · _) (Plan.right_map g _ _ _)).trans (avg_map ..)
  · obtain ⟨s, b⟩ := s
    obtain ⟨⟨a, d⟩, a', st⟩ := t
    obtain ⟨rfl, rfl, R⟩ := R
    refine le_trans ?_ (congrArg (· true) (fixed_moved g _)).ge
    refine (eq_or_ne _ 0).elim (fun e => e.trans_le zero_le) fun n => (PMF.coe_le_one ..).trans_eq ?_
    exact ((congrArg (· true) (fixed_second (seenRight g) _)).trans
      (core_wins R (left_last out (fun _ => propDecidable _) n).2)).symm
/-- The steps from an honest win down to the one-signer games. -/
theorem toCoresC {n qS w qI : ℕ} {𝒜 : Nilas.Adversary P I} {v : Rules} (giv : Given P I qS U w qI 𝒜) (bounds : v.Bounds Move.isOracle 𝒜) :
    let m := own P n qS w qI
    let root := √(∑ u ∈ Finset.range U, ShortLived.chance (signer P) (toCoreOn P I n U u 𝒜) +
      v.hideE 1 m (handles P U / 2 ^ 384) + v.factor 1 m (2 ^ 512) + m * handles P U / 2 ^ 512) +
      v.hideX 1 m (handles P U / 2 ^ 384)
    (real P I).prob (runC P I n U 𝒜 >>= passesIf P I (honest P I)) ≤
      2 * v.collide 1 m (1 / 2 ^ 512) + handles P U ^ 2 / 2 ^ 385 + root ^ 2 ∧ 0 ≤ root := by
  obtain ⟨prof, own₀, msgs⟩ := boxCountsC (n := n) (Finset.range U) giv
  have sends : Sends Move.isOracle 𝒜 qS := fun i => (giv.2 i).1.law
  obtain ⟨-, -, mono⟩ := owns _ _ _ _ _ _ _ _ (toBoxC P I U n (Finset.range U)) Move.isOracle (onBelow Veiled.Call.isAsk) 𝒜 qS sends
  obtain ⟨pass, -, -⟩ := passes _ _ _ _ _ _ _ _ (toBoxC P I U n (Finset.range U)) Move.isOracle Veiled.Call.isAsk _ prof
  set N := own P n qS w qI with hN
  have big : 2 * ((P.T + 1) * qS + 2) ≤ N := by
    rw [hN, own]; nlinarith [Nat.zero_le (n * (20 + 6 * P.T + qI)), Nat.zero_le ((w + P.T) * (12 + qI)),
      Nat.zero_le (qS * P.T), Nat.zero_le (qS * qI)]
  have ne : Nonempty (toBoxC P I U n (Finset.range U)).σ := ⟨(((0, 0), []), ⟨[], [], fun _ => none, 0, []⟩)⟩
  have under := pass ne 𝒜 v.toGains (N - 2 * ((P.T + 1) * qS + 2)) (mono _ _ (Nat.zero_le _) own₀) bounds.1
  have seeds : (Fintype.card Seed : ℝ) = 2 ^ 384 := by
    simpa only [ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat] using congrArg ENNReal.toReal card_Seed
  have digs : Fintype.card Dig = 2 ^ 512 := by exact_mod_cast card_Dig
  have hands : (Fintype.card (Handle P U) : ℝ) = handles P U := by simp [handles]
  obtain ⟨b, b'⟩ := Veiled.veiling (Handle P U) Label Seed Dig Pair (Label.Pd P.b) (2 ^ 512) _ (2 * ((P.T + 1) * qS + 2)) _ _
    (Nat.pow_pos two_pos) digs.ge msgs le_rfl under
  have e : 2 * ((P.T + 1) * qS + 2) + 1 * (N - 2 * ((P.T + 1) * qS + 2)) = N := by omega
  have e' : (2 : ℝ) * 2 ^ 384 = 2 ^ 385 := (pow_succ' 2 384).symm
  simp only [Gains.under, max_self, e, seeds, e', hands, Nat.cast_pow, Nat.cast_ofNat] at b b'
  have late : (lateBox P U ∅).chance ((toBoxC P I U n (Finset.range U)).run 𝒜) ≤
      ∑ u ∈ Finset.range U, ShortLived.chance (signer P) (toCoreOn P I n U u 𝒜) :=
    (guessesC n 𝒜).trans (Finset.sum_le_sum fun u _ =>
      (Veiled.deferring (Handle P U) Label Seed Dig Pair (Label.Pd P.b) {h | h.1.val = u} _).trans (fromLateC n u 𝒜))
  have h0 : 0 ≤ handles P U := mul_nonneg U.cast_nonneg (add_nonneg P.cap.cast_nonneg one_pos.le)
  have notes : (((P.T + 1) * qS : ℕ) : ℝ) * handles P U / 2 ^ 512 ≤ N * handles P U / 2 ^ 512 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) h0) (pow_pos two_pos 512).le
  have l := add_le_add (add_le_add (add_le_add late (le_refl (v.hideE 1 N (handles P U / 2 ^ 384))))
    (le_refl (v.factor 1 N (2 ^ 512)))) notes
  have r := b'.trans (add_le_add (Real.sqrt_le_sqrt l) le_rfl)
  have h2 := collidesC (n := n) giv bounds
  have h3 := toEarlyC (n := n) giv
  have h4 := root_mono l b'
  rw [← hN] at h2
  exact ⟨by linarith, r⟩

end Nilas.Leak
