import Ml87.Glaze.Centred.Game.Proof.Generated.ShiftCoreHash
import Ml87.Glaze.Centred.JointTest.Proof.Near
import Ml87.Glaze.Centred.JointTest.Proof.Fails
-- A copy of `Glaze.Centred.Game.Proof.Generated.ShiftCore` at the constants of ML-DSA-87.
/-! # The game on attempts under a shifted key: forgery and failure at the pick -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.KeyOnly Function Classical JointTest JointTest.Proof
open Common.Hop (play)
open scoped ENNReal
namespace Phases
variable {T : JointTest.Test} {α β : Type}

/-! ## The games in two phases -/
theorem core_phase (move : T.Known → Pair → T.Known) (N : JointTest.Test.Counts) (a : Rho × Mat) (d : T.Known × Pair)
    (v : α × Option Pair × CoreSt T → P Prop) (hv : ∀ x, v (x, none, (fun _ => none, 0), []) = pure False) (A : OnLate T α) :
    A.serve (coreHost T move N a d) (none, (fun _ => none, 0), []) >>= v =
      phase call (fun w => Key.pub (a, d.2 - w)) (pure False) (fun w B => B.serve (hostAll (T.signer (move d.1 w) (T.seen (move d.1 w)) N
        (pure (a, d.2 - w))) ⟨N.a, 64, 0⟩ (a, d.2 - w)) ((fun _ => none, 0), []) >>= fun r => v (r.1, some w, r.2)) A := by
  refine serve_phase _ _ id _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_ v hv A
  rintro w (x | c | u) s
  · rfl
  · rw [drop, serve_call]; rfl
  · rfl
theorem sim_phase (move' : T.Open → Pair → T.Open) (N : JointTest.Test.Counts) (A : Mover T (Bytes × Sig)) (o : T.Open) (a : Rho × Mat)
    (key : Pair → Common.Vec 8 Fq) : (forgerLate T move' N A o a key >>= fun r => r.1.elim (pure False) fun k => accepts call 75 k.pk r.2.1 r.2.2) =
      phase call (fun w => (a, key w)) (pure False) (fun w B => T.forger N (fun _ => B) (move' o w) (a, key w) >>= fun r =>
        accepts call 75 (Public.pk (a, key w)) r.1 r.2) (A a o) := by
  rw [forgerLate, bind_map_left]
  refine (serve_phase (rd := call) (pub := fun w => (a, key w)) _ _ (fun w => ((a, key w), move' o w))
    (fun w => simHost (T.bare (move' o w) N) (a, key w)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_ _ (fun _ => rfl) _).trans ?_
  · rintro w (x | c | u) s
    · rw [drop, serve_call, simHost, Functor.map_map]; rfl
    · rw [drop, serve_call]; rfl
    · rfl
  · refine congrArg (phase call _ _ · _) (funext₂ fun w B => ?_)
    rw [JointTest.Test.forger, toNma, bind_map_left]; rfl

/-! ## Players of the game on redrawn points -/
section Players
variable (F : Signer) (C : Caps) (A : KeyOnly.Forger F)
def player : Prog (Below F.Side) (Below.Ans F.Side) Bool := sample F.key >>= fun k => A.serve (relaying F C) (k, F.start, []) >>= fun r =>
  (fun b => decide (b ∧ F.valid r.2.2.1 ∧ r.1.1 ∉ r.2.2.2)) <$> accepts KeyOnly.look 75 r.2.1.pub.pk r.1.1 r.1.2
theorem odds_player (b : Bool) (g : Bytes → Out) :
    winning C g b (player F C A) = fixed (V := fun _ => Out) g (cond b (KeyOnly.written F C A) (KeyOnly.game F C A)) True := by
  cases b
  · exact played_false ..
  · exact played_true ..
def watcher (E : F.State → Prop) (k : Key) : Prog (Below F.Side) (Below.Ans F.Side) Bool :=
  A.serve (relaying F C) (k, F.start, []) >>= fun r => pure (decide (E r.2.2.1))
theorem odds_watcher (E : F.State → Prop) (k : Key) (b : Bool) (g : Bytes → Out) :
    winning C g b (watcher F C A E k) = fixed (V := fun _ => Out) g
      (cond b (A.serve (KeyOnly.writing F C k) (F.start, [], fun _ => none) >>= fun r => pure (E r.2.1))
        (A.serve (KeyOnly.host F C k) (F.start, []) >>= fun r => pure (E r.2.1))) True := by
  cases b <;> simp only [winning, watcher, Ladder.lawWith_bind, run_false, run_true, mean_bind, KeyOnly.mean_map', cond,
    Ladder.lawWith_pure, mean_pure, decide_eq_true_iff, fixed_bind, bind_true, fixed_pure, pure_true]
end Players

/-! ## One family of good keys -/
variable (t : T.Team → T.Entries → Chal → PMF (T.Toss × ℤ))
/-- The real game reads no tilted draw. -/
theorem real_over (N : JointTest.Test.Counts) (κ : T.Known) (k : Key) (C : Caps) (B : After T α) :
    Within 0 ((fun r => (r.1, carried (JointTest.Test.Slot.over t) r.2.1, r.2.2)) <$>
        B.serve (hostAll (T.signer κ (T.seen κ) N (pure k)) C k) ((fun _ => none, 0), []))
      ((B.via (JointTest.Test.carry t)).serve (hostAll ((T.retilt t).signer κ (T.seen κ) N (pure k)) C k) ((fun _ => none, 0), [])) := by
  have run := within_serve (H := hostAll (T.signer κ (T.seen κ) N (pure k)) C k)
    (H' := fun x s => (JointTest.Test.carry t x).serve (hostAll ((T.retilt t).signer κ (T.seen κ) N (pure k)) C k) s)
    (fun s => (carried (JointTest.Test.Slot.over t) s.1, s.2)) (fun s => Low N s.1.1) (fun s => owing N (fun _ => 0) s.1.1)
    (fun s => by simp [owing]) (fun x s low => by
      rcases x with x | u | ⟨a, x⟩
      · refine ⟨0, .of_eq ?_, leaves_seq (leaves_all _) fun _ _ => ⟨low, (zero_add _).le⟩⟩
        rw [JointTest.Test.carry, serve_call]; rfl
      · exact ⟨0, .refl _, low, (zero_add _).le⟩
      · obtain ⟨δ, w, l⟩ := route_over (F := id) t (JointTest.Test.Slot.over t) (fun _ => 0) (seen := (·.toSeen)) (seen' := (·.toSeen))
          (fun _ => rfl) (new := fun A => { team := A }) (new' := fun A => { team := A }) (fun _ => rfl) (fun _ => le_rfl)
          (no := JointTest.Test.Act.refuse) (no' := JointTest.Test.Act.refuse) (fun x => by cases x <;> rfl) (run := T.act κ k)
          (run' := (T.retilt t).act κ k)
          (fun x z _ => ⟨0, .of_eq (act_over t κ k x z), leaves_seq (leaves_all _) (f := pure) (fun _ _ => (add_zero _).le) |>
            fun h => by rwa [bind_pure] at h⟩) a x s.1 low
        refine ⟨δ, ?_, leaves_seq (leaves_served l _ _) fun r h => h⟩
        have := (w.serve (answerAll C k.pub.pk) s.2).map fun r => (r.1.1, r.1.2, r.2)
        rw [JointTest.Test.carry, serve_map, serve_call]
        simp only [serve_map, hostAll, Functor.map_map] at this ⊢
        exact this) B ((fun _ => none, 0), []) fun _ _ => rfl
  rw [← serve_via] at run
  exact run.mono (by simp [owing])
variable {t} {good : T.Known → Key → Prop} {n : Figures} (meets : JointTest.Test.Meets (T.retilt t) good n) (N : JointTest.Test.Counts)
include meets in
/-- From the game that opens every attempt to the game with the test on masses, for the other tilted draw. -/
theorem guarded_le {κ : T.Known} {k : Key} (hk : good κ k) (g : Bytes → Out) (B : After T α)
    {v : α × CoreSt T → P Prop} {v' : α × CoreSt (T.retilt t) → P Prop}
    (hv : ∀ r, fixed (V := fun _ => Out) g (v r) True ≤
      fixed (V := fun _ => Out) g (v' (r.1, carried (JointTest.Test.Slot.over t) r.2.1, r.2.2)) True) :
    fixed (V := fun _ => Out) g (B.serve (hostAll (T.signer κ (T.seen κ) N (pure k)) ⟨N.a, 64, 0⟩ k) ((fun _ => none, 0), []) >>= v) True ≤
      fixed (V := fun _ => Out) g ((B.via (JointTest.Test.carry t)).serve
        (KeyOnly.host ((T.retilt t).signer κ (T.seen κ) N (pure k)) (caps n N) k) ((fun _ => none, 0), []) >>= v') True := by
  have := (within_fixed ((real_over t N κ k ⟨N.a, 64, 0⟩ B).before v') g).1
  rw [bind_map_left, ENNReal.ofReal_zero, add_zero, hostAll_eq (T.retilt t) N _ _ _ (pure k) _ 0 (n.k / 2 ^ 7000), fixed_bind g (Prog.serve _ (B.via _) _)] at this
  rw [fixed_bind g (Prog.serve _ (B.via _) _), ← run_same g (fresh N meets κ (T.seen κ) (pure k)) hk]
  refine le_trans ?_ this
  rw [fixed_bind, fixed_bind]
  exact mean_mono _ fun r _ => hv r
theorem calls_carry {B : After T α} {q m : ℕ} (o : T.Open) (hq : Law.Calls Sum.isLeft B q) (hm : Law.Calls Sum.isRight B m) :
    Law.Calls Sum.isLeft (B.via (JointTest.Test.carry t)) q ∧ Law.Calls Sum.isRight (B.via (JointTest.Test.carry t)) m :=
  calls_over t (A := fun _ => B) (fun _ => ⟨hq, hm⟩) o
theorem fresh_le (hk : 0 ≤ n.k) (q m : ℕ) :
    ((q + m * (((caps n N).m + 2) * (64 * (N.L + 1) + 1)) + 4 : ℕ) : ℝ) * (caps n N).Q * (caps n N).ε ≤ freshTerm n N q m := by
  have : ((q + m * ((64 + 2) * (64 * (N.L + 1) + 1)) + 4 : ℕ) : ℝ) ≤ (q + 2 ^ 13 * (N.L + 2) * (m + 2) : ℕ) :=
    Nat.cast_le.2 (by ring_nf; omega)
  simp only [caps, freshTerm, ← mul_div_assoc]
  gcongr
  exact this.trans (by push_cast; norm_num)
variable {κ : Pair → T.Known} {k : Pair → Key} (hk : ∀ w, good (κ w) (k w)) {q m : ℕ}
include meets hk
theorem fails_at {ε : ℝ} (fails : ∀ κ k, good κ k → ∀ A, ∃ φ : T.Twist → Chal → ℝ≥0∞, ∀ c, Fit c →
      (∀ tw w, T.failing κ k A (T.watched A) tw c w ≤ .ofReal n.k * inside w * φ tw c) ∧
      mean (T.toss A) (fun ω => φ (T.twist A ω) c) ≤ .ofReal ε) (ok : Prop)
    {A : OnLate T α} (hq : Law.Calls Sum.isLeft A q) (hm : Law.Calls Sum.isRight A m) :
    law (phase call (fun w => (k w).pub) (pure False) (fun w B => B.serve (hostAll (T.signer (κ w) (T.seen (κ w)) N (pure (k w)))
      ⟨N.a, 64, 0⟩ (k w)) ((fun _ => none, 0), []) >>= fun r => pure ((∃ a z, r.2.1.1 a = some z ∧ z.FailedAtPick) ∧ ok)) A)
      (fun _ => none) True ≤ N.a * .ofReal (n.k ^ 2 * ε) + .ofReal (freshTerm n N q m) := by
  have h0 : 0 ≤ n.k := zero_le_one.trans meets.ranges.1
  let F (w) := (T.retilt t).signer (κ w) (T.seen (κ w)) N (pure (k w))
  let tr (w) (B : After T α) : KeyOnly.Forger (F w) := (fun _ => ([], ⟨[], 0, fun _ => false⟩)) <$> B.via (JointTest.Test.carry t)
  let E (w) (s : (F w).State) : Prop := ∃ a z, s.1 a = some z ∧ z.FailedAtPick
  have two := fresh_phase (pub := fun w => (k w).pub) (caps n N) (div_nonneg h0 (by positivity))
    (X := fun w B => watcher (F w) (caps n N) (tr w B) (E w) (k w)) (fun b g w B => odds_watcher _ _ _ _ _ b g) (e := 4)
    (fun w B q m hq hm => calls_relaying (F w) _ (light N _ _ _).step (calls_map _ (calls_carry (T.seen (κ w)) hq hm).1)
      (calls_map _ (calls_carry (T.seen (κ w)) hq hm).2) _ fun _ => trivial) hq hm
  refine (law_phase_le (fun g w B => ?_) A).trans (two.trans (add_le_add (law_phase_const (fun g w B => ?_) A)
    (ENNReal.ofReal_le_ofReal (fresh_le N h0 q m))))
  · simp only [cond, tr, serve_map, bind_map_left]
    refine guarded_le meets N (hk w) g B fun r => ?_
    rw [fixed_pure, fixed_pure, pure_true, pure_true]
    exact ind_mono fun ⟨⟨a, z, e, h⟩, _⟩ => ⟨a, z.over t, congrArg (Option.map _) e, h⟩
  · simp only [cond, fixed_bind, fixed_writing, bind_true, KeyOnly.mean_map', fixed_pure, pure_true]
    exact detached_le meets (hk w) _ _ _ _ (real_pick meets (hk w) _ (fails _ _ (hk w))) _
theorem forges_at (hL : 0 < N.L) {s c D : ℝ} (s0 : 0 ≤ s) (near : ∀ B e c, Fit c → statDist (t B e c) (T.tilted B e c) ≤ s)
    (hc : 0 ≤ c) (hD : 0 ≤ D) (line : ∀ x, 0 ≤ x → chain (stages n N) x ≤ c * x + D) (ok : Prop)
    {A : OnLate T (Bytes × Sig)} (hq : Law.Calls Sum.isLeft A q) (hm : Law.Calls Sum.isRight A m) :
    law (phase call (fun w => (k w).pub) (pure False) (fun w B => B.serve (hostAll (T.signer (κ w) (T.seen (κ w)) N (pure (k w)))
      ⟨N.a, 64, 0⟩ (k w)) ((fun _ => none, 0), []) >>= fun r => do
        pure ((← accepts call 75 (k w).pub.pk r.1.1 r.1.2) ∧ r.1.1 ∉ r.2.2 ∧ ok)) A) (fun _ => none) True ≤
      .ofReal c * (law (phase call (fun w => (k w).pub) (pure False) (fun w B => T.forger N (fun _ => B) (T.seen (κ w)) (k w).pub >>= fun r =>
        accepts call 75 (k w).pub.pk r.1 r.2) A) (fun _ => none) True +
        .ofReal (N.a * s + (q + 2 ^ 8 * (N.L + 2) * m + 4) ^ 2 / 2 ^ 513)) + .ofReal (D + freshTerm n N q m) := by
  have h0 : 0 ≤ n.k := zero_le_one.trans meets.ranges.1
  have f0 : 0 ≤ freshTerm n N q m := by unfold freshTerm; positivity
  let F (w) := (T.retilt t).signer (κ w) (T.seen (κ w)) N (pure (k w))
  let tr (w) (B : After T (Bytes × Sig)) : KeyOnly.Forger (F w) := B.via (JointTest.Test.carry t)
  have two := fresh_phase (pub := fun w => (k w).pub) (caps n N) (div_nonneg h0 (by positivity))
    (X := fun w B => player (F w) (caps n N) (tr w B)) (fun b g w B => odds_player _ _ _ b g) (e := 4)
    (fun w B q m hq hm _ _ => calls_relaying (F w) _ (light N _ _ _).step (calls_carry (T.seen (κ w)) hq hm).1
      (calls_carry (T.seen (κ w)) hq hm).2 _ fun _ => (Prog.Calls.accepts calls_look ..).map) hq hm
  have four := (shows_phase (pub := fun w => (k w).pub) (fun w B => shows_meeting (F w) (tr w B) (k w).pub) A).le
    (calls_phase (fun x => Prog.Calls.call_one x) (fun w B q m hq hm => calls_meeting _ (light N _ _ _).sim
      (calls_carry (T.seen (κ w)) hq hm).1 (calls_carry (T.seen (κ w)) hq hm).2) hq hm)
  have three := law_phase (pub := fun w => (k w).pub) (go := fun w B => KeyOnly.written (F w) (caps n N) (tr w B))
    (go₁ := fun w B => T.forger N (fun _ => B) (T.seen (κ w)) (k w).pub >>= fun r => accepts call 75 (k w).pub.pk r.1 r.2)
    (go₂ := fun w B => meeting (F w) (tr w B) (k w).pub) (c := .ofReal c) (D := .ofReal c * .ofReal (N.a * s) + .ofReal D)
    (fun g w B => by
      have h := (close N meets hL (κ w) (pure (k w)) (fun ct => g (List.ofFn ct)) (k w) (KeyOnly.around g (F w) (k w).pub.pk (tr w B))
        (hk w)).trans (line _ ENNReal.toReal_nonneg)
      rw [sim_eq] at h
      have e : simHost (F w) (k w).pub = simHost ((T.retilt t).bare (T.seen (κ w)) N) (k w).pub := by funext x s; cases x <;> rfl
      have h' := wins_le (F := F w) (tr w B) (k w).pub g
      have h'' := (within_fixed ((forger_over s0 near N (fun _ => B) (T.seen (κ w)) (k w).pub).before fun r =>
        accepts call 75 (k w).pub.pk r.1 r.2) g).2
      rw [toNma, e] at h'
      rw [fixed_written]
      refine (mean_pure ..).le.trans ((ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (measure_le_one ..))).ge.trans
        ((ENNReal.ofReal_le_ofReal h).trans ?_))
      rw [ENNReal.ofReal_add (by positivity) hD, ENNReal.ofReal_mul hc, ENNReal.ofReal_toReal (mean_ind_ne_top _ _), ← add_assoc, ← mul_add,
        add_right_comm]
      gcongr
      exact h'.trans (add_le_add_left h'' _)) A
  have e : ((q + m * (4 * (64 * (N.L + 1) + 1)) + 3 : ℕ) + 1 : ℝ) ≤ q + 2 ^ 8 * (N.L + 2) * m + 4 := by
    have : q + m * (4 * (64 * (N.L + 1) + 1)) + 3 + 1 ≤ q + 2 ^ 8 * (N.L + 2) * m + 4 := by nlinarith
    exact_mod_cast this
  refine (law_phase_le (fun g w B => ?_) A).trans (two.trans ((add_le_add three (ENNReal.ofReal_le_ofReal (fresh_le N h0 q m))).trans ?_))
  · refine (guarded_le meets N (hk w) g B (v' := fun r => do pure ((← accepts call 75 (k w).pub.pk r.1.1 r.1.2) ∧ True ∧ r.1.1 ∉ r.2.2))
      fun r => ?_).trans (le_of_eq_of_le (by rfl) (congrFun (congrArg DFunLike.coe (PMF.pure_bind (k w) _)) True).ge)
    simp only [fixed_bind, fixed_accepts (fixed_call g), PMF.pure_bind, fixed_pure, pure_true]
    exact ind_mono fun h => ⟨h.1, trivial, h.2.1⟩
  · rw [ENNReal.ofReal_add hD f0, ENNReal.ofReal_add (by positivity) (by positivity), ← add_assoc, ← add_assoc, ← add_assoc, ← mul_add,
      add_right_comm _ _ (ENNReal.ofReal (N.a * s))]
    gcongr
    exact four.trans (ENNReal.ofReal_le_ofReal (by gcongr))
omit meets hk
/-- The mean over matrix and deal. -/
theorem average_le {A B : Type} {u : PMF A} {μ : PMF B} {G X : A → B → ℝ≥0∞} {even : A → Prop} {c e D b : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e)
    (hD : 0 ≤ D) (hG : ∀ a d, G a d ≤ 1) (hX : ∀ a d, X a d ≤ 1) (rare : (mean u fun a => ind ¬ even a).toReal ≤ b)
    (h : ∀ a, even a → ∀ d ∈ μ.support, G a d ≤ .ofReal c * (X a d + .ofReal e) + .ofReal D) :
    (mean u fun a => mean μ (G a)).toReal ≤ c * ((mean u fun a => mean μ (X a)).toReal + e) + D + b := by
  have top : mean u (fun a => mean μ (X a)) ≠ ⊤ := mean_ne_top _ fun a => mean_le_one _ (hX a)
  have x0 : 0 ≤ (mean u fun a => mean μ (X a)).toReal := ENNReal.toReal_nonneg
  refine (toReal_le_add (b := .ofReal _) ENNReal.ofReal_ne_top (mean_ind_ne_top _ _) ?_).trans
    (add_le_add (ENNReal.toReal_ofReal (by positivity)).le rare)
  refine (mean_le_add_bad u (fun a => mean_le_one _ (hG a)) fun a _ ha => mean_mono μ (h a (not_not.1 ha))).trans (le_of_eq ?_)
  simp only [mean_add, mean_mul, mean_const]
  rw [ENNReal.ofReal_add (by positivity) hD, ENNReal.ofReal_mul hc, ENNReal.ofReal_add x0 he, ENNReal.ofReal_toReal top]
end Phases
open Phases

theorem failsLate : FailsLate := by
  intro T move move' t β good n N deal pass α A q m ε meets moves calls hε fails
  obtain ⟨even, rare, fine⟩ := moves.good
  have h0 : 0 ≤ n.k := zero_le_one.trans meets.ranges.1
  have f0 : 0 ≤ freshTerm n N q m := by unfold freshTerm; positivity
  have := average_le (μ := deal) (X := fun _ _ => 0) (c := 0) (e := 0) (D := N.a * (n.k ^ 2 * ε) + freshTerm n N q m)
    (G := fun a d => law ((A a (T.seen d.1)).serve (coreHost T move N a d) (none, (fun _ => none, 0), []) >>= fun r =>
      pure ((∃ a z, r.2.2.1.1 a = some z ∧ z.FailedAtPick) ∧ pass d)) (fun _ => none) True) le_rfl le_rfl (by positivity)
    (fun _ _ => PMF.coe_le_one ..) (fun _ _ => zero_le_one) rare fun a ha d hd => by
      rw [core_phase move N a d _ fun _ => congrArg pure (by simp), ENNReal.ofReal_zero, zero_mul, zero_add]
      by_cases ok : pass d
      · rw [ENNReal.ofReal_add (by positivity) f0, ENNReal.ofReal_mul (Nat.cast_nonneg N.a), ENNReal.ofReal_natCast]
        exact fails_at meets N (fun w => fine a d hd w ha ok) fails _ (calls ..).1 (calls ..).2
      · refine law_phase_const (fun g w B => ?_) _
        simp only [ok, and_false, fixed_bind, bind_true, fixed_false, mean_const, zero_le]
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring)))
  exact congrArg ENNReal.toReal (mean_congr _ fun a _ => mean_congr deal fun d _ =>
    congrArg (law · (fun _ => none) True) (Law.bind_assoc (Prog.serve _ (A _ _) _) ..))
theorem forgesLate : ForgesLate := by
  intro T move move' t s β good n N deal pass A q m meets s0 near hL moves calls
  obtain ⟨even, rare, fine⟩ := moves.good
  have h0 : 0 ≤ n.k := zero_le_one.trans meets.ranges.1
  have f0 : 0 ≤ freshTerm n N q m := by unfold freshTerm; positivity
  set e : ℝ := (q + 2 ^ 8 * (N.L + 2) * m + 4) ^ 2 / 2 ^ 513 with he
  set x := keyOnlyLate (deal.map fun d => (T.seen d.1, d.2)) (forgerLate T move' N A) with hx
  have e0 : 0 < e := by positivity
  have x0 : 0 ≤ x := ENNReal.toReal_nonneg
  obtain ⟨-, -, c, D, hc, hD, line, touch⟩ := tangent (stages_ok N meets hL) (y := x + N.a * s + e) (by positivity)
  have := average_le (μ := deal) (c := c) (e := N.a * s + e) (D := D + freshTerm n N q m)
    (G := fun a d => law ((A a (T.seen d.1)).serve (coreHost T move N a d) (none, (fun _ => none, 0), []) >>= fun r =>
      r.2.1.elim (pure False) fun w => do
        pure ((← accepts call 75 (Key.pub (a, d.2 - w)).pk r.1.1 r.1.2) ∧ r.1.1 ∉ r.2.2.2 ∧ pass d)) (fun _ => none) True)
    (X := fun a d => law (forgerLate T move' N A (T.seen d.1) a (fun w => image a.2 (d.2 - w)) >>= fun r =>
      r.1.elim (pure False) fun k => accepts call 75 k.pk r.2.1 r.2.2) (fun _ => none) True) hc (by positivity) (by positivity)
    (fun _ _ => PMF.coe_le_one ..) (fun _ _ => PMF.coe_le_one ..) rare fun a ha d hd => by
      rw [core_phase move N a d _ fun _ => rfl, sim_phase]
      by_cases ok : pass d
      · simp only [← moves.seen]
        exact forges_at meets N (fun w => fine a d hd w ha ok) hL s0 near hc hD line _ (calls ..).1 (calls ..).2
      · refine (law_phase_const (D := 0) (fun g w B => ?_) _).trans zero_le
        simp only [ok, and_false, Option.elim, fixed_bind, bind_true, fixed_false, mean_const, le_refl]
  have : forgeryLate T move N deal pass A ≤ c * (x + (N.a * s + e)) + (D + freshTerm n N q m) + β := by
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (congrArg (fun y => c * (y + (N.a * s + e)) + (D + freshTerm n N q m) + β) ?_)))
    · exact congrArg ENNReal.toReal (mean_congr _ fun a _ => mean_congr deal fun d _ =>
        congrArg (law · (fun _ => none) True) (Law.bind_assoc (Prog.serve _ (A _ _) _) ..))
    · symm
      exact congrArg ENNReal.toReal (mean_congr _ fun a _ => mean_map deal (fun d => (T.seen d.1, d.2)) _)
  simp only [stages, chain, Real.rpow_one, add_zero] at touch
  linarith
end Glaze.Game.Generated
