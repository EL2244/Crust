import Ml87.Nilas.Proof.Twins
import Ml87.Nilas.Proof.BoxKeys
-- A copy of `Nilas.Proof.TwinsBox` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # From the game to the late box, with no twins -/
noncomputable section
namespace Nilas.U
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps Nilas.Plan.Early Nilas.Steps.Early
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ}

variable (P I U) in
/-- The layer `Nilas.Steps.toBox`, with the verdict that excludes twins. -/
def toBoxApart (n : ℕ) : Layer ((Rho × Mat) × List I.PK) (Move.Reply (P := P) (I := I)) (Output I) Unit (BoxReply P U) Bool :=
  ⟨Held P I, Point I.PK P.b, Point.Ans, Point.law, fun _ => (Plan.first P I n).via (routeOwn P I U), boxHost P I U,
    fun out s => (verdictApart P I U out s).via (routeOwn P I U)⟩
theorem apart_over {s : Held P I} (h : U < s.2.next) (out : Output I) : Leaves (· = false) (verdictApart P I U out s) :=
  Leaves.map _ ((before_state out s).mono fun _ e => decide_eq_false fun c => not_le.2 h (e ▸ c.1.2.2.2.2.1))
theorem apart_veil (C : Set ℕ) (out : Output I) (s : Held P I) :
    verdictApart P I U out (s.1, veil C s.2) = verdictApart P I U out s := by
  have e (ℓ) {X : Committee I.PK → Dig → Option Opened → Prop} :
      (∃ r, (veil C s.2).runs ℓ = some r ∧ X r.L r.h r.opened) ↔ ∃ r, s.2.runs ℓ = some r ∧ X r.L r.h r.opened := by
    show (∃ r, veilRuns C s.2.runs ℓ = some r ∧ _) ↔ _
    unfold veilRuns
    split_ifs
    · rfl
    · cases s.2.runs ℓ <;> simp [blankRun]
  have form (G : State P I) : Twins G ↔ ∃ ℓ ℓ' r, G.runs ℓ = some r ∧ ∃ r', G.runs ℓ' = some r' ∧
      ((r.h = r'.h ∧ r.L ≠ r'.L) ∨ ∃ o o', r.opened = some o ∧ r'.opened = some o' ∧ o.kid = o'.kid ∧ r.h ≠ r'.h) :=
    ⟨fun ⟨ℓ, ℓ', r, r', a, b, c⟩ => ⟨ℓ, ℓ', r, a, r', b, c⟩, fun ⟨ℓ, ℓ', r, a, r', b, c⟩ => ⟨ℓ, ℓ', r, r', a, b, c⟩⟩
  have t : Twins (veil C s.2) ↔ Twins s.2 := by
    rw [form, form]
    refine exists_congr fun ℓ => exists_congr fun ℓ' => (e ℓ (X := fun L h o => ∃ r', (veil C s.2).runs ℓ' = some r' ∧
      ((h = r'.h ∧ L ≠ r'.L) ∨ ∃ k o', o = some k ∧ r'.opened = some o' ∧ k.kid = o'.kid ∧ h ≠ r'.h))).trans
      (exists_congr fun r => and_congr_right fun _ => e ℓ' (X := fun L h o =>
        (r.h = h ∧ r.L ≠ L) ∨ ∃ k o', r.opened = some k ∧ o = some o' ∧ k.kid = o'.kid ∧ r.h ≠ h))
  have l (h L) : Lists (veil C s.2) h L ↔ Lists s.2 h L := by
    have form (G : State P I) : Lists G h L ↔ ∀ ℓ, ¬ ∃ r, G.runs ℓ = some r ∧ r.h = h ∧ r.L ≠ L := by simp [Lists]
    rw [form, form]
    exact forall_congr' fun ℓ => not_congr (e ℓ (X := fun L' h' _ => h' = h ∧ L' ≠ L))
  have w (v ℓ) : WinningRun s.1.1 out (veil C s.2) v ℓ = WinningRun s.1.1 out s.2 v ℓ := by
    refine propext (exists_congr fun p => and_congr Iff.rfl ?_)
    show (∃ r, veilRuns C s.2.runs ℓ = some r ∧ _) ↔ _
    unfold veilRuns FinishedOn
    split_ifs
    · rfl
    · cases s.2.runs ℓ <;> simp [blankRun, Run.vouch]
  have all (a v p d) : afterApart U ((out, s.1, veil C s.2), a, v, p, d) = afterApart U ((out, s), a, v, p, d) := by
    simp only [afterApart, after, t, l, w]; rfl
  simp only [verdictApart, before, _root_.map_bind, map_pure, all]
  rfl
theorem commit_apart (out : Output I) (s : Held P I) : (verdictApart P I U out s).Calls isCommit 0 := by
  have hash := (marks_commit (IK := I.PK) (b := P.b)).hash
  exact Prog.Calls.map (Prog.Calls.bind (b := 0) (Prog.Calls.bind (b := 0)
    ((calls_mapM (c := 0) fun _ _ => (Prog.Calls.accepts hash ..).mono (by simp)).mono (by simp)) fun _ => trivial) fun _ =>
    Prog.Calls.bind (b := 0) (calls_certVouch marks_commit ..) fun _ => Prog.Calls.bind (b := 0)
      ((calls_mapM (c := 0) fun _ _ => ((Prog.Calls.recompute hash ..).mono (by simp)).map).mono (by simp)) fun _ =>
      Prog.Calls.bind (b := 0) ((calls_apart marks_commit ..).mono (by simp)) fun _ => trivial)
theorem real_on {n qS w qI : ℕ} {𝒜 : Adversary P I} (giv : Given P I qS U w qI 𝒜) :
    (real P I).prob (run P I n 𝒜 >>= passesIf P I (honestApart P I)) =
      (Game.on Point.law (Plan.first P I n) (Plan.step P I) (verdict P I U (Finset.range U))).chance 𝒜 := by
  rw [among_eq giv.2, chance_on]
  refine congrArg ENNReal.toReal ?_
  show lazy Point.law (Prog.via call (run P I n 𝒜 >>= passesIf P I (among P I U (Finset.range U)))) (fun _ => none) True = _
  rw [via_self, ← lazy_decide, map_eq_bind, LawfulMonad.bind_assoc, run_play]; rfl
variable (P I U) in
theorem toEarlyApart (n : ℕ) (𝒜 : Adversary P I) :
    (Game.on Point.law (Plan.first P I n) (Plan.step P I) (verdictApart P I U)).chance 𝒜 ≤
      (Veiled.early (Handle P U) Seed Dig Pair (Label.Pd P.b)).chance ((toBoxApart P I U n).run 𝒜) := by
  rw [← on_via (relabel P I) keep]
  refine le_trans ?_ (comp_on (toBoxApart P I U n) _ _ _ _ 𝒜).ge
  refine on_le_until (V := Both P I) (bothLaw P I) (fun s : Held P I => s.2.Good ∧ U < s.2.next)
    (fun _ s (t : Held P I × Steps.Early.Box P U) => s.2.Good ∧ ∃ C, Steps.Early.Inv C s.2 t.2 ∧ t.1 = (s.1, veil C s.2)) (fun g F F' h => ?_) (fun g x s b y hy => ?_)
    (fun g a s b => ?_) (fun g x s t F F' r nb z h => ?_) (fun g a s t r _ => ?_) 𝒜
  · rw [fixed_relabel]
    refine le_trans ?_ (le_of_eq (congrArg (avg · F') ((fixed_map g _ _).trans (congrArg _ (Steps.Early.boxed_code g _ _))).symm))
    refine le_trans ?_ ((Hop.avg_map ..).trans (Hop.avg_map ..)).ge
    refine avg_le_avg fun y hy => ?_
    obtain ⟨keys, e⟩ := fixed_leaves _ (Early.first_start n) y hy
    refine h y.1 y.2 _ ⟨?_, ∅, ?_, Prod.ext rfl ?_⟩ <;> rw [e]
    · exact fun _ _ n => by cases n
    · exact ⟨fun _ n => n.elim, fun _ n => (nomatch n), fun _ _ n => nomatch n⟩
    · exact congrArg (fun rs => State.mk keys [] rs 0 []) (funext fun ℓ => by simp [veilRuns])
  · rw [fixed_relabel] at hy
    obtain ⟨later, good⟩ := (fixed_leaves _ (leaves_step (onward_host x s.2)) y hy).2 b.1
    exact ⟨good, b.2.trans_le later.next⟩
  · rw [fixed_relabel, PMF.apply_eq_zero_iff]
    exact fun m => by cases fixed_leaves _ (apart_over b.2 a) true m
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
    rw [fixed_relabel, ← apart_veil C]
    refine le_of_eq (congrArg (fun p : PMF Bool => p true) ?_)
    refine Eq.symm ((fixed_bind g _ _).trans ((congrArg (PMF.bind · _) (Steps.Early.boxed_code g _ e)).trans ?_))
    rw [PMF.bind_map]
    refine Eq.trans (congrArg _ (funext fun b => ?_)) (PMF.bind_pure _)
    cases b <;> simp <;> rfl
theorem boxCountsApart {n qS w qI : ℕ} {𝒜 : Adversary P I} (giv : Given P I qS U w qI 𝒜) :
    (toBoxApart P I U n).Profile Move.isOracle Veiled.Call.isAsk (max · 1) ∧
    (toBoxApart P I U n).Own Move.isOracle (onBelow Veiled.Call.isAsk) 𝒜 0 ∧
    Law.Calls Veiled.Call.counts ((toBoxApart P I U n).run 𝒜 ()) ((P.T + 1) * qS) := by
  have fst : (Plan.first P I n).Calls isCommit 0 := (calls_first marks_commit giv.1 n).mono (by simp)
  refine ⟨fun x s hx => ?_, ?_, ?_⟩
  · cases x with
    | point x =>
      refine ⟨route P I U x, rfl, fun k => ?_⟩
      cases x <;> first | exact weigh_side _ (le_max_right ..) | exact weigh_below rfl (le_max_left ..)
    | _ => cases hx
  · have sends : Sends Move.isOracle 𝒜 qS := fun i => (giv.2 i).1.law
    obtain ⟨own, -, -⟩ := owns _ _ _ _ _ _ _ _ (toBoxApart P I U n) Move.isOracle (onBelow Veiled.Call.isAsk) 𝒜 qS sends
    simpa using own (fun _ => True) 0 ⟨fun _ => spends_of (calls_viaOwn marks_ask fst).law (leaves_true _),
      fun x s hx _ => spends_of (calls_boxHost marks_ask giv.1 hx s).law (leaves_true _),
      fun a s _ => (calls_viaOwn marks_ask (commit_apart a s)).law⟩
  · refine Prog.Calls.law (calls_aside _ ?_)
    refine Prog.Calls.bind_le (a := 0) (b := (P.T + 1) * qS) (calls_viaOwn marks_counts fst) (fun y => ?_) (by simp)
    refine Prog.Calls.bind_le (a := (P.T + 1) * qS) (b := 0) (Prog.Calls.serve (o := fun x => !x.isOracle)
      (fun x s => ?_) (giv.2 y.1).1 y.2) (fun r => calls_viaOwn marks_counts (commit_apart r.1 r.2)) le_rfl
    by_cases hx : x.isOracle
    · cases x with
      | point x => refine Prog.Calls.map ?_; cases x <;> exact ⟨le_rfl, fun _ => trivial⟩
      | _ => cases hx
    · exact (calls_boxHost marks_counts giv.1 hx s).mono (by simp [hx])
/-- The steps down to the late box, with any bound `X` on the game there. -/
theorem toLateApart (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (n qS U w qI : ℕ) (𝒜 : Adversary P I) (v : Rules)
    (giv : Given P I qS U w qI 𝒜) (bounds : v.Bounds Move.isOracle 𝒜) {X : ℝ}
    (late : (lateBox P U ∅).chance ((toBoxApart P I U n).run 𝒜) ≤ X) :
    chance P I n 𝒜 ≤ outside P I n w 𝒜 + 3 * v.collide 1 (own P n qS w qI) (1 / 2 ^ 512) + handles P U ^ 2 / 2 ^ 385 +
      (√(X + v.hideE 1 (own P n qS w qI) (handles P U / 2 ^ 384) + v.factor 1 (own P n qS w qI) (2 ^ 512) +
        own P n qS w qI * handles P U / 2 ^ 512) + v.hideX 1 (own P n qS w qI) (handles P U / 2 ^ 384)) ^ 2 := by
  obtain ⟨prof, own₀, msgs⟩ := boxCountsApart giv
  have sends : Sends Move.isOracle 𝒜 qS := fun i => (giv.2 i).1.law
  obtain ⟨-, -, mono⟩ := owns _ _ _ _ _ _ _ _ (toBoxApart P I U n) Move.isOracle (onBelow Veiled.Call.isAsk) 𝒜 qS sends
  obtain ⟨pass, -, -⟩ := passes _ _ _ _ _ _ _ _ (toBoxApart P I U n) Move.isOracle Veiled.Call.isAsk _ prof
  set N := own P n qS w qI with hN
  have big : 2 * ((P.T + 1) * qS + 2) ≤ N := by
    rw [hN, own]; nlinarith [Nat.zero_le (n * (20 + 6 * P.T + qI)), Nat.zero_le ((w + P.T) * (12 + qI)),
      Nat.zero_le (qS * P.T), Nat.zero_le (qS * qI)]
  have ne : Nonempty (toBoxApart P I U n).σ := ⟨(((0, 0), []), ⟨[], [], fun _ => none, 0, []⟩)⟩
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
  have h0 : 0 ≤ handles P U := mul_nonneg U.cast_nonneg (add_nonneg P.cap.cast_nonneg one_pos.le)
  have notes : (((P.T + 1) * qS : ℕ) : ℝ) * handles P U / 2 ^ 512 ≤ N * handles P U / 2 ^ 512 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) h0) (pow_pos two_pos 512).le
  have l := add_le_add (add_le_add (add_le_add late (le_refl (v.hideE 1 N (handles P U / 2 ^ 384))))
    (le_refl (v.factor 1 N (2 ^ 512)))) notes
  have h1 := splits P I n qS U w qI 𝒜 giv
  have h2 := collides P I n qS U w qI 𝒜 v giv bounds
  have h3 := (real_on giv).trans_le ((twins_le giv bounds.1).trans (add_le_add (toEarlyApart P I U n 𝒜) le_rfl))
  have h4 := root_mono l b'
  rw [← hN] at h2 h3
  linarith

end Nilas.U
