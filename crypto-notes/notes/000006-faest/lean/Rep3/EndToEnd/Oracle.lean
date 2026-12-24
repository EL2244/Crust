import Rep3.EndToEnd.OracleForger
import Rep3.EndToEnd.Final
import Rep3.EndToEnd.AdaptiveSanity
import Potluck.BlackBox.Threshold
import Potluck.BlackBox.PredTables
/-! The theorems of `Spec/FromOrdinary.lean`. (`oraclesStayOutside` is in `OracleGame.lean`.) -/
namespace Faest.Rep3.E2E
open Prog hiding pure bind
open BlackBox Scenario
namespace Oracle
variable (D : Scenario) (M : Simulation D.C) (strong : Bool) (A : OracleAdversary D.C)

abbrev world (H : Hash D.C.P.M) : Scenario := under D (merge D.H H)
abbrev fixed (H : Hash D.C.P.M) : Adversary D.C := fun start => fixing (merge D.H H) (A start)

theorem samples_experiment : Samples D.H (fun H => (world D H).experiment strong (fixed D A H)) (D.oracleExperiment strong A) := by
  have := Samples.run (H₀ := D.H) ⟨D.oraclePlay strong A, fun _ => rfl, rfl⟩ (keys D.C) []
  simpa only [experiment_eq (agree_merge D.H _), simulate_bind, simulate_pure, bind_assoc', pure_bind', oracleExperiment] using this

theorem samples_distinguisher :
    Samples D.H (fun H => (world D H).distinguisher M strong (fixed D A H)) (D.oracleDistinguisher M strong A) := by
  have e (H) : (under D H).givenStreams M = D.givenStreams M := by
    funext ⟨_, a, _⟩ _; cases a <;> rfl
  simpa only [distinguisher, oracleDistinguisher, e] using (samples_experiment D strong A).run (D.givenStreams M) fun _ => {}

theorem mean_advantage : Mean (fun H => (world D H).advantage strong (fixed D A H)) (D.oracleAdvantage strong A) := by
  have e (H) : realBoxes (under D H) = realBoxes D := by
    funext ⟨_, a, _⟩ _; cases a <;> rfl
  simpa only [advantage, oracleAdvantage, e] using ((samples_experiment D strong A).run (realBoxes D) fun _ => {}).mean

variable {D M} {ε : Rat} (hR : D.Realised M ε)
include hR

theorem realised_world (H) : (world D H).Realised M ε := fun job pk h => by
  rw [program_eq (agree_merge D.H _)]; exact hR job pk h

theorem ctr_step : D.oracleAdvantage strong A = ((D.oracleDistinguisher M strong A).lift (S := Streams) (ctrStreams D.counter)).prob :=
  (mean_advantage D strong A).eq ((samples_distinguisher D M strong A).lift _).mean fun H =>
    ctrStep (world D H) M (fun job pk h => (hR job pk h).reads) strong _

theorem static_step (hD : D.Standard) (h : 0 ≤ ε) : ((D.oracleDistinguisher M strong A).lift (S := Streams) bits).prob ≤
    probMixed D.H (Static.game D.setup D.prf strong (D.oracleForger M A)) + ((D.qp + 1 : Nat) : Rat) * ε :=
  ((samples_distinguisher D M strong A).lift _).mean.le ((mean_probMixed D.H _).add (.const _)) fun H => by
    rw [← answer_game (G := trio D.C), forger_eq M (agree_merge D.H _)]
    exact Rat.le_trans (hybridStep (world D H) M ε h (realised_world hR H) strong _)
      (Rat.add_le_add_right.2 (toStatic (world D H) M hD strong _))

omit hR in
theorem queries {qh qr qs t} (h : isRandom t = true) :
    Static.qReduction (budget D qh qr qs) t = qh t + if t = .H20 then 3 * qr else 0 := by
  cases t <;> simp [isRandom, Static.qReduction, budget, Scenario.budget] at h ⊢
  omega

omit hR in
theorem ev_eq {m α} (H : Hash m) (p : Prog (RO m) α) : BlackBox.ev H p = withHash H p := by
  induction p <;> simp [BlackBox.ev, withHash, *]

omit hR in
theorem bound_congr {C H N strong det B η} [NeZero N] {q q' : Tag → Nat} (h : ∀ t, isRandom t = true → q t = q' t) :
    BlackBox.bound C H N strong det B q η = BlackBox.bound C H N strong det B q' η := by
  simp only [BlackBox.bound, epsMove, h .H20 rfl, h .H23 rfl, h .H3 rfl, h .H7 rfl]

end Oracle
open Oracle

theorem fromOrdinary : FromOrdinary := fun D₀ L hD v => by
  have hR := realised Three.secure v
  replace hD : (D₀.running L).Standard := hD
  revert hR hD
  generalize (D₀.simulation L : Simulation (D₀.running L).C) = M
  clear v
  revert M
  show ∀ M : Simulation (D₀.running L).C, _
  generalize D₀.running L = D
  intro M hR hD hT hW A qh qr qs hA strong det N _ η η' hN hη hη' q P
  have := forAllSetups staticFromOrdinary D hD (Oracle.forger_bounded M hA) hT hW D.H D.prf strong det N η' hN hη'
  have lam : (2 : Rat) ^ (trio D.C).C.P.lam = 2 ^ 128 := by obtain ⟨s, T, b, e, l⟩ := hD; rw [e, ← l]; rfl
  dsimp only at this
  rw [bound_congr (q' := q) fun _ => queries, queries rfl, lam] at this
  rw [ctr_step strong A hR]
  unfold advCtr P prfDistinguisher singleForger
  exact chain hη (static_step strong A hR hD (by decide +kernel)) Rat.le_refl this (errors_add D.qp qr)

theorem fromOrdinaryResources : FromOrdinaryResources := by
  intro D M hD A qh qr qs hA strong N _ hN B
  have r := forAllSetups Static.resources D hD (Oracle.forger_bounded M hA)
  refine ⟨asCma_signs B, fun pk signed t ht => ((preToOrdinaryResources _ strong _ _ _ _ r.1 N hN).2 pk signed t ht).mono ?_, ?_,
    (r.2.2 strong).1, (r.2.2 strong).2, (samples_distinguisher D M strong A).atMost fun H => distinguisher_atMost (world D H) M strong _⟩
  · rw [queries ht]; split <;> omega
  · obtain ⟨C⟩ := D
    obtain ⟨s, T, b, e, lam⟩ := hD
    obtain rfl : C = _ := e
    have := unpredictableResources s T b
    exact ⟨by simpa only [show (faest s T b).P.lam = 128 from lam, ite_true] using this.2.1, this.2.2 _ _ _⟩

attribute [local irreducible] Ctx.sign' withHash in
theorem Oracle.thief_value (D : Scenario) (hD : D.Standard) (hT : D.C.TablesOK) (hc : D.corrupt = none) (hd : D.dealt = true) (hq : 1 ≤ D.qp)
    (hh : D.helper = none) (hl : ∀ job pk, D.protocol job pk = Sanity.leaky) (strong) : D.oracleAdvantage strong (oracleThief D.C) =
      probMixed D.H (D.C.keyGen.bind fun key => do pure (← D.C.sign' key.1 key.2 [] 0).isSome) :=
  (mean_advantage D strong _).eq (mean_probMixed D.H _) fun H => by
    have s (k pk) := fixing_hashing (S := Api D.C) (merge D.H H) (Fixed.noCoin_sign D.C k pk [] 0)
    have e : fixed D (oracleThief D.C) H = Sanity.thief (world D H) := by
      funext _
      simp only [fixed, oracleThief, Sanity.thief, bind_eq, fixing_bind, fixing_calling, s]
      rfl
    have l (k pk) := (fix_det (merge D.H H) (any_sign (C := D.C) k pk [] 0)).trans (congrArg Prog.pure (ev_eq ..))
    rw [e, (Sanity.leakyProtocolLoses (world D H) hD hT hc hd hq hh hl).2]
    show _ = (fix _ _).prob
    simp only [bind_eq, fix_bind, l]
    rfl

theorem Oracle.Samples.averages {m} {H₀ : Hash m} {F G : Hash m → Prog Sig.empty Bool} {p} (a : Samples H₀ F p)
    (e : ∀ H, F H = G (merge H₀ H)) : Averages H₀ (fun H => (G H).prob) p.prob := by
  refine ⟨?_, fun q h => (mean_probMixed H₀ q).eq a.mean fun H => by rw [e]; exact h _ (agree_merge H₀ H)⟩
  obtain ⟨P, k, -⟩ := a
  refine ⟨P.lift (S := AndHash Sig.empty m) fun | .inl q => nomatch q | .inr q => ask (S := RO m) q, fun H h => ?_⟩
  have same : merge H₀ H = H := funext fun q => by unfold merge; split; rfl; exact (h q (Bool.eq_false_iff.2 ‹_›)).symm
  dsimp only
  rw [← same, ← e, k, same, probWith, lift_lift]
  exact congrArg (fun g => (P.lift g).prob) (funext fun | .inl q => nomatch q | .inr q => rfl)

theorem oraclesAverage : OraclesAverage := fun D M strong A => by
  have e (H) : realBoxes (under D H) = realBoxes D := by
    funext ⟨_, a, _⟩ _; cases a <;> rfl
  refine ⟨?_, fun g => ((samples_distinguisher D M strong A).lift g).averages fun _ => rfl,
    fun H a pk sh => congrFun (congrFun (forger_eq M a A) pk) sh,
    fun n => ⟨by unfold owed; split <;> omega, fun h s => ⟨fun _ _ => fewer (h s), fewer (h s), fewer (h s)⟩⟩⟩
  exact ((samples_experiment D strong A).run (realBoxes D) fun _ => {}).averages
    (G := fun H => (((under D H).experiment strong fun s => fixing H (A s)).simulate (realBoxes (under D H)) fun _ => {}).bind (.pure ·.1))
    fun H => by simp only [e]

namespace Oracle

theorem sum_le {n : Nat} {f : Fin n → Rat} {g : Nat → Rat} {c : Rat} :
    ((∀ i, f i ≤ c) → sumFin n f ≤ n * c) ∧ ((∀ i, g i ≤ c) → Ctx.sumTo n g ≤ n * c) := by
  induction n with
  | zero => exact ⟨fun _ => by simp [sumFin], fun _ => by simp [Ctx.sumTo]⟩
  | succ n ih =>
    have := @ih fun i => f i.castSucc
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have a := this.1 fun _ => h _; have := h (Fin.last n); rw [sumFin, Rat.natCast_add]; grind
    · have a := this.2 h; have := h n
      simp only [Ctx.sumTo, List.range_succ, List.map_append, List.sum_append, Rat.natCast_add] at a ⊢; grind

theorem div_le {a b : Nat} (h : a ≤ b) (k : Nat) : (a : Rat) / 2 ^ k ≤ b / 2 ^ k :=
  Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 h) (Rat.le_of_lt (Rat.inv_pos.2 (Rat.pow_pos (by decide))))

variable {C : Ctx} (lam : C.P.lam = 128) (marked : C.nMarked ≤ 110) {H N} [NeZero N] (h32 : N ≤ 2 ^ 32) {ε : Rat}
include lam marked h32

theorem pred_le {P} (hε : ∀ j J, C.advPRP 0 (Pred.distinguisher C H P j J) ≤ ε) :
    predBound C H N P (2 ^ 80 + 0 + N + 1) 0 ≤ 112 * N * ε + 1 / 2 ^ 500 := by
  have ε0 : 0 ≤ ε := Rat.le_trans (by unfold Ctx.advPRP; grind) (hε (Fin.ofNat N 0) 0)
  have := (sum_le (g := fun _ => 0) (c := 1 / 2 ^ 550 + 110 * ε) (f := fun j : Fin N => ((2 ^ 80 + 0 + N + 1 : Nat) : Rat) / 2 ^ (5 * 128) +
    Ctx.sumTo C.nMarked fun J => C.advPRP 0 (Pred.distinguisher C H P j J))).1 fun j =>
      Rat.le_trans (Rat.add_le_add_right.2 (Rat.le_trans (div_le (b := 2 ^ 81) (by omega) _) (by decide +kernel)))
        (Rat.add_le_add_left.2 (Rat.le_trans ((sum_le (n := C.nMarked) (f := fun _ => 0)).2 (hε j))
          (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 marked) ε0)))
  have m := Rat.mul_nonneg (Rat.natCast_nonneg (a := N)) ε0
  have k := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 h32) (by decide +kernel : (0 : Rat) ≤ 1 / 2 ^ 550))
    (by decide +kernel : _ ≤ (1 : Rat) / 2 ^ 501)
  have e : (1 : Rat) / 2 ^ 500 = 2 * (1 / 2 ^ 501) ∧ (0 : Rat) ≤ 1 / 2 ^ 501 := by decide +kernel
  have one (n : Nat) : (1 + 0 : Rat) ^ n = 1 := by
    induction n with
    | zero => exact Rat.pow_zero _
    | succ n ih => rw [Rat.pow_succ, ih, Rat.add_zero, Rat.mul_one]
  rw [predBound, lam, one]
  generalize sumFin N _ = x, (1 : Rat) / 2 ^ 500 = a, (1 : Rat) / 2 ^ 501 = b, (1 : Rat) / 2 ^ 550 = c at *
  grind

theorem numbers {strong det B s p} {x : Rat} (hN : s + p ≤ N) (hε : ∀ j J, C.advPRP 0 (Pred.distinguisher C H (predictor C N strong B) j J) ≤ ε) :
    let q t := 2 ^ 80 + if t = Tag.H20 then 3 * 2 ^ 64 else 0
    BlackBox.bound C H N strong det B q 0 + epsDigest C (q .H20 + s + 3) + x + ((173 * (p + 1) + 2 ^ 64 : Nat) : Rat) / 2 ^ 128 ≤
      probMixed H (Checks.cmaGame C strong det (asCma C (BlackBox.forger C N strong B))) + 112 * N * ε + x + 1 / 2 ^ 63 := by
  have pred := pred_le lam marked h32 hε
  have move := div_le (a := 4 * (2 ^ 80 + 3 * 2 ^ 64 + (2 ^ 80 + 0) + (2 ^ 80 + 0) + (2 ^ 80 + 0) + N + 1) ^ 2) (b := 4 * (2 ^ 83) ^ 2)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) (2 * 128)
  have d : 2 ^ 80 + 3 * 2 ^ 64 + s + 3 ≤ 2 ^ 81 := by omega
  have digest := div_le (Nat.mul_le_mul d d) (2 * 128)
  have rest := div_le (a := 173 * (p + 1) + 2 ^ 64) (b := 2 ^ 64 + 2 ^ 41) (by omega) 128
  have total : 1 / 2 ^ 500 + ((4 * (2 ^ 83) ^ 2 : Nat) : Rat) / 2 ^ (2 * 128) + ((2 ^ 81 * 2 ^ 81 : Nat) : Rat) / 2 ^ (2 * 128) +
    ((2 ^ 64 + 2 ^ 41 : Nat) : Rat) / 2 ^ 128 ≤ 1 / 2 ^ 63 := by decide +kernel
  rw [Rat.natCast_mul] at digest
  simp only [BlackBox.bound, epsMove, epsDigest, (randomIsChosen ..).1, reduceCtorEq, ite_true, ite_false]
  rw [show 2 * C.P.lam = 2 * 128 by rw [lam]]
  have add {a b c d a' b' c' d' e y z t : Rat} (_ : a ≤ e + a') (_ : b ≤ b') (_ : c ≤ c') (_ : d ≤ d') (_ : a' + b' + c' + d' ≤ t) :
    y + a + b + c + z + d ≤ y + e + z + t := by grind
  exact add pred move digest rest total

end Oracle

theorem fromOrdinaryNumbers : FromOrdinaryNumbers := fun D L hD v hT hW A qs hA strong det N _ η _ hN h32 hη hε =>
  Rat.le_trans (fromOrdinary D L hD v hT hW A _ _ qs hA strong det N η 0 hN hη Rat.le_refl) (Rat.add_le_add_left.2
    (Rat.mul_le_mul_of_nonneg_left (numbers (by obtain ⟨s, T, b, e, l⟩ := hD; show D.C.P.lam = _; rw [e]; exact l)
      (fromOrdinaryResources (D.running L) (D.simulation L) hD A _ _ qs hA strong N hN).2.2.1.1 h32 hN hε) (by grind)))

theorem tuningsExist : TuningsExist := fun s lam => by
  have ok (job : Job) (pairs) : let depth := if job = .keyGen then 10 else forestDepth s
      let t := Tuning.of depth pairs
      pairs.all (2 * · ≤ depth) → t.sched.Sound ∧ (∀ before, (t.settings.plan before).Valid (unchecked before)) ∧
        (∀ before m, (t.settings.manner before).Keeps m) ∧ ∀ ivpre, ((t.plan ivpre).map Stretch.depth).sum = depth := by
    intro depth t h
    cases pairs <;> refine ⟨fun _ => id, fun _ => Three.plainPlanValid _, fun _ => Three.keeps_plain _, fun _ => ?_⟩ <;>
      simp [t, Tuning.of, Stretch.depth, List.count_replicate] at h ⊢
    omega
  exact ⟨ok, fun sk => ⟨_, regenTables_ok s sk, regenTables_wtree s sk, isShake_shakeHash _, fun D e shake => ⟨⟨s, _, sk, e, lam⟩, fun pairs h =>
    ourListingsQualify D s _ sk e lam shake 1 (fun job _ _ => .of _ (pairs job)) (fun _ => 0) fun job _ _ =>
      have ⟨a, b, c, d⟩ := ok job _ (h job); ⟨a, b, fun _ _ _ _ => c _ _, d⟩⟩⟩⟩

end Faest.Rep3.E2E
