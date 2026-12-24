import Refine.MoulinMajorityFull.Proof.CoordinatorAll
import Refine.MoulinMajorityFull.Proof.LevelCarry
import Refine.MoulinMajorityFull.Proof.LevelSplitRest
import Refine.MoulinMajorityFull.Proof.LevelSplitTop
import Refine.MoulinMajorityFull.Proof.PackedSumsList
open Refine.MoulinMajorityFull.Coordinator MoulinMajority MoulinMajority.ByteBlame MoulinMajority.OnBytes
open Refine.MoulinMajorityFull.Coordinator
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.ByteMove MoulinMajority.Approvals MeasureTheory
open Refine.MoulinMajorityFull.Coordinator
open scoped ENNReal
variable {G : Setup}

theorem answersG_atTables {α σ : Type} (k : Kit G) (X : Tables) (h : (x : Call G) → σ → PMF (Approvals.Reply x × σ))
    (root : Prog (OnBytes.Play G) Play.Reply α) : AtTables X (answersG k X h root) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem code_last_zero (k : Kit G) (level : ℕ) (X : Tables) (a : OnBytes.Aim) (z : Option (Out G)) (b : Bool)
    (hz : ∀ x, z = some x → Off x) (t : (whole k level).σ) :
    fixed (ans1 (tabW k level X)) ((whole k level).last (a, z, b) t) true = 0 := by
  rw [← tabAns_ans1, tabW_eq]
  show fixed _ (((approvalLayer k fun o : EndOn G => OnBytes.tested o.1).comp (gameOn k level)).last (a, z, b) (t.1, t.2)) true = 0
  refine (congrArg (fun p : PMF Bool => p true) (fixed_gate_last k (gameOn k level) (tabOn k (lostOn level) X)
    (a, z, b) t.1 t.2)).trans ?_
  dsimp only
  rw [PMF.bind_apply]
  refine ENNReal.tsum_eq_zero.2 fun r => mul_eq_zero_of_right _ ?_
  have e1 := fixed_onBytes_last k (lostOn level) X ((a, z, b), r.1.1.getD (false, .shareModQ 0 0), r.1.2) r.2
  have e : lostOn level ((a, z, b), r.1.1.getD (false, .shareModQ 0 0), r.1.2) r.2.1.2.2.2 = pure false := by
    rcases z with _ | x
    · rfl
    · show pure (decide (BlameFailsOn level x r.2.1.2.2.2)) = pure false
      rw [decide_eq_false fun h => h.1 (hz x rfl)]
  show fixed (ans1 (tabOn k (lostOn level) X)) ((onBytes k (lostOn level)).last _ r.2) true = 0
  rw [e1, e]
  show (PMF.pure false : PMF Bool) true = 0
  simp

theorem code_le_at (k : Kit G) (ok : k.Ok) (level n : ℕ) (X : Tables) (C : Code G Aeneas.Std.Result)
    (Halts : List Point → Prop) (mono : ∀ l l', l ⊆ l' → Halts l → Halts l') (hC : Coded k X Halts C) (A : CombinedAdversary G) :
    fixed (tabW k level X) (Game.play (whole k level) (metOn k C n A)) true ≤
      fixed (tabG k (lost level) X) (Game.play (wholeOne k level) (met k n A)) true +
        haltsOn k level n A X Halts := by
  let first := fixed (ans1 (tabW k level X)) ((whole k level).first ())
  let lastC := fun (r : EndOn G) (t : (whole k level).σ) => fixed (ans1 (tabW k level X)) ((whole k level).last r t)
  let lastO := fun (r : End G) (t : (whole k level).σ) =>
    fixed (ans1 (tabG k (lost level) X)) ((wholeOne k level).last r t)
  have eC : fixed (tabW k level X) (Game.play (whole k level) (metOn k C n A)) true =
      ∑' y, first y * envOf k X (hostAt k level X) lastC (A y.1) (fun x => (x, x.2.1)) (coded k C n) (.fresh, {}, y.2) true := by
    rw [split_code, PMF.bind_apply]
  have eO : fixed (tabG k (lost level) X) (Game.play (wholeOne k level) (met k n A)) true =
      ∑' y, first y * envOf k X (hostAt k level X) lastO (A y.1) (fun y => (acct y, y.2.1)) ((Road.top n).run ([], ∅))
        (.fresh, {}, y.2) true := by
    have e := congrArg (fun p : PMF Bool => p true) (split_one k level n X A)
    refine e.trans ?_
    rw [hostOne_eq, PMF.bind_apply]
    exact congrArg (fun p : PMF ((Party G → Bytes) × (whole k level).σ) => ∑' y, p y * envOf k X (hostAt k level X) lastO (A y.1)
      (fun y => (acct y, y.2.1)) ((Road.top n).run ([], ∅)) (.fresh, {}, y.2) true) (firstOne_eq k level X)
  have eH : haltsOn k level n A X Halts = ∑' y, first y *
      (distOn (answersG k X (hostAt k level X) (A y.1)) (Coordinator.logged (modelled k n) []) (.fresh, {}, y.2)).toOuterMeasure
        {e | Halts e.1.2 ∨ Coordinator.Clash X e.1.2} := by
    rw [haltsOn, tabAns_ans1, PMF.toOuterMeasure_bind_apply]
    refine tsum_congr fun y => congrArg _ ?_
    rw [PMF.toOuterMeasure_map_apply, answersOn_eq]
    rfl
  rw [eC, eO, eH]
  refine le_tsum_add _ _ _ _ fun y => ?_
  have hOff : ∀ (x : Out G) s, Off x → restG k (hostAt k level X) lastC (A y.1) (x, x.2.1) s true = 0 := fun x s hx =>
    restG_zero k (hostAt k level X) (A y.1) lastC (x, x.2.1)
      (fun a b t => code_last_zero k level X a (some x) b (fun x' e => Option.some_inj.1 e ▸ hx) t)
      (fun a b t => code_last_zero k level X a none b (fun _ e => nomatch e) t) s
  have hR : ∀ (x : Out G) (y' : Played G × ByteBlame.CoordRuns G) s, Coordinator.Reads x y' →
      restG k (hostAt k level X) lastC (A y.1) (x, x.2.1) s true ≤
        restG k (hostAt k level X) lastO (A y.1) (acct y', y'.2.1) s true := fun x y' s hxy =>
    restG_le k (hostAt k level X) (A y.1) lastC lastO (x, x.2.1) (acct y', y'.2.1) (congrArg Prod.fst hxy.1)
      (fun a b t => by
        have := last_le k level X a x y' hxy b b t
        rw [tabAns_ans1, tabAns_ans1] at this
        exact this)
      (fun a b t => by
        show lastC (a, none, b) t true ≤ _
        rw [show lastC (a, none, b) t true = 0 from code_last_zero k level X a none b (fun _ e => nomatch e) t]
        exact zero_le) s
  have hc := carried_mean modelled_holds Coordinator.ahead ok mono hC n (answersG k X (hostAt k level X) (A y.1))
    (answersG_atTables k X (hostAt k level X) (A y.1)) (.fresh, {}, y.2)
    (fun y' s => restG k (hostAt k level X) lastO (A y.1) (acct y', y'.2.1) s true)
    (fun x s => restG k (hostAt k level X) lastC (A y.1) (x, x.2.1) s true)
    (fun _ _ => PMF.coe_le_one _ _) hOff hR
  unfold envOf
  rw [PMF.bind_apply, PMF.bind_apply]
  exact hc

theorem boundOn_le (k : Kit G) (ok : k.Ok) (level n : ℕ) (C : Tables → Code G Aeneas.Std.Result)
    (Halts : Tables → List Point → Prop) (mono : ∀ X l l', l ⊆ l' → Halts X l → Halts X l') (r : Rest)
    (hC : ∀ d, Coded k (Tables.of k r d) (Halts (Tables.of k r d)) (C (Tables.of k r d))) (A : CombinedAdversary G) :
    chanceOn k level n C r A ≤ Game.chance (wholeOne k level) (met k n A) + stopOn k level n A r Halts := by
  let W := fun d : Drawn =>
    fixed (tabG k (lost level) (Tables.of k r d)) (Game.play (wholeOne k level) (met k n A)) true
  let H := fun d : Drawn => haltsOn k level n A (Tables.of k r d) (Halts (Tables.of k r d))
  have hW1 : ∫⁻ d, W d ∂Drawn.dist ≤ 1 := by
    calc ∫⁻ d, W d ∂Drawn.dist ≤ ∫⁻ _, 1 ∂Drawn.dist := lintegral_mono fun d => PMF.coe_le_one _ _
      _ = 1 := by simp only [lintegral_const, one_mul, Drawn.dist]; exact measure_univ
  have hH1 : upperE H ≤ 1 := by
    refine iInf_le_of_le (fun _ => 1) (iInf_le_of_le measurable_const (iInf_le_of_le (fun d => outer_le_one _ _) ?_))
    simp only [lintegral_const, one_mul, Drawn.dist]; exact measure_univ.le
  have hle : upperE (fun d => fixed (tabW k level (Tables.of k r d))
      (Game.play (whole k level) (metOn k (C (Tables.of k r d)) n A)) true) ≤ ∫⁻ d, W d ∂Drawn.dist + upperE H :=
    (upperE_mono fun d => code_le_at k ok level n (Tables.of k r d) (C (Tables.of k r d)) (Halts (Tables.of k r d))
      (mono _) (hC d) A).trans (upperE_add (measurable_one k level r _))
  have hWt : ∫⁻ d, W d ∂Drawn.dist ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hW1
  have hHt : upperE H ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hH1
  rw [chanceOn, upper_eq, stopOn, chance_one k level r, ← ENNReal.toReal_add hWt hHt]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hWt, hHt⟩) hle
end Refine.MoulinMajorityFull.Level
