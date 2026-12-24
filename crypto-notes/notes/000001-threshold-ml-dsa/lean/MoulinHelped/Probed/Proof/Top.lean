import MoulinHelped.Probed.Proof.EndsCalls
/-! # The key-only bound for the game with tests, from its steps -/
open Common Common.Hop Moulin.Proof.Box MoulinMajority MoulinMajority.IdealSigner MoulinMajority.Reduction MoulinHelped.Clean
noncomputable section
namespace MoulinHelped
set_option exponentiation.threshold 6000
open Classical Finset Shared.Games Moulin.Proof Common Real
open scoped ENNReal
variable {G : Setup}

/-- The steps that concern the steps after the commit point. -/
structure StepsP : Prop where (hands : HandsSplitP) (briefs : BriefsP) (tags : TagsP) (wides : WidesP) (sums : SumsP) (links : LinksP)
theorem upperP_le (S : StepsP) (g) (A : Adversary G Win) {M : ℕ} (ok : G.Ok) (hM : ∀ i, Law.Calls Move.isPeek (A i) M) : upperP g (adversaryWins true) A ≤
    (G.maxRuns / 2 ^ 335 + G.maxRuns / 2 ^ 169) + M / 2 ^ 183 +
      .ofReal (samplerFactor G) * fixed g ((idealGame G.caps).play ((simulatorProbed G).run A)) true := by
  have mid : playP g (idealHooks fun _ => drawWideMask) (Aim.bare World.ideal) (lined g) (A ()) ≤
      .ofReal (samplerFactor G) * fixed g ((idealGame G.caps).play ((simulatorProbed G).run A)) true := (S.wides G Win g _ _ _ ok).trans
    ((mul_le_mul_right ((S.sums G Win g _ _ _ ok).trans (mul_le_mul_right ((S.links G g _ ok).trans_eq (unrollsP G g A).symm) _)) _).trans_eq
      (by rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; rfl))
  have fair := (cuts G g).1
  refine (cutsP G g A).trans ((add_le_add (S.hands G g _ ok) ((S.briefs G Win g _ (A ()) M ok fair (hM ())).trans
    (add_le_add ((S.tags G Win g _ _ ok fair).trans (add_le_add mid le_rfl)) le_rfl))).trans ?_)
  refine le_trans (le_of_eq ?_) (add_le_add (add_le_add (parts_le G.maxRuns) le_rfl) le_rfl)
  ring
theorem simulatedProbed (S : StepsP) (A : Adversary G Win) {M : ℕ} (ok : G.Ok) (hM : ∀ i, Law.Calls Move.isPeek (A i) M) :
    (gameProbed (adversaryWins true)).chance A ≤
      M / 2 ^ 183 + (checkError G + samplerFactor G * (idealGame G.caps).chance ((simulatorProbed G).run A)) := by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  set d₀ : ℝ≥0∞ := ((G.maxRuns : ℝ≥0∞) / 2 ^ 335 + G.maxRuns / 2 ^ 169) + G.maxRuns * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) with hd
  have fix (g : Oracles) : fixed g ((gameProbed (adversaryWins true)).play A) true ≤
      ENNReal.ofReal (samplerFactor G) * fixed g ((idealGame G.caps).play ((simulatorProbed G).run A)) true +
        fixed g (pure false : X Bool) true + (d₀ + M / 2 ^ 183) := by
    obtain ⟨hU, he⟩ := endsP G Win g (adversaryWins true) A ok (outer_verdict true)
    have en := earlyOpenings G Win ((later G g).probe (tests g)) (paid g (adversaryWins true)) (A ()) (GameState.init.2, false) ok hU
    refine he.trans_le (((worth_probe (U := later G g) ..).symm.trans_le en).trans
      ((add_le_add (((worth_probe (U := later G g) ..).trans_le (upperP_le S g A ok hM))) le_rfl).trans (le_of_eq ?_)))
    rw [fixed_pure, PMF.pure_apply, if_neg (by decide), hd]
    ring
  have l := lazy_le Ora.law _ _ _ _ _ fix
  rw [chance_eq, chance_eq]
  have r0 : 0 ≤ samplerFactor G := (Real.exp_pos _).le
  have lf : lazy Ora.law (pure false : X Bool) (fun _ => none) true = 0 := by
    rw [show (pure false : X Bool) = .ret false from rfl, lazy_ret, PMF.pure_apply, if_neg (by decide)]
  rw [lf, add_zero] at l
  have dt : d₀ ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity),
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity)⟩,
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top⟩
  have mt : (M : ℝ≥0∞) / 2 ^ 183 ≠ ⊤ := ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity)
  have m := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := samplerFactor G)) (PMF.apply_ne_top (lazy Ora.law
    ((idealGame G.caps).play ((simulatorProbed G).run A)) fun _ => none) true)
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨m, ENNReal.add_ne_top.2 ⟨dt, mt⟩⟩) l
  rw [ENNReal.toReal_add m (ENNReal.add_ne_top.2 ⟨dt, mt⟩), ENNReal.toReal_add dt mt, ENNReal.toReal_mul, ENNReal.toReal_ofReal r0,
    ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_natCast] at this
  have t : d₀.toReal ≤ checkError G := terms_le G.maxRuns
  refine this.trans ?_
  show _ ≤ _ + (_ + samplerFactor G * (lazy Ora.law ((idealGame G.caps).play ((simulatorProbed G).run A)) (fun _ => none) true).toReal)
  linarith

namespace KeyOnly
open Moulin.Proof.Chain (eCell steps_below)
open Common.Hop (tools chance_nonneg)
open Shared.Gauss.Tidy Shared.Gauss.Four
theorem light_simProbed (all : Bool) (A : Adversary G Win) (i : Unit) :
    Tidy' (fun _ => True) (LightOut all) ((simulatorProbed G).run (fun i => trim all <$> A i) i) := by
  refine tidy_run' (simulatorProbed G) (E := fun o => Counts all o ∨ o = .key 0 (fun _ => 16, 0)) (fun _ => True) (fun _ => tidy_free' _)
    (fun _ _ _ => tidy_free' _) (fun o s h => tidy_via ?_ fun _ => ⟨trivial, fun _ => trivial⟩)
    (fun i => tidy_map' (tidy_any' _) fun o _ => by unfold trim; split_ifs with c; exacts [.inl c, .inr rfl]) i
  rcases h with h | rfl
  · cases o with
    | forged no m σ =>
      refine ⟨fun f hf => ?_, fun _ => nofun⟩
      obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hf
      exact h
    | key no k => exact ⟨nofun, fun a => absurd (a.symm.trans h) nofun⟩
    | shareModP no k => exact ⟨nofun, fun a => absurd (a.symm.trans h) nofun⟩
    | shareModQ no k =>
      simp only [Sim.last]; cases s.2.stored[no]?
      · exact ⟨nofun, fun _ => nofun⟩
      · exact leaves_map _ fun _ => ⟨nofun, fun a => absurd (a.symm.trans h) nofun⟩
  · refine ⟨nofun, fun _ g hg => ?_⟩
    obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hg)
    exact far_out
theorem stockProbed_le (all onMu : Bool) (A : Adversary G Win) :
    (gameProbed (stock all onMu)).chance A ≤ (gameProbed (adversaryWins onMu)).chance fun i => trim all <$> A i := by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  rw [gameProbed, gameProbed, on_map']
  refine (last_le _ (l' := fun a z => adversaryWins onMu (trim all a) z.2) (l'' := fun _ _ => pure false) (fun _ _ => True) (fun _ => ends_any _) (fun _ _ _ _ => ends_any _)
    (fun g o z _ => le_trans ?_ le_self_add) A).trans_eq (by rw [chance_false, add_zero])
  unfold stock trim
  split_ifs with c
  · simp only [c, decide_true, Bool.and_true, id_map', le_refl]
  · rw [fixed_map, map_true]
    simp [c, indB, avg]
theorem wins_from (S : StepsP) (ok : G.Ok) {M : ℕ} (hR : G.maxKeys ≤ 2 ^ 23) (hB : G.maxBatches ≤ 2 ^ 64) (hN : G.maxAttempts ≤ 2 ^ 64) (hM₀ : M ≤ 2 ^ 125)
    (A : Adversary G Win) (v : Gains) (hv : v.Bounds Move.isOra A) (hM : Common.Sends Move.isOra A M) {P : ℕ}
    (hP : ∀ i, Law.Calls Move.isPeek (A i) P) {e : ℝ} (he : ∀ j ≤ 4096 * (M + 2), max 0 (v.search 1 j (1 / 2 ^ 512)) ≤ e)
    (small : ∀ j ≤ 2 ^ 150, let E := v.freshE 1 j G.maxAttempts eCell; 0 ≤ E ∧ E ≤ 1 / 2 ^ 4996 ∧ v.freshX 1 j G.maxAttempts eCell ≤ √E) :
    WinsTested G A P e (v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512)) := fun all => by
  let A' : Adversary G Win := fun i => trim all <$> A i
  have hv' : v.Bounds Move.isOra A' := bounds_map' _ hv hM
  have hM' : Common.Sends Move.isOra A' M := fun i => Law.calls_map.2 (hM i)
  have e0 : 0 ≤ e := (le_max_left ..).trans (he 0 (Nat.zero_le _))
  have one : (gameProbed (adversaryWins true)).chance A' ≤ boundTested G all A P e := by
    obtain ⟨⟨ans, r⟩, Inv, w, m⟩ := profilesP G
    have p := tools.passes _ _ _ _ _ _ _ _ (simulatorProbed G) _ _ id (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r).1
    have v0 := p.1 ⟨GameState.init⟩ A' v _ ((tools.owns _ _ _ _ _ _ _ _ (simulatorProbed G) _ _ A' M hM').1 _ _ (steps_below w)) hv'
    have s0 := p.2.1 A' _ ((tools.owns _ _ _ _ _ _ _ _ (simulatorProbed G) _ _ A' M hM').1 _ _ m)
    refine (simulatedProbed S A' ok fun i => Law.calls_map.2 (hP i)).trans (add_le_add le_rfl (add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left (MoulinMajority.Reduction.splits tools G.caps _) (exp_pos _).le).trans ?_)))
    rw [mul_sum]
    refine sum_le_sum fun κ _ => ?_
    obtain ⟨one', core', core0, core1, -⟩ := MoulinMajority.Reduction.profiles G.caps
    obtain ⟨⟨ans, r1⟩, w1, m1⟩ := one' κ
    obtain ⟨ans', r2⟩ := core'
    have p1 := tools.passes _ _ _ _ _ _ _ _ (oneKey G.caps κ) _ _ id (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r1).1
    have p2 := tools.passes _ _ _ _ _ _ _ _ (keyFree G.caps) _ _ (max · 1) (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r2).1
    have s1 := p1.2.1 _ _ ((tools.owns _ _ _ _ _ _ _ _ (oneKey G.caps κ) _ _ _ _ s0).1 _ _ m1)
    have v1 := p1.1 ⟨[]⟩ _ _ _ ((tools.owns _ _ _ _ _ _ _ _ (oneKey G.caps κ) _ _ _ _ s0).1 _ _ (steps_below w1)) v0
    have s2 := p2.2.1 _ _ ((tools.owns _ _ _ _ _ _ _ _ (keyFree G.caps) _ _ _ _ s1).1 _ _ core1)
    have v2 := p2.1 ⟨(0, 0, none)⟩ _ _ _ ((tools.owns _ _ _ _ _ _ _ _ (keyFree G.caps) _ _ _ _ s1).1 _ _ (steps_below core0)) v1
    have y := ends' G.caps all (light_one G.caps κ (light_simProbed all A)) _ _ v2 s2 (e := e) (he _ (by simp only [id, max_self]; omega))
    have c := (plants tools G.caps _).trans (core_num G.caps (show 8 * G.maxBatches ≤ 2 ^ 67 by omega) hN _ _ v2 y
      (small _ (by show 34 * G.maxAttempts + 6 + _ + _ + _ ≤ _; simp only [id, max_self]; omega)))
    have h0 : 0 ≤ advantageProbed G all κ A + e := add_nonneg (add_nonneg (nma_nonneg _) (by split_ifs; exacts [recover_nonneg _, le_rfl])) e0
    exact (mul_le_mul_of_nonneg_left ((MoulinMajority.Reduction.tests tools G.caps _).trans (moves_step tools G.caps _ 4096 (by norm_num) (by norm_num)))
      (exp_pos _).le).trans (key_le (ratio_le hR hB) h0 (chance_nonneg _ _) c)
  exact ⟨(stockProbed_le all true A).trans one, (stockProbed_le all false A).trans ((clashesP G A' v M hv' hM').trans (add_le_add one le_rfl))⟩
end KeyOnly
end MoulinHelped
