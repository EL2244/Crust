import MoulinHelped.LateNames.Proof.Engine
import MoulinHelped.Proof.Forms
/-! # The key-only bound from the simulation -/
open Common Common.Hop Moulin.Proof.Box MoulinHelped.Clean MoulinMajority.Reduction
noncomputable section
namespace MoulinHelped.KeyOnly
open MoulinMajority
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Reduction MoulinMajority.IdealSigner Real
open Moulin.Proof.Chain (law21 eTable eTable_le psibar psibar_nonneg eCell eMatrix swapped dithered swapped_nonneg dithered_nonneg near_le steps_below root_le swapped_le dithered_le tilted_le)
open Moulin.Proof.Box (Caps Output)
open Common (Gains)
open Common.Hop (tools)
open Common.Hop (chance_nonneg)
open Shared.Gauss.Tidy Shared.Gauss.Four
set_option exponentiation.threshold 6000
variable {G : Setup}
theorem light_simLate {G : Setup} (all : Bool) (A : Adversary G Win) (i : Unit) :
    Tidy' (fun _ => True) (LightOut all) ((simulatorLate G).run (fun i => trim all <$> A i) i) := by
  refine tidy_run' (simulatorLate G) (E := fun o => Counts all o ∨ o = .key 0 (fun _ => 16, 0)) (fun _ => True) (fun _ => tidy_free' _)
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

theorem stock_leLate (all onMu : Bool) (A : Adversary G Win) :
    (gameLate (stock all onMu)).chance A ≤ (gameLate (adversaryWins onMu)).chance fun i => trim all <$> A i := by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  rw [gameLate, gameLate, on_map']
  refine (last_le _ (l' := fun a z => adversaryWins onMu (trim all a) z.2) (l'' := fun _ _ => pure false) (fun _ _ => True) (fun _ => ends_any _) (fun _ _ _ _ => ends_any _)
    (fun g o z _ => le_trans ?_ le_self_add) A).trans_eq (by rw [chance_false, add_zero])
  unfold stock trim
  split_ifs with c
  · simp only [c, decide_true, Bool.and_true, id_map', le_refl]
  · rw [fixed_map, map_true]
    simp [c, indB, avg]

theorem wins_of_sim (sim : SimulatedLate) (ok : G.Ok) {M : ℕ} (hR : G.maxKeys ≤ 2 ^ 23) (hB : G.maxBatches ≤ 2 ^ 64) (hN : G.maxAttempts ≤ 2 ^ 64) (hM₀ : M ≤ 2 ^ 125) (A : Adversary G Win) (v : Gains) (hv : v.Bounds Move.isOra A)
    (hM : Common.Sends Move.isOra A M) {P : ℕ} (hP : ∀ i, Law.Calls Move.isPeek (A i) P) {e : ℝ} (he : ∀ j ≤ 4096 * (M + 2), max 0 (v.search 1 j (1 / 2 ^ 512)) ≤ e)
    (small : ∀ j ≤ 2 ^ 150, let E := v.freshE 1 j G.maxAttempts eCell; 0 ≤ E ∧ E ≤ 1 / 2 ^ 4996 ∧ v.freshX 1 j G.maxAttempts eCell ≤ √E) :
    WinsLate G A P e (v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512)) := fun all => by
  let A' : Adversary G Win := fun i => trim all <$> A i
  have hv' : v.Bounds Move.isOra A' := bounds_map' _ hv hM
  have hM' : Common.Sends Move.isOra A' M := fun i => Law.calls_map.2 (hM i)
  have e0 : 0 ≤ e := (le_max_left ..).trans (he 0 (Nat.zero_le _))
  have one : (gameLate (adversaryWins true)).chance A' ≤ boundLate G all A P e := by
    obtain ⟨⟨ans, r⟩, Inv, w, m⟩ := profilesLate G
    have p := tools.passes _ _ _ _ _ _ _ _ (simulatorLate G) _ _ id (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r).1
    have v0 := p.1 ⟨GameState.init⟩ A' v _ ((tools.owns _ _ _ _ _ _ _ _ (simulatorLate G) _ _ A' M hM').1 _ _ (steps_below w)) hv'
    have s0 := p.2.1 A' _ ((tools.owns _ _ _ _ _ _ _ _ (simulatorLate G) _ _ A' M hM').1 _ _ m)
    refine (sim G A' P ok fun i => Law.calls_map.2 (hP i)).trans (add_le_add le_rfl (add_le_add le_rfl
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
    have y := ends' G.caps all (light_one G.caps κ (light_simLate all A)) _ _ v2 s2 (e := e) (he _ (by simp only [id, max_self]; omega))
    have c := (plants tools G.caps _).trans (core_num G.caps (show 8 * G.maxBatches ≤ 2 ^ 67 by omega) hN _ _ v2 y
      (small _ (by show 34 * G.maxAttempts + 6 + _ + _ + _ ≤ _; simp only [id, max_self]; omega)))
    have h0 : 0 ≤ advantageLate G all κ A + e := add_nonneg (add_nonneg (nma_nonneg _) (by split_ifs; exacts [recover_nonneg _, le_rfl])) e0
    exact (mul_le_mul_of_nonneg_left ((MoulinMajority.Reduction.tests tools G.caps _).trans (moves_step tools G.caps _ 4096 (by norm_num) (by norm_num)))
      (exp_pos _).le).trans (key_le (ratio_le hR hB) h0 (chance_nonneg _ _) c)
  exact ⟨(stock_leLate all true A).trans one, (stock_leLate all false A).trans ((clashesLate G A' v M hv' hM').trans (add_le_add one le_rfl))⟩

theorem quantum_of_sim (sim : SimulatedLate) (A : Quantum.Attacker Unit (Move G) Move.Reply Win) (n d h M : ℕ) (ok : G.Ok) (hs : Sizes G M) (hn : n + d + h ≤ 2 ^ 258)
    (hA : A.Caps Move.isOra 1 n d h) (hM : Common.Sends Move.isOra A.shadow M) {P : ℕ} (hP : ∀ i, Law.Calls Move.isPeek (A.shadow i) P) :
    WinsLate G A.shadow P ((Gains.quantum n d h).search 1 (4096 * (M + 2)) (1 / 2 ^ 512)) ((Gains.quantum n d h).collide 1 (1024 * (M + 2)) (1 / 2 ^ 512)) := by
  refine wins_of_sim sim ok hs.1 hs.2.1 hs.2.2.1 (hs.2.2.2.trans (by norm_num)) _ _ ((tools.meets _ _ _ _ Move.isOra).2 A n d h hA) hM hP (fun j hj => ?_) fun j hj => ⟨?_, ?_, le_rfl⟩
  · simp only [Gains.quantum]
    have : (j : ℝ) ≤ (4096 * (M + 2) : ℕ) := by exact_mod_cast hj
    refine max_le (by positivity) ?_
    gcongr
  · simp only [Gains.quantum]; unfold eCell; positivity
  · have := fresh_small (n := 1 * n + (j + 1 * h)) (by omega) hs.2.2.1
    simp only [Gains.quantum]; exact_mod_cast this

theorem classical_of_sim (sim : SimulatedLate) (A : Adversary G Win) (n M : ℕ) (ok : G.Ok) (hs : Sizes G M) (hn : n ≤ 2 ^ 258) (hA : ∀ i, Law.Calls Move.isOra (A i) n)
    (hM : Common.Sends Move.isOra A M) {P : ℕ} (hP : ∀ i, Law.Calls Move.isPeek (A i) P) : WinsLate G A P ((n + 4096 * (M + 2)) / 2 ^ 512) ((n + 1024 * (M + 2)) ^ 2 / 2 ^ 513) := fun all => by
  have := wins_of_sim sim ok hs.1 hs.2.1 hs.2.2.1 (hs.2.2.2.trans (by norm_num)) A _ ((tools.meets _ _ _ _ Move.isOra).1 A n hA) hM hP (e := (n + 4096 * (M + 2)) / 2 ^ 512) (fun j hj => ?_)
    (fun j hj => ⟨?_, ?_, sqrt_nonneg _⟩) all
  · refine ⟨this.1, this.2.trans (add_le_add le_rfl ?_)⟩
    simp only [Gains.counted]
    push_cast
    have : (0 : ℝ) ≤ n + 1024 * (M + 2) := by positivity
    rw [one_mul, show (2 : ℝ) ^ 513 = 2 * 2 ^ 512 by norm_num]
    generalize (n + 1024 * (M + 2) : ℝ) = y at *
    rw [le_div_iff₀ (by positivity)]
    have p : (0 : ℝ) < 2 ^ 512 := by positivity
    generalize (2 : ℝ) ^ 512 = P at *
    field_simp
    nlinarith
  · simp only [Gains.counted]
    have : (j : ℝ) ≤ 4096 * (M + 2) := by exact_mod_cast hj
    refine max_le (by positivity) ?_
    rw [Nat.cast_one, one_mul, mul_one_div]
    gcongr
  · simp only [Gains.counted]; unfold eCell; positivity
  · have := fresh_small (n := 1 * n + j) (by omega) hs.2.2.1
    simp only [Gains.counted]; exact_mod_cast this

theorem bound_eqLate (G A P e) : boundLate G false A P e = P / 2 ^ 183 + loss G fun κ => World.rom.nma65 true (forgerLate G κ A) + e := by
  unfold boundLate loss
  refine congrArg _ (congrArg _ (sum_congr rfl fun κ _ => ?_))
  rw [advantageLate, if_neg Bool.false_ne_true, add_zero]
  exact congrArg (fun x : ℝ => 1.07 * (x + e) ^ (511 / 512 : ℝ) + 1 / 2 ^ 133) (Forms.nma_eq _)
end MoulinHelped.KeyOnly
