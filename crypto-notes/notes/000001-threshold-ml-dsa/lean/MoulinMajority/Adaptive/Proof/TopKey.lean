import MoulinMajority.Adaptive.Proof.TopPlan
import MoulinMajority.Adaptive.Further
import MoulinMajority.Proof.Forms
/-! # The key-only bounds from the simulation -/
open Common Common.Hop Moulin.Proof.Box MoulinMajority.Clean MoulinMajority.Reduction
noncomputable section
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Reduction MoulinMajority.IdealSigner Real
open Moulin.Proof.Chain (eCell steps_below)
open Common.Hop (tools chance_nonneg)
open Shared.Gauss.Tidy Shared.Gauss.Four
open MoulinMajority.KeyOnly (LightOut tidy_via far_out ends' light_one core_num key_le nma recover nma_nonneg recover_nonneg finder fresh_small)
set_option exponentiation.threshold 6000
variable {G : Setup}

theorem light_falls (all : Bool) (A : Attacker G Win) (i : Unit) :
    Tidy' (fun _ => True) (LightOut all) ((simulatorFalls G).run (fun i => trim all <$> A i) i) := by
  refine tidy_run' (simulatorFalls G) (E := fun o => o.Stock all ∨ o = .key 0 (fun _ => 16, 0)) (fun _ => True) (fun _ => tidy_free' _)
    (fun _ _ _ => tidy_free' _) (fun o s h => tidy_via ?_ fun _ => ⟨trivial, fun _ => trivial⟩)
    (fun i => tidy_map' (tidy_any' _) fun o _ => by unfold trim; split_ifs with c; exacts [.inl c, .inr rfl]) i
  split_ifs
  swap
  · exact ⟨nofun, fun _ => nofun⟩
  rcases h with h | rfl
  · cases o with
    | forged no m σ =>
      refine ⟨fun f hf => ?_, fun _ => nofun⟩
      obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hf
      exact h
    | key no k => exact ⟨nofun, fun a => absurd (a.symm.trans h) nofun⟩
    | shareModP no k => exact ⟨nofun, fun a => absurd (a.symm.trans h) nofun⟩
    | shareModQ no k =>
      simp only [Sim.last]; cases s.1.s.stored[no]?
      · exact ⟨nofun, fun _ => nofun⟩
      · exact leaves_map _ fun _ => ⟨nofun, fun a => absurd (a.symm.trans h) nofun⟩
  · refine ⟨nofun, fun _ g hg => ?_⟩
    obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hg)
    exact far_out
theorem stock_le (all onMu : Bool) (A : Attacker G Win) :
    (gameFalls (stock all onMu)).chance A ≤ (gameFalls (Stand.wins onMu)).chance fun i => trim all <$> A i := by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  rw [gameFalls, gameFalls, on_map']
  refine (last_le _ (l' := fun a z => Stand.wins onMu (trim all a) z) (l'' := fun _ _ => pure false) (fun _ _ => True) (fun _ => ends_any _)
    (fun _ _ _ _ => ends_any _) (fun g o z _ => le_trans ?_ le_self_add) A).trans_eq (by rw [chance_false, add_zero])
  unfold stock trim
  split_ifs with c
  · simp only [c, decide_true, Bool.and_true, id_map', le_refl]
  · rw [fixed_map, map_true]
    simp [c, indB, avg]
theorem factor_le (hR : G.maxKeys ≤ 2 ^ 23) (hB : G.maxBatches ≤ 2 ^ 64) : samplerFactor G ≤ 1.001 :=
  MoulinMajority.ratio_le (G := ⟨0, 0, G.maxKeys, G.maxBatches, 0, 0, ∅, Fin.elim0, Fin.elim0, 0, G.params⟩) hR hB

/-- The advantage of the forger for one key, and that of the finder if keys and shares count. -/
def advantage (G : Setup) (all : Bool) (A : Attacker G Win) (κ : ℕ) : ℝ :=
  nma (KeyOnly.forger G.caps (seenFrom G all κ A)) + if all then recover (finder G.caps (seenFrom G all κ A)) else 0
variable (sim : SimulatedFalls) (prof : ProfilesFalls) (cl : ClashesFalls)
include sim prof cl
theorem wins_of {M : ℕ} (hs : Sized G M) (A : Attacker G Win) (v : Gains) (hv : v.Bounds Act.isOra A)
    (hM : Common.Sends Act.isOra A M) {e : ℝ} (he : ∀ j ≤ 4096 * (M + 2), max 0 (v.search 1 j (1 / 2 ^ 512)) ≤ e)
    (small : ∀ j ≤ 2 ^ 150, let E := v.freshE 1 j G.maxAttempts eCell; 0 ≤ E ∧ E ≤ 1 / 2 ^ 4996 ∧ v.freshX 1 j G.maxAttempts eCell ≤ √E) (all : Bool) :
    (gameFalls (stock all false)).chance A ≤ lossFalls G (advantage G all A · + e) + v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512) := by
  obtain ⟨ok, hR, hB, hN, hM₀⟩ := hs
  let A' : Attacker G Win := fun i => trim all <$> A i
  have hv' : v.Bounds Act.isOra A' := bounds_map' _ hv hM
  have hM' : Common.Sends Act.isOra A' M := fun i => Law.calls_map.2 (hM i)
  have e0 : 0 ≤ e := (le_max_left ..).trans (he 0 (Nat.zero_le _))
  refine (stock_le all false A).trans ((cl G A' v M hv' hM').trans (add_le_add ?_ le_rfl))
  obtain ⟨⟨ans, r⟩, Inv, w, m⟩ := prof G
  have p := tools.passes _ _ _ _ _ _ _ _ (simulatorFalls G) _ _ id (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r).1
  have v0 := p.1 ⟨(Stand.init, ⟨[], []⟩)⟩ A' v _ ((tools.owns _ _ _ _ _ _ _ _ (simulatorFalls G) _ _ A' M hM').1 _ _ (steps_below w)) hv'
  have s0 := p.2.1 A' _ ((tools.owns _ _ _ _ _ _ _ _ (simulatorFalls G) _ _ A' M hM').1 _ _ m)
  refine (sim G A' ok).trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left (Reduction.splits tools G.caps _) (exp_pos _).le).trans ?_))
  rw [mul_sum]
  refine sum_le_sum fun κ _ => ?_
  obtain ⟨one', core', core0, core1, -⟩ := Reduction.profiles G.caps
  obtain ⟨⟨ans, r1⟩, w1, m1⟩ := one' κ
  obtain ⟨ans', r2⟩ := core'
  have p1 := tools.passes _ _ _ _ _ _ _ _ (oneKey G.caps κ) _ _ id (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r1).1
  have p2 := tools.passes _ _ _ _ _ _ _ _ (keyFree G.caps) _ _ (max · 1) (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r2).1
  have s1 := p1.2.1 _ _ ((tools.owns _ _ _ _ _ _ _ _ (oneKey G.caps κ) _ _ _ _ s0).1 _ _ m1)
  have v1 := p1.1 ⟨[]⟩ _ _ _ ((tools.owns _ _ _ _ _ _ _ _ (oneKey G.caps κ) _ _ _ _ s0).1 _ _ (steps_below w1)) v0
  have s2 := p2.2.1 _ _ ((tools.owns _ _ _ _ _ _ _ _ (keyFree G.caps) _ _ _ _ s1).1 _ _ core1)
  have v2 := p2.1 ⟨(0, 0, none)⟩ _ _ _ ((tools.owns _ _ _ _ _ _ _ _ (keyFree G.caps) _ _ _ _ s1).1 _ _ (steps_below core0)) v1
  have y := ends' G.caps all (light_one G.caps κ (light_falls all A)) _ _ v2 s2 (e := e) (he _ (by simp only [id, max_self]; omega))
  have c := (plants tools G.caps _).trans (core_num G.caps (show 8 * G.maxBatches ≤ 2 ^ 67 by omega) hN _ _ v2 y
    (small _ (by show 34 * G.maxAttempts + 6 + _ + _ + _ ≤ _; simp only [id, max_self]; omega)))
  have h0 : 0 ≤ advantage G all A κ + e := add_nonneg (add_nonneg (nma_nonneg _) (by split_ifs; exacts [recover_nonneg _, le_rfl])) e0
  exact (mul_le_mul_of_nonneg_left ((tests tools G.caps _).trans (moves_step tools G.caps _ 4096 (by norm_num) (by norm_num)))
    (exp_pos _).le).trans (key_le (factor_le hR hB) h0 (chance_nonneg _ _) c)
theorem quantum_of (A : Quantum.Attacker Unit (Act G) Act.Reply Win) (n d h M : ℕ) (hs : Sized G M) (hn : n + d + h ≤ 2 ^ 258)
    (hA : A.Caps Act.isOra 1 n d h) (hM : Common.Sends Act.isOra A.shadow M) (all : Bool) : (gameFalls (stock all false)).chance A.shadow ≤
      lossFalls G (advantage G all A.shadow · + (Gains.quantum n d h).search 1 (4096 * (M + 2)) (1 / 2 ^ 512)) +
        (Gains.quantum n d h).collide 1 (1024 * (M + 2)) (1 / 2 ^ 512) := by
  refine wins_of sim prof cl hs _ _ ((tools.meets _ _ _ _ Act.isOra).2 A n d h hA) hM (fun j hj => ?_) (fun j hj => ⟨?_, ?_, le_rfl⟩) all
  · simp only [Gains.quantum]
    have : (j : ℝ) ≤ (4096 * (M + 2) : ℕ) := by exact_mod_cast hj
    refine max_le (by positivity) ?_
    gcongr
  · simp only [Gains.quantum]; unfold eCell; positivity
  · have := fresh_small (n := 1 * n + (j + 1 * h)) (by omega) hs.2.2.2.1
    simp only [Gains.quantum]; exact_mod_cast this
theorem classical_of {A : Attacker G Win} {n M : ℕ} (h : CountedFalls G A n M) (all : Bool) :
    (gameFalls (stock all false)).chance A ≤ lossFalls G (advantage G all A · + fixedPoint n M) + collision n M := by
  obtain ⟨hs, hn, hA, hM⟩ := h
  unfold fixedPoint collision
  refine (wins_of sim prof cl hs A _ ((tools.meets _ _ _ _ Act.isOra).1 A n hA) hM (e := (n + 4096 * (M + 2)) / 2 ^ 512) (fun j hj => ?_)
    (fun j hj => ⟨?_, ?_, sqrt_nonneg _⟩) all).trans (add_le_add le_rfl ?_)
  · simp only [Gains.counted]
    have : (j : ℝ) ≤ 4096 * (M + 2) := by exact_mod_cast hj
    refine max_le (by positivity) ?_
    rw [Nat.cast_one, one_mul, mul_one_div]
    gcongr
  · simp only [Gains.counted]; unfold eCell; positivity
  · have := fresh_small (n := 1 * n + j) (by omega) hs.2.2.2.1
    simp only [Gains.counted]; exact_mod_cast this
  · simp only [Gains.counted]
    push_cast
    have : (0 : ℝ) ≤ n + 1024 * (M + 2) := by positivity
    rw [one_mul, show (2 : ℝ) ^ 513 = 2 * 2 ^ 512 by norm_num]
    generalize (n + 1024 * (M + 2) : ℝ) = y at *
    rw [le_div_iff₀ (by positivity)]
    have p : (0 : ℝ) < 2 ^ 512 := by positivity
    generalize (2 : ℝ) ^ 512 = P at *
    field_simp
    nlinarith
omit sim prof cl
theorem loss_mono {a b : ℕ → ℝ} (h0 : ∀ κ, 0 ≤ a κ) (h : ∀ κ, a κ ≤ b κ) : lossFalls G a ≤ lossFalls G b :=
  add_le_add le_rfl (sum_le_sum fun κ _ => add_le_add (mul_le_mul_of_nonneg_left (rpow_le_rpow (h0 κ) (h κ) (by norm_num)) (by norm_num)) le_rfl)
theorem advantage_false (A : Attacker G Win) (κ) : advantage G false A κ = World.rom.nma65 true (forgerFalls G false κ A) := by
  rw [advantage, if_neg Bool.false_ne_true, add_zero]; exact Forms.nma_eq _
theorem advantage_true (A : Attacker G Win) (pre κ) : 0 ≤ advantage G true A κ ∧ advantage G true A κ ≤
    World.rom.nma65 true (forgerFalls G true κ A) + (World.rom.nma65 true (signerFalls G κ A pre) + 1 / 2 ^ 171) :=
  ⟨add_nonneg (nma_nonneg _) (recover_nonneg _), add_le_add (Forms.nma_eq _).le (Forms.recover_le _ pre)⟩
theorem first_nonneg (κ) (A : Attacker G Win) (n M : ℕ) : 0 ≤ World.rom.nma65 true (forgerFalls G false κ A) + fixedPoint n M :=
  add_nonneg (Forms.nma_eq _ ▸ nma_nonneg _) (by unfold fixedPoint; positivity)
include sim prof cl
theorem unforgeable_of : Unforgeable := fun _ A _ _ h => by simpa only [advantage_false] using classical_of sim prof cl h false
theorem quantum_of' : UnforgeableQuantum := fun _ A n d h M s c a m => by
  simpa only [advantage_false] using quantum_of sim prof cl A n d h M s c a m false
theorem secret_of : Secret := fun _ A n M pre h => (classical_of sim prof cl h true).trans (add_le_add (loss_mono
  (fun κ => add_nonneg (advantage_true A pre κ).1 (by unfold fixedPoint; positivity)) fun κ => add_le_add (advantage_true A pre κ).2 le_rfl) le_rfl)
theorem secretQuantum_of : SecretQuantum := fun _ A n d h M pre s c a m => (quantum_of sim prof cl A n d h M s c a m true).trans (add_le_add (loss_mono
  (fun κ => add_nonneg (advantage_true _ pre κ).1 (by simp only [Gains.quantum]; positivity)) fun κ => add_le_add (advantage_true _ pre κ).2 le_rfl) le_rfl)
theorem fromStock_of : UnforgeableFromStock := fun G A n M h L pre S l₁ l₂ => (unforgeable_of sim prof cl G A n M h).trans (add_le_add
  (loss_mono (first_nonneg · A n M) fun κ => add_le_add (((LowBits.Main.keyOnly .rom true Stock.key L _).trans_le
    ((LowBits.Main.forStockKeys L l₁ l₂).1 pre S (2 ^ 38) _).1).trans (add_le_add le_rfl LowBits.Main.total)) le_rfl) le_rfl)
theorem fromLattices_of : UnforgeableFromLattices := fun G A n M h => (unforgeable_of sim prof cl G A n M h).trans (add_le_add
  (loss_mono (first_nonneg · A n M) fun κ => add_le_add
    ((Ladder.Main.keyOnlyForgery .rom true Stock.key 55 _).1 Ladder.Main.worlds.1.1) le_rfl) le_rfl)
end MoulinMajority.Adaptive
