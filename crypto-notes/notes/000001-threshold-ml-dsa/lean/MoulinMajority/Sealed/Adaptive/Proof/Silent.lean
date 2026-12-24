import MoulinMajority.Adaptive.Main
import MoulinMajority.Sealed.Proof.SecretSilent
/-! # An adversary in the game with falls that outputs no forgery costs the signer alone -/
open Common Common.Hop Moulin.Proof.Box MoulinMajority.Clean MoulinMajority.Reduction
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Silent
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Reduction MoulinMajority.IdealSigner Real
open Moulin.Proof.Chain (eCell steps_below)
open Common.Hop (tools chance_nonneg)
open Shared.Gauss.Tidy Shared.Gauss.Four
open MoulinMajority.KeyOnly (light_one ends' core_num key_le nma recover nma_nonneg recover_nonneg finder fresh_small)
open MoulinMajority.Sealed.Silent (lb lany lvia lrun forger_default nma_zero)
set_option exponentiation.threshold 6000
variable {G : Setup}

/-- The output is no forgery. -/
def NF (o : Win) : Prop := ∀ a b c, o ≠ .forged a b c
theorem simLast [Bad] (o : Win) (s : State G) (ho : NF o) : Leaves (fun r : Moulin.Proof.Box.Output => r.forgery = none) (Sim.last o s) := by
  cases o with
  | forged => exact (ho _ _ _ rfl).elim
  | key no k => exact rfl
  | shareModP no x => exact rfl
  | shareModQ no x =>
    simp only [Sim.last]
    cases s.stored[no]? with
    | none => exact rfl
    | some y => exact lany _ fun _ => rfl
theorem inner_silent (κ : ℕ) (B : Attacker G Win) (hB : ∀ i, Leaves NF (B i)) (i) :
    Leaves (fun r : Moulin.Proof.Box.Output => r.forgery = none) (seenFrom G true κ B i) := by
  unfold seenFrom
  refine lrun _ _ (P := fun r : Moulin.Proof.Box.Output => r.forgery = none) (fun i => ?_) (fun o s h => ?_) i
  · refine lrun (simulatorAt G ∅) _ (P := NF) (fun i => ?_) (fun o (s : Stand G × Notes G) h => lvia _ _ ?_) i
    · refine lb (hB i) fun o h => ?_
      show NF (trim true o)
      unfold trim; split_ifs
      · exact h
      · intro a b c h; cases h
    · split_ifs
      · exact @simLast G (Bad.of s.1.fallen) o s.1.s h
      · exact rfl
  · show Option.bind o.forgery _ = none
    rw [h]; rfl
theorem zero_caller (C) (B : IdealSigner.Caller) (h : ∀ i, Leaves (fun r : Moulin.Proof.Box.Output => r.forgery = none) (B i)) :
    World.rom.nma65 true (KeyOnly.forger C B) = 0 := by
  have h' := forger_default C B h
  generalize KeyOnly.forger C B = F at h' ⊢
  exact nma_zero F h'
attribute [local irreducible] KeyOnly.forger seenFrom in
/-- The forger that passes on a forgery has no advantage. -/
theorem forger_zero (κ : ℕ) (B : Attacker G Win) (hB : ∀ i, Leaves NF (B i)) : World.rom.nma65 true (forgerFalls G true κ B) = 0 :=
  zero_caller G.caps (seenFrom G true κ B) (inner_silent κ B hB)
theorem map_fixed {Q α : Type} {R : Q → Type} {f : α → α} (p : Prog Q R α) (h : Leaves (fun a => f a = a) p) : f <$> p = p := by
  induction p with
  | ret a => exact congrArg Prog.ret h
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (h b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b (h b))
/-- The game does not read whether a message or its μ is new. -/
theorem on_mu (B : Attacker G Win) (hB : ∀ i, Leaves NF (B i)) : (gameFalls (stock true false)).chance B = (gameFalls (stock true true)).chance B := by
  let f : Win → Win | .forged .. => .key 0 0 | o => o
  have e : B = fun i => f <$> B i := funext fun i => (map_fixed _ (by
    rw [← bind_pure (B i)]
    exact lb (hB i) fun o h => by cases o <;> first | exact (h _ _ _ rfl).elim | exact rfl)).symm
  rw [e, gameFalls, gameFalls, on_map', on_map']
  exact congrArg (fun l => (Game.on _ _ _ l).chance B) (funext fun o => by cases o <;> rfl)
theorem wins_on_mu {M : ℕ} (hs : Sized G M) (A : Attacker G Win) (v : Gains) (hv : v.Bounds Act.isOra A)
    (hM : Common.Sends Act.isOra A M) {e : ℝ} (he : ∀ j ≤ 4096 * (M + 2), max 0 (v.search 1 j (1 / 2 ^ 512)) ≤ e)
    (small : ∀ j ≤ 2 ^ 150, let E := v.freshE 1 j G.maxAttempts eCell; 0 ≤ E ∧ E ≤ 1 / 2 ^ 4996 ∧ v.freshX 1 j G.maxAttempts eCell ≤ √E) (all : Bool) :
    (gameFalls (stock all true)).chance A ≤ lossFalls G (advantage G all A · + e) := by
  obtain ⟨ok, hR, hB, hN, hM₀⟩ := hs
  let A' : Attacker G Win := fun i => trim all <$> A i
  have hv' : v.Bounds Act.isOra A' := bounds_map' _ hv hM
  have hM' : Common.Sends Act.isOra A' M := fun i => Law.calls_map.2 (hM i)
  have e0 : 0 ≤ e := (le_max_left ..).trans (he 0 (Nat.zero_le _))
  refine (stock_le all true A).trans ?_
  obtain ⟨⟨ans, r⟩, Inv, w, m⟩ := profilesFalls G
  have p := tools.passes _ _ _ _ _ _ _ _ (simulatorFalls G) _ _ id (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r).1
  have v0 := p.1 ⟨(Stand.init, ⟨[], []⟩)⟩ A' v _ ((tools.owns _ _ _ _ _ _ _ _ (simulatorFalls G) _ _ A' M hM').1 _ _ (steps_below w)) hv'
  have s0 := p.2.1 A' _ ((tools.owns _ _ _ _ _ _ _ _ (simulatorFalls G) _ _ A' M hM').1 _ _ m)
  refine (simulation G A' ok).trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left (Reduction.splits tools G.caps _) (exp_pos _).le).trans ?_))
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
/-- A key or a share costs the signer alone, with no term for two messages with one μ. -/
theorem signer_alone {M : ℕ} (hs : Sized G M) (A : Attacker G Win) (hA : ∀ i, Leaves NF (A i)) (v : Gains) (hv : v.Bounds Act.isOra A)
    (hM : Common.Sends Act.isOra A M) {e : ℝ} (he : ∀ j ≤ 4096 * (M + 2), max 0 (v.search 1 j (1 / 2 ^ 512)) ≤ e)
    (small : ∀ j ≤ 2 ^ 150, let E := v.freshE 1 j G.maxAttempts eCell; 0 ≤ E ∧ E ≤ 1 / 2 ^ 4996 ∧ v.freshX 1 j G.maxAttempts eCell ≤ √E) (pre) :
    (gameFalls (stock true false)).chance A ≤ lossFalls G fun κ => World.rom.nma65 true (signerFalls G κ A pre) + 1 / 2 ^ 171 + e :=
  (on_mu A hA).trans_le ((wins_on_mu hs A v hv hM he small true).trans (loss_mono
    (fun κ => add_nonneg (advantage_true A pre κ).1 ((le_max_left ..).trans (he 0 (Nat.zero_le _))))
    fun κ => add_le_add ((advantage_true A pre κ).2.trans_eq (by rw [forger_zero κ A hA, zero_add])) le_rfl))
theorem signer_classical {A : Attacker G Win} {n M : ℕ} (h : CountedFalls G A n M) (s : ∀ i, Leaves NF (A i)) (pre) :
    (gameFalls (stock true false)).chance A ≤ lossFalls G fun κ => World.rom.nma65 true (signerFalls G κ A pre) + 1 / 2 ^ 171 + fixedPoint n M := by
  obtain ⟨hs, hn, hA, hM⟩ := h
  unfold fixedPoint
  refine signer_alone hs A s _ ((tools.meets _ _ _ _ Act.isOra).1 A n hA) hM (fun j hj => ?_) (fun j hj => ⟨?_, ?_, sqrt_nonneg _⟩) pre
  · simp only [Gains.counted]
    have : (j : ℝ) ≤ 4096 * (M + 2) := by exact_mod_cast hj
    refine max_le (by positivity) ?_
    rw [Nat.cast_one, one_mul, mul_one_div]
    gcongr
  · simp only [Gains.counted]; unfold eCell; positivity
  · have := fresh_small (n := 1 * n + j) (by omega) hs.2.2.2.1
    simp only [Gains.counted]; exact_mod_cast this
end MoulinMajority.Adaptive.Sealed.Silent
