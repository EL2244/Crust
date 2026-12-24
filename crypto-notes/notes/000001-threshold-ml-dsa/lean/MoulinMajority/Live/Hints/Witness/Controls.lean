import MoulinMajority.Live.Hints.Main
import MoulinMajority.Live.Proof.Keygen.Law
import MoulinMajority.Live.Proof.PastMet
/-! # Controls: the claim on one attempt has points, and the game is lost with no batch -/
namespace MoulinMajority.Live.Hints.Witness
open MoulinMajority.Threshold Classical Common Moulin.Proof Shared.Games
open Common.Hop (fixed_bind fixed_pure)
open scoped ENNReal
/-- Some matrix and key in range pass the test and meet the bound, on a past that exists. -/
theorem one_chance_met : ∃ A k, InRange k ∧ Passes Class.c32.row k ∧ ∃ (G : Setup) (past : Past G), past.Ok ∧ ∀ rho i, past.fails rho A k i ≤ .ofReal (1 - 1 / 2 ^ 16) := by
  obtain ⟨G, ok, -, -, -, -, all, T, -⟩ := Hints.Main.room_for_many
  have tk : (Task.keygen 0 : Task G).Ok := ⟨subset_rfl, Finset.card_pos.1 (by show 0 < (G.members 0).card; omega), by show G.threshold 0 ≤ (G.members 0).card; omega, trivial⟩
  have pm := past_met G (.keygen 0) ok tk rfl
  by_contra n
  have all' (A : Mat) (k) (hk : k ∈ keyLaw.support) (p : Passes Class.c32.row k) : ¬ FailsAt (.ofReal (1 - 1 / 2 ^ 16)) A k := fun f =>
    n ⟨A, k, OneKey.key_range k hk, p, G, _, pm, fun rho i => f G _ rho i pm (OneKey.key_range k hk) p⟩
  have one := Hints.Main.one_chance
  have big (A : Mat) : (1 : ℝ≥0∞) ≤ Common.mean keyLaw (fun k => ind (Passes Class.c32.row k ∧ ¬ FailsAt (.ofReal (1 - 1 / 2 ^ 16)) A k)) + 12 / 13 := by
    refine le_trans ?_ (add_le_add le_rfl (keyLaw_fails .c32 A))
    rw [← mean_add]
    refine (mean_const keyLaw 1).symm.le.trans (mean_mono _ fun k hk => ?_)
    by_cases p : Passes Class.c32.row k
    · rw [ind, if_pos ⟨p, all' A k hk p⟩]; exact le_self_add
    · refine le_trans ?_ le_add_self
      refine (mean_const (unif Moulin.Proof.Quotient) 1).symm.le.trans (mean_mono _ fun qm _ => ?_)
      rw [if_neg fun l => p (OneKey.passes_of_bits .c32 (OneKey.key_range k hk) l.1)]
  have : (1 : ℝ≥0∞) ≤ .ofReal (1.001 / 2 ^ 20) + 12 / 13 := by
    calc (1 : ℝ≥0∞) = Common.mean (unif Mat) fun _ => 1 := (mean_const _ _).symm
      _ ≤ _ := mean_mono _ fun A _ => big A
      _ ≤ _ := by rw [mean_add, mean_const]; exact add_le_add one le_rfl
  have e : (12 / 13 : ℝ≥0∞) = .ofReal (12 / 13) := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [e, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  norm_num at this
theorem noBatch {G : Setup} (D : Driver G) (o₀ : Threshold.Opened G) :
    Live.signer D 0 o₀ () = (fun _ => o₀) <$> (faithful D 1).lift.act ({}, {}, none) (faithful D 1).lift.first := by
  change (((_ <$> ((faithful D 1).lift.act ({}, {}, none) (faithful D 1).lift.first >>= _)) >>= _) >>= _) = _
  rw [← bind_pure_comp, ← bind_pure_comp]
  simp only [LawfulMonad.bind_assoc]
  congr 1
theorem zero_of {β : Type} {p : PMF β} {f : β → PMF Bool} (h : ∀ b, f b true = 0) : (p.bind f) true = 0 := by
  rw [PMF.bind_apply]; simp [h]
attribute [local irreducible] Common.Threshold.Scheme.Forming.finish in
theorem opensNothing {G : Setup} (g) (o₀ : Threshold.Opened G) (h : o₀.attempts = []) (s) : fixed g (opens o₀ s) true = 0 := by
  rw [opens, fixed_bind]
  refine zero_of fun y => ?_
  split
  · rw [fixed_bind]
    refine zero_of fun v => ?_
    rw [fixed_pure, decide_eq_false fun c => c.2.2.1 h]; simp
  · rw [fixed_pure]; simp
/-- The game is lost with no batch, so the claims are not met by key generation or by the stand-in value. -/
theorem lost_with_no_batch {G : Setup} (D : Driver G) (o₀ : Threshold.Opened G) (h : o₀.attempts = []) : (game opens).chance (Live.signer D 0 o₀) = 0 := by
  rw [game, Hop.chance_on]
  have : lazy Box.Ora.law (Hop.play (pure ((), GameState.init)) Threshold.core (fun a z => opens a z.2) (Live.signer D 0 o₀)) (fun _ => none) true ≤
      lazy Box.Ora.law (pure false : Box.X Bool) (fun _ => none) true := by
    refine Threshold.lazy_mono fun g => ?_
    rw [Hop.play, pure_bind]
    dsimp only
    rw [noBatch, Common.serve_map, bind_map_left, fixed_bind, zero_of fun r => opensNothing g o₀ h _]
    exact zero_le
  have z : lazy Box.Ora.law (pure false : Box.X Bool) (fun _ => none) true = 0 := by
    show (PMF.pure false : PMF Bool) true = 0; simp
  rw [z] at this
  exact (congrArg ENNReal.toReal (le_antisymm this zero_le)).trans ENNReal.toReal_zero
end MoulinMajority.Live.Hints.Witness
