import Gyre.Party.Many.Statement.Each
import Gyre.Party.Many.Proof.Join
import Gyre.Party.Many.Proof.More
import Gyre.Party.Many.Proof.SeedAll
import Gyre.Band.Records.Typed.Proof.Figures
/-! # The claims under a cap for each process, from their layers -/
noncomputable section
namespace Gyre.Party.Many.Each
open Common Classical
open Finset hiding image
open Gyre.Engine (Setup)
open Gyre.Reshare (luck)
open Gyre.Party.Bridge (mat suiteOf twins)
open scoped BigOperators

theorem covers : Covers := fun _ _ _ _ _ _ _ _ _ _ _ _ ⟨h₀, hc, hN, hr, hK, hs, hd, hb, ha, h⟩ =>
  ⟨h₀, hc, hN, hr, hK, hs, hd, hb, Seeds.spread_of ha fun k => (hb k).2.1, h⟩
section
variable {wide p κ K dec enc₀ 𝒜 Q a F G L}
theorem Premises.fair (h : Premises wide p κ K dec enc₀ 𝒜 Q a F G L) (hC : Counts wide) (H E Ends) :
    Records.Typed.Fair p (primitives p κ K) enc enc₀ (mat E) (suiteOf wide) H E (translator κ K wide H E Ends 𝒜) (callsOf p Q a F) (movesOf a G) := by
  obtain ⟨h₀, hc, hN, hr, hK, -, -, hb, -, hQ, ha, -⟩ := h
  exact ⟨hN, hr, hK, hc.1.trans (by norm_num), inferInstanceAs (Countable Bytes), inferInstanceAs (Countable Bytes), hc.blind, enc_injective, h₀,
    (hC p κ K H E Ends 𝒜 Q a F G hb).1, hQ, ha, le_rfl⟩
theorem Premises.down (h : Premises wide p κ K dec enc₀ 𝒜 Q a F G L) (hT : Translates wide) (H E Ends NG N) :
    game p κ K (fun g => machine (oracles κ g) H E Ends dec) wide H E NG N 𝒜 ≤
      Records.chance p.C False (Records.Typed.Givers.client enc (mat E) (suiteOf wide) H E NG N (translator κ K wide H E Ends 𝒜)) +
        twins (callsOf p Q a F) + alike p κ + ahead p κ K a + Drawn.guessed p K Q a := by
  obtain ⟨-, hc, -, -, -, hs, hd, hb, h64, -⟩ := h
  exact (Seeds.seedsEach p κ K H E Ends dec wide NG N 𝒜 Q a hc.2.1 h64 fun k => ⟨(hb k).1, (hb k).2.1⟩).trans
    (add_le_add_left (hT p κ K H E Ends dec 𝒜 NG N Q a F G hc hs hd hb) _)
end
theorem unforgeable_of (hT : ∀ wide, Translates wide) (hC : ∀ wide, Counts wide) (hU : Records.Typed.Givers.Unforgeable)
    (hW : Band.Records.Typed.Givers.Unforgeable) : Unforgeable := by
  refine fun p κ K H E Ends dec enc₀ 𝒜 NG N Q a F G L => ⟨fun h => ?_, fun h => ?_⟩
  · have s₁ := h.down (hT _) H E Ends NG N
    have s₂ := hU p (primitives p κ K) enc enc₀ (mat E) H E _ NG N _ _ L (h.fair (hC _) H E Ends) h.2.2.2.2.2.2.2.2.2.2.2
    refine (s₁.trans (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left s₂ _) _) _) _)).trans_eq ?_
    simp only [bound, price, ideal, Band.Records.Typed.oracle, suiteOf, Bool.false_eq_true, if_false]
    ring
  · have s₁ := h.down (hT _) H E Ends NG N
    have s₂ := (hW p (primitives p κ K) enc enc₀ (mat E) H E _ NG N _ _ L (h.fair (hC _) H E Ends) h.2.2.2.2.2.2.2.2.2.2.2).1
    refine (s₁.trans (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left s₂ _) _) _) _)).trans_eq ?_
    simp only [wideBound, price, ideal, suiteOf, if_true]
    ring
/-- The two bounds in one form. -/
theorem Unforgeable.either {p κ K H E Ends dec enc₀ wide NG N Q a F G L} (hU : Unforgeable) {𝒜} (h : Premises wide p κ K dec enc₀ 𝒜 Q a F G L) :
    game p κ K (fun g => machine (oracles κ g) H E Ends dec) wide H E NG N 𝒜 ≤
      ∑ g ∈ range NG, (World.plain H E).euf65 true L (forger p κ K H E Ends enc₀ 𝒜 wide N L g) + others p κ K H E Ends enc₀ 𝒜 wide NG N Q a F G L := by
  cases wide
  · refine ((hU p κ K H E Ends dec enc₀ 𝒜 NG N Q a F G L).1 h).trans_eq ?_
    simp only [bound, others, Bool.false_eq_true, if_false, sum_add_distrib, add_assoc]; rfl
  · refine ((hU p κ K H E Ends dec enc₀ 𝒜 NG N Q a F G L).2 h).trans_eq ?_
    simp only [wideBound, others, if_true, add_assoc]; rfl
theorem highBits_of (hU : Unforgeable) : HighBits := by
  intro p κ K H E Ends dec enc₀ 𝒜 wide NG N Q a F G L n pre R h
  refine ⟨(hU.either h).trans (add_le_add_left ?_ _), fun g => LowBits.Main.asks _ pre R n _ N (asks p κ K H E Ends enc₀ 𝒜 wide N L g)⟩
  have hs := sum_le_sum (s := range NG) fun g _ => (LowBits.Main.forTypicalKeys H E Stock.key L pre R n
    (forger p κ K H E Ends enc₀ 𝒜 wide N L g) fun s hs => Stock.key_short hs).1
  rwa [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hs
theorem toStandard_of (hU : Unforgeable) : ToStandard := by
  intro p κ K Ends dec enc₀ 𝒜 wide NG N Q a F G n X b pre R hb h H E B
  have step g := Standard.toStandard (X := X) hb pre R n N false (B g) (asks p κ K H E Ends enc₀ _ wide N b.tries g)
  exact ⟨(onBytes_le _ 𝒜 fun rho t _ _ w => (Standard.sound hb rho t w).1).trans
    ((hU.either h).trans (add_le_add_left (sum_le_sum fun g _ => (step g).1) _)), fun g => (step g).2⟩
set_option exponentiation.threshold 600 in
theorem figures : Figures := by
  intro p κ K Q a F G hN hr hK hQ ha hF hG Q₀ a₀ π z
  have c₁ : Q₀ ≤ 2 ^ 128 + 2 ^ 117 := by
    have : (2 ^ 23 + 32 * p.N) * (F + a) ≤ (2 ^ 23 + 32 * 2 ^ 20) * (2 ^ 90 + 2 ^ 74) := by gcongr
    simp only [Q₀, callsOf]; omega
  have c₂ : a₀ ≤ 2 ^ 89 := by simp only [a₀, movesOf]; omega
  have N : (p.N : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hN
  have k : (K : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hK
  have q₁ : (Q : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hQ
  have a₁ : (a : ℝ) ≤ 2 ^ 74 := by exact_mod_cast ha
  have d₁ : (Q₀ : ℝ) ≤ 2 ^ 128 + 2 ^ 117 := by exact_mod_cast c₁
  have d₂ : (a₀ : ℝ) ≤ 2 ^ 89 := by exact_mod_cast c₂
  have l₀ : 0 ≤ luck p := by unfold luck; positivity
  refine ⟨fun hT => ?_, fun hT => ?_⟩
  · have l : luck p ≤ (23951146041928082866135587776380551750 * 2 ^ 24 + 16 ^ 6) / (q : ℝ) ^ 16 := by
      have : p.T.choose (min (p.f + 2) (p.T / 2)) ≤ 23951146041928082866135587776380551750 :=
        (Nat.choose_le_choose _ hT).trans ((Nat.choose_le_middle _ 128).trans_eq Band.Records.Typed.choose_128)
      unfold luck; gcongr <;> exact_mod_cast ‹_›
    have T : (p.T : ℝ) ≤ 128 := by exact_mod_cast hT
    have s : 0 ≤ kemSpread κ := Real.iSup_nonneg fun _ => ENNReal.toReal_nonneg
    exact ⟨le_trans (b := ((128 + 1) * (2 ^ 128 + 2 ^ 117 + 3 * 2 ^ 89) + (2 ^ 20 + 128) * (2 ^ 20 + 5 * 2 ^ 89)) *
      ((23951146041928082866135587776380551750 * 2 ^ 24 + 16 ^ 6) / (q : ℝ) ^ 16)) (by unfold z; gcongr) (by norm_num [q]),
      fun _ => le_trans (b := 2 * 128 * 2 ^ 74 * 2 ^ 40 * (1 / 2 ^ 250)) (by unfold ahead; gcongr) (by norm_num)⟩
  have T : (p.T : ℝ) ≤ 25 := by exact_mod_cast hT
  have l := luck_le hT hr
  have one : (((p.T : ℝ) + 1) * (Q₀ + 3 * a₀) + (p.N + p.T) * (p.N + 5 * a₀)) * luck p ≤ 1 / 2 ^ 188 :=
    le_trans (b := ((25 + 1) * (2 ^ 128 + 2 ^ 117 + 3 * 2 ^ 89) + (2 ^ 20 + 25) * (2 ^ 20 + 5 * 2 ^ 89)) * (5200301 * 2 ^ 24 / (q : ℝ) ^ 16))
      (by gcongr) (by norm_num [q])
  refine ⟨one, ?_⟩
  have e : π.bare.clash = π.clash := rfl
  have s : π.bare.slots = K := rfl
  simp only [Band.Records.Typed.oracle, Records.guesses, Records.Typed.clashes, Bridge.twins, Drawn.guessed, e, s]
  push_cast
  generalize (K : ℝ) ^ 2 * π.clash = w
  refine le_trans (b := 1 / 2 ^ 188 + ((4 * ((25 + 1) * (2 ^ 128 + 2 ^ 117 + 3 * 2 ^ 89)) + 2 * 2 ^ 20 * (2 ^ 20 + 5 * 2 ^ 89) + 2 * (2 ^ 40) ^ 2) / 2 ^ 256 +
    8 * (2 ^ 20) ^ 2 * (2 ^ 40 + 2) * ((25 + 1) * (2 ^ 128 + 2 ^ 117 + 3 * 2 ^ 89) + (2 ^ 20 + 5 * 2 ^ 89) + 1) ^ 2 / 2 ^ 512 + w) +
    (25 + 4) ^ 4 * (2 ^ 128 + 2 ^ 117 + 1) ^ 2 / 2 ^ 512 + (2 * (2 ^ 128 + 2 ^ 117)) ^ 2 / 2 ^ 512 +
    ((128 * 2 ^ 128 + (2 ^ 20) ^ 2) / 2 ^ 256 + ((2 ^ 20 + 2 ^ 40 + 4 * 2 ^ 74) * 2 ^ 128 + (2 ^ 20 + 2 ^ 40) ^ 2 + 5 * (2 ^ 74) ^ 2) / 2 ^ 512))
    (by gcongr) ?_
  have key {x₁ x₂ x₃ x₄ x₅ x₆ y : ℝ} (h : x₁ + x₂ + x₃ + x₄ + x₅ + x₆ ≤ y) : x₁ + (x₂ + x₃ + w) + x₄ + x₅ + x₆ ≤ y + w := by linarith
  exact key (by norm_num)
end Gyre.Party.Many.Each
