import MoulinTables.Statement.Engine.Whole
import MoulinTables.Proof.Fine
import Common.Ladder.Main
import MoulinTables.Proof.Engine.Digest.Sum

/-! # The whole bound on the engine as specified -/
noncomputable section
set_option exponentiation.threshold 800
namespace MoulinTables.Run
open Common Common.KeyOnly Finset SeedEngine Opened
open MoulinCores (bits)
open MoulinCores.Join

theorem collisions_le {h m : ℕ} (hh : h ≤ 2 ^ 128) (hm : m ≤ 1538 * 2 ^ 128) :
    (((h + 544 * m : ℕ) : ℝ) + 2 ^ 18 * ((33 * m : ℕ) + 1)) ^ 2 * bits 512 ≤ bits 188 := by
  have a : ((h + 544 * m : ℕ) : ℝ) ≤ 2 ^ 149 := by exact_mod_cast (by omega : h + 544 * m ≤ 2 ^ 149)
  have b : ((33 * m : ℕ) : ℝ) ≤ 33 * 1538 * 2 ^ 128 := by exact_mod_cast (by omega : 33 * m ≤ 33 * 1538 * 2 ^ 128)
  rw [bits_ofNat 512, bits_ofNat 188]
  calc _ ≤ ((2 : ℝ) ^ 149 + 2 ^ 18 * (33 * 1538 * 2 ^ 128 + 1)) ^ 2 * (1 / 2 ^ 512) := by gcongr
    _ ≤ _ := by norm_num
theorem relayed_le {p : Profile} {F : Frame p} {c : Tally} {q r : ℕ} (most : F.most ≤ 512) (k : Capped c q r) : F.relayed c + r ≤ 1538 * 2 ^ 128 := by
  obtain ⟨-, -, fn, -, moves, -, hr, -, items⟩ := k
  have := Nat.mul_le_mul most (show 6 * c.items + 3 * c.fn ≤ 6 * 2 ^ 100 + 3 * 2 ^ 128 by omega)
  simp only [Frame.relayed]; omega
theorem power_le {N : ℕ} (hN : N ≤ 25) {x y a : ℝ} (h : x ≤ y) :
    factors N * (2 ^ (0.19 + a / 256) * max x (bits a)) ≤ 1.002 * 2 ^ (0.19 + a / 256) * max y (bits a) := by
  have f := factors_le hN
  have : 0 ≤ max x (bits a) := (bits_pos a).le.trans (le_max_right ..)
  rw [mul_assoc]
  exact mul_le_mul (f.2.trans (by norm_num)) (mul_le_mul_of_nonneg_left (max_le_max h le_rfl) (by positivity)) (by positivity) (by norm_num)

attribute [local irreducible] forger Wire.translate Wire.moving Frame.translate Frame.carried Frame.Layers.unpadded Frame.Digests.undigested Frame.Digests.play Asks in
theorem wholeBound (bound : DeployedOnDigests) (top : TopNumbers) (setup : SetupFigures) (deploys : Deploys) : WholeBound := by
  intro p F D z ε d N ok fit dev cap C C' sub X V L G δ P b c q r s a vok near S sized k calls signs W B
  refine ⟨(fineAsSpecified p F C C' X V N s).2 L G P c q r calls signs,
    (Ladder.Main.keyOnlyForgery .rom true Stock.key 55 B).1 Ladder.Main.worlds.1.1, ?_⟩
  have one := bound p F D z ε d N ok fit dev cap C C' sub V L G δ P b c q r a vok near calls
  obtain ⟨⟨f₁, f₂, f₃, f₄, f₅, f₆⟩, ⟨b₁, b₂, b₃, b₄⟩, ⟨r₁, r₂, r₃, r₄, r₅, r₆⟩, ⟨l₁, l₂, l₃, l₄⟩, s₁, s₂, s₃, s₄⟩ := S
  have m := relayed_le f₂ k
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉⟩ := k
  have two := (top p F C C' X V L z b N c q r ε δ ((deploys p F D _ ε ok).1 C C' sub) f₆ f₁ f₂ f₃ b₁ b₂ f₄ f₅ r₁ r₂ r₃ r₄ b₃ b₄ r₅ r₆ l₁ l₂ l₃ l₄ cap
    c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉).2
  have three := setup _ V X.profile W c.d c.e s₁ s₂ s₃ s₄ sized
  have rest : V.O.rest ≤ 0.001 * bits 94 := by
    have i : (Fintype.card V.P.Id : ℝ) ≤ 2 ^ 64 := by exact_mod_cast s₃
    rw [bits_ofNat 94]
    generalize V.O = O
    cases O
    · exact (add_le_add le_rfl (div_le_div_of_nonneg_right i (by positivity))).trans (by norm_num)
    · norm_num [Origin.rest]
  have four := power_le (a := a) f₁ (add_le_add (le_refl (World.rom.nma65 true B)) (collisions_le c₁ m))
  have join {x t e₁ e₂ e₃ f u v w S R y : ℝ} (h : x ≤ t + e₁ + e₂ + e₃ + f * (u + v)) (k : e₁ + e₂ + e₃ + f * u < 1.002 * w) (h₃ : t ≤ S + R)
      (h₄ : R ≤ 0.001 * w) (h₅ : f * v ≤ y) : x < S + 1.003 * w + y := by linarith [mul_add f u v]
  exact join one two three rest four

end MoulinTables.Run
