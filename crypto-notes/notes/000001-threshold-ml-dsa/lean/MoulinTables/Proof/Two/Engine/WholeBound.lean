import MoulinTables.Statement.Two.Engine.Whole
import MoulinTables.Proof.Two.Fine
import MoulinTables.Proof.Engine.WholeBound

/-! # The whole bound on the engine as specified, in two rounds -/
noncomputable section
set_option exponentiation.threshold 800
namespace MoulinTables.Two.Run
open Common Common.KeyOnly Finset SeedEngine Opened
open MoulinCores (bits)
open MoulinCores.Join
open MoulinTables.Run (Capped)

theorem collisions_le {h m : ℕ} (hh : h ≤ 2 ^ 128) (hm : m ≤ 258 * 2 ^ 128) :
    (((h + 1088 * m : ℕ) : ℝ) + 2 ^ 18 * ((49 * m : ℕ) + 1)) ^ 2 * bits 512 ≤ bits 188 := by
  have a : ((h + 1088 * m : ℕ) : ℝ) ≤ 2 ^ 149 := by exact_mod_cast (by omega : h + 1088 * m ≤ 2 ^ 149)
  have b : ((49 * m : ℕ) : ℝ) ≤ 49 * 258 * 2 ^ 128 := by exact_mod_cast (by omega : 49 * m ≤ 49 * 258 * 2 ^ 128)
  rw [bits_ofNat 512, bits_ofNat 188]
  calc _ ≤ ((2 : ℝ) ^ 149 + 2 ^ 18 * (49 * 258 * 2 ^ 128 + 1)) ^ 2 * (1 / 2 ^ 512) := by gcongr
    _ ≤ _ := by norm_num
theorem relayed_le {p : Profile} {F : Frame p} {c : Tally} {q r : ℕ} (most : F.most ≤ 128) (k : Capped c q r) : F.relayed c + r ≤ 258 * 2 ^ 128 := by
  obtain ⟨-, -, fn, -, moves, -, hr, -, items⟩ := k
  have := Nat.mul_le_mul most (show 4 * c.items + 2 * c.fn ≤ 4 * 2 ^ 100 + 2 * 2 ^ 128 by omega)
  simp only [Frame.relayed]; omega
theorem power_le {N : ℕ} (hN : N ≤ 25) {x y a : ℝ} (h : x ≤ y) :
    factors N * (2 ^ (0.21 + a / 256) * max x (bits a)) ≤ 1.002 * 2 ^ (0.21 + a / 256) * max y (bits a) := by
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
  have two := top p F C C' X V L z b N c q r ε δ ((deploys p F D _ ε ok).1 C C' sub) f₆ f₁ f₂ f₃ b₁ b₂ f₄ f₅ r₁ r₂ r₃ r₄ b₃ b₄ r₅ r₆ l₁ l₂ l₃ l₄ cap
    c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉
  have three := setup _ V X.profile W c.d c.e s₁ s₂ s₃ s₄ sized
  have rest : V.O.rest ≤ 1 / 2 ^ 124 + 1 / 2 ^ 105 := by
    have i : (Fintype.card V.P.Id : ℝ) ≤ 2 ^ 64 := by exact_mod_cast s₃
    generalize V.O = O
    cases O
    · exact (add_le_add le_rfl (div_le_div_of_nonneg_right i (by positivity))).trans (by norm_num)
    · norm_num [Origin.rest]
  have four := power_le (a := a) f₁ (add_le_add (le_refl (World.rom.nma65 true B)) (collisions_le c₁ m))
  have join {x t e₁ e₂ e₃ f u v w w' S R y : ℝ} (h : x ≤ t + e₁ + e₂ + e₃ + f * (u + v)) (k : e₁ + e₂ + e₃ + f * u < w) (h₃ : t ≤ S + R)
      (h₄ : R ≤ 1 / 2 ^ 124 + 1 / 2 ^ 105) (h₅ : f * v ≤ y) (h₆ : w + (1 / 2 ^ 124 + 1 / 2 ^ 105) ≤ w') : x < S + w' + y := by linarith [mul_add f u v]
  exact ⟨fun row => join one (two.1 row) three rest four (by rw [bits_ofNat 117, bits_ofNat 104]; norm_num),
    join one two.2 three rest four (by rw [bits_ofNat 94]; norm_num)⟩

end MoulinTables.Two.Run
