import MoulinTables.Statement.Engine.Work
import MoulinTables.Proof.Engine.Work.Numbers
import MoulinTables.Proof.Fine
import MoulinTables.Proof.Engine.Specified.Whole
import Common.Ladder.Main

/-! # The bounds in one count of work, in three rounds -/
noncomputable section
set_option exponentiation.threshold 1000
namespace MoulinTables.Run
open Common Common.KeyOnly Finset Classical SeedEngine Opened
open MoulinCores (bits)
open MoulinCores.Join

attribute [local irreducible] forger Wire.translate Wire.moving Frame.translate Frame.through Frame.onMessagesShown Asks in
theorem inWork (bound : DeployedBound) : InWork := by
  intro p F D d N W s a ok fit dev hN most dg mac cap one hW C C' sub P calls signs X B
  refine ⟨(fineCalls p F C C' X N W s).2 P fun w => ⟨(calls w).1, signs w⟩, ?_⟩
  have main := (bound p F D _ _ d N ok fit dev cap C ((card_le_card sub).trans C'.2.le)).2 C' sub P W W W W W a calls
  have m : W + 6 * F.most * W ≤ 3073 * W := by have := Nat.mul_le_mul_right W (show 6 * F.most ≤ 3072 by omega); omega
  have e := Work.engine hW hN ok.fields.2.1 ok.fields.2.2.1 ok.fields.2.2.2
  have t := Work.behind hW (Q := N) (n := W + (W + 6 * F.most * W)) (h := W + 544 * (W + 6 * F.most * W)) (m := 33 * (W + 6 * F.most * W)) (u := 1671713) (v := 101410) (t := 3074)
    hN .three (y := solved B) (a := a) (e := 0.19 + a / 256) (o := 0.9 / 2 ^ 230) (o' := bits 234) (le_refl (bits 256)) (by omega) (by omega) (by omega)
    ((Ladder.Main.keyOnlyForgery .rom true Stock.key 55 B).1 Ladder.Main.worlds.1.1) (by norm_num) (by rw [bits_ofNat 234]; norm_num)
  have p0 : parts 0 = 0 := by decide
  have w : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  simp only [Frame.error, p0, dg, mac, mul_zero, add_zero, floor, endTerm] at main
  rw [Nat.cast_add W] at t
  refine main.trans ((add_le_add e t).trans ?_)
  rw [show Row.three.farBits = 160 from rfl]
  generalize (1.002 : ℝ) * 2 ^ (_ : ℝ) * max _ _ = y
  rw [bits_ofNat 230]; linarith

attribute [local irreducible] forger Wire.translate Wire.moving Frame.translate Frame.carried Frame.Layers.unpadded Frame.Digests.undigested Frame.Digests.play Asks in
theorem digestsInWork (bound : DeployedOnDigests) (deploys : Deploys) : DigestsInWork := by
  intro p F D z ε d N W ok fit dev cap low hW C C' sub X V L G δ P b c q r s a vok near S sized k calls signs A B
  refine ⟨(fineAsSpecified p F C C' X V N s).2 L G P c q r calls signs, ?_⟩
  have main := bound p F D z ε d N ok fit dev cap C C' sub V L G δ P b c q r a vok near calls
  obtain ⟨⟨f₁, f₂, f₃, f₄, f₅, f₆⟩, ⟨b₁, b₂, b₃, b₄⟩, ⟨r₁, r₂, r₃, r₄, r₅, r₆⟩, ⟨l₁, l₂, l₃, l₄⟩, s₁, s₂, s₃, s₄⟩ := S
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉⟩ := k
  have J := (deploys p F D _ ε ok).1 C C' sub
  have sq : p.N ^ 2 ≤ 625 := Nat.pow_le_pow_left f₁ 2
  have m : F.relayed c + r ≤ 1539 * W := by
    have := Nat.mul_le_mul f₂ (show 6 * c.items + 3 * c.fn ≤ 6 * 2 ^ 100 + 3 * W by omega)
    simp only [Frame.relayed]; omega
  have e₁ := Work.setup low V X.profile A c.d c.e s₁ s₂ s₃ s₄ sized
  have e₂ := Work.figures hW low V X.profile z b c.raw c.fn (c.steps + p.N ^ 2) (by simpa using f₁) (Step.sets_le f₁ _) rfl (show p.N + 2 ≤ 27 by omega)
    ((card_le_card (t := {.two, .more false, .more true}) (by rintro (_ | m | _ | _) - <;> first | exact m.elim | simp)).trans card_le_three)
    (fun r _ => r₁ ▸ J.residues r) f₃ b₁ b₂ f₄ f₅ r₁ r₂ r₃ r₄ b₃ b₄ r₅ r₆ c₂ c₃ (by omega)
  have e₃ := Work.layers hW f₁ l₄ c₆ c₇ c₅
  have t := Work.behind hW (Q := N) (n := c.h' + r + (F.relayed c + r)) (h := c.h + 544 * (F.relayed c + r)) (m := 33 * (F.relayed c + r)) (u := 837217) (v := 50788) (t := 1541)
    f₁ .three (y := solved B) (a := a) (e := 0.19 + a / 256) (o := 0.9 / 2 ^ 232) (o' := bits 236) f₆ (by omega) (by omega) (by omega)
    ((Ladder.Main.keyOnlyForgery .rom true Stock.key 55 B).1 Ladder.Main.worlds.1.1) (by norm_num) (by rw [bits_ofNat 236]; norm_num)
  have w : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  simp only [Frame.Digests.cost, Frame.Layers.cost, f₃, l₁, l₂, l₃, floor, endTerm] at main
  rw [Nat.cast_add (c.h' + r)] at t
  have join {x t₁ t₂ t₃ t₄ t₅ u₁ u₂ u₃ u₅ y : ℝ} (h : x ≤ t₁ + t₂ + t₃ + t₄ + t₅) (h₁ : t₁ ≤ u₁) (h₂ : t₂ ≤ u₂) (h₃ : t₃ + t₄ ≤ u₃) (h₅ : t₅ ≤ u₅)
      (h₆ : u₁ + u₂ + u₃ + u₅ ≤ y) : x ≤ y := by linarith
  refine join main e₁ e₂ e₃ t ?_
  rw [show Row.three.farBits = 160 from rfl]
  generalize (1.002 : ℝ) * 2 ^ (_ : ℝ) * max _ _ = y
  rw [bits_ofNat 232]; linarith

end MoulinTables.Run
