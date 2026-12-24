import Block.Active.Proof.Apart.Calls
import Block.Active.Proof.Apart.Tools
import Block.Active.Proof.Apart.Three
import Block.Active.Proof.Wire.MidMove
import MoulinUnaided.Proof.EngineWire.Toss
import Block.Active.Proof.Wire.Names
import Block.Active.Proof.Wire.Ideal
import Block.Active.Proof.Apart.Split
/-! # An adversary that cuts sides gives one in the engine's network -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.EngineWire.Apart
open MoulinUnaided.EngineWire
open Moulin.Engine (distM pieces)
open Common Common.Channels MoulinBlock.Engine Classical Function
open scoped ENNReal
variable {G : Setup} {α : Type} {F : Face G} {Γ : Suite G}

/-- From a random function of plain inputs to ideal tags, ciphertexts and tosses. -/
theorem open_mid (ρ : Rules G) (L : Limits) (K : After F α) {A : Attacker F Γ α} {n q} (hA : Bounded A n q) :
    (Env.random K.ν).Pr (aside (fun _ => unif _) (openGame ρ L K A)) ≤ (Env.random K.ν).Pr (midGame ρ L K A) + guesses Γ n q := by
  have calls {o : Prim Γ → Bool} {a b c} (w : Weighs o a b c) : (whole ρ L K A).Calls o ((256 * a + 4 * c) * n + b * q) :=
    fun s y => calls_inside _ _ (calls_wired w L hA _) _
  have c := prims_le Tosses.claim (calls (o := isTest) (a := 1) (b := 0) (c := 0) fun x => by simp)
    (calls (o := isHash) (a := 0) (b := 1) (c := 0) fun x => by simp) (calls (o := isStep) (a := 0) (b := 0) (c := 1) fun x => by simp)
  rw [← open_whole, ← mid_whole] at c
  have fin (x : ℝ≥0∞) (hx : x ≠ ⊤) : x / Fintype.card Piece ≠ ⊤ := ENNReal.div_ne_top hx (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have f1 := fin (2 * (((256 * 0 + 4 * 0) * n + 1 * q + ((256 * 0 + 4 * 1) * n + 0 * q) * 130 : ℕ) : ℝ≥0∞) ^ 2) (by finiteness)
  have f2 : (((256 * 1 + 4 * 0) * n + 0 * q : ℕ) : ℝ≥0∞) * (Fintype.card Γ.Tag : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp)
  have r := toReal_le_add (mean_ne_top _ fun _ => ind_le_one _) (ENNReal.add_ne_top.2 ⟨f2, by
    unfold Tosses.guesses; exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨f1, f1⟩, f1⟩⟩) c
  unfold Tosses.guesses at r
  rw [ENNReal.toReal_add f2 (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨f1, f1⟩, f1⟩),
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨f1, f1⟩) f1, ENNReal.toReal_add f1 f1] at r
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
    ENNReal.toReal_inv, card_cast card_piece] at r
  have p (x : Prog K.Z K.V Prop) : (Env.random K.ν).Pr x = (mean (lawWith (ro K.ν) x fun _ => none) fun r => ind r.1).toReal := by
    rw [Env.pr_eq_mean]; exact congrArg _ (mean_pure ..)
  rw [← p, ← p] at r
  have g : guesses Γ n q = 256 * n * (Fintype.card Γ.Tag : ℝ)⁻¹ + 3 * (2 * (q + 520 * n : ℝ) ^ 2 / 2 ^ 512) := by
    rw [guesses]; generalize (2 : ℝ) ^ 512 = y; ring
  rw [g]
  push_cast at r
  rw [show (0 * n + 1 * q + (4 * n + 0 * q) * 130 : ℝ) = q + 520 * n by ring, zero_mul, add_zero] at r
  linarith
theorem toNetwork : ToNetwork := fun G α K ρ Γ L B n q hG hρ hK hB => by
  intro P
  obtain ⟨h₁, h₂⟩ : Prog.Same _ _ ∧ ∀ x, Prog.Same _ _ := actAlike G α K.face P ρ Γ L B
  rw [aside, ((h₁.serve _ _).map _).pr _, chance_same _ h₂]
  exact (open_mid ρ L P hB.bounded).trans (add_le_add_left
    ((middle shapes nevers plants G α K ρ Γ L _ n q hG hρ hK hB.bounded).trans (ideals G α K ρ Γ L _ hG hρ)) _)
theorem below_aside {O X Y : Type} {RO : O → Type} [Fintype Y] [Nonempty Y] (E : Env O RO) {p p' : Prog (O ⊕ X) (Two RO fun _ => Y) Prop}
    (h : p.Below p') : E.Pr (aside (fun _ => unif Y) p) ≤ E.Pr (aside (fun _ => unif Y) p') := by
  rw [← OneKey.pr_tabled, ← OneKey.pr_tabled]; exact h.pr _
theorem Asks.guarded (Φ : Wider Γ) {A : Cutter F Γ α} {n q} (h : Asks A n q) : EngineWire.Asks (guarded Φ A) n q :=
  ⟨sameMoves _ _ _ _ Φ A _ n (fun _ _ _ _ _ _ => rfl) fun x => (h.messages x).of_le fun y => by
      rcases y with ((_ | _ | _ | _ | _ | _ | _) | _) | _ <;> exact id,
    sameMoves _ _ _ _ Φ A _ q (fun _ _ _ _ _ _ => rfl) fun x => (h.hashes x).of_le fun y => by
      rcases y with ((_ | _ | _ | _ | _ | _ | _) | _) | _ <;> exact id, h.tosses⟩
attribute [local irreducible] game gameOne gameTwo gameThree openParts guarded compileParts guesses Prog.Below Prog.Calls aside Env.Pr in
theorem compiles_of (h₁ : ToOne) (h₂ : ToTwo) (h₃ : Guarded) : Compiles := fun G α K ρ Γ Φ L A n q hG hρ hK hA => by
  intro P
  let E := Env.random P.ν
  have a₁ : (game Φ ρ L P A).Below (gameOne Φ ρ L P A) := h₁ _ _ _ _ Φ ρ L P A
  have a₂ : E.Pr (aside (fun _ => unif _) (gameOne Φ ρ L P A)) ≤
    E.Pr (aside (fun _ => unif _) (Prod.fst <$> (gameTwo Φ ρ L P A).serve probe fun _ => none)) := h₂ _ _ _ _ Φ ρ L P A
  have a₃ : (gameTwo Φ ρ L P A).Calls Sum.isRight (256 * n) := fewTests _ _ _ _ Φ ρ L P A n q hA
  have a₄ : (gameThree Φ ρ L P A).Below (openParts ρ L P (guarded Φ A)) := fromThree _ _ _ _ Φ ρ L P A
  have b := guess _ _ _ _ (OneKey.tabled E (Handle G × In G) (Γ.Tag × Dealt)) _ _ a₃
  rw [OneKey.pr_tabled, OneKey.pr_tabled, Nat.cast_mul, Nat.cast_ofNat] at b
  have c := (fixed _ _ _ _ E ((gameTwo Φ ρ L P A).via refuse) (gameThree Φ ρ L P A) (h₃ _ _ _ _ Φ ρ L P A hρ)).trans
    ((below_aside E a₄).trans (toNetwork G α K ρ Γ L _ n q hG hρ hK (hA.guarded Φ)))
  exact ((below_aside E a₁).trans a₂).trans (b.trans (add_le_add_left c _))
end MoulinBlock.EngineWire.Apart
