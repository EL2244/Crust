import Aggregate.Inner.Proof.Game.Shape
import Aggregate.Inner.Proof.GameBase.Wit
import Aggregate.Outer.Proof.Decoder.Top
open Aggregate.Iop.Fields


open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop.Oracle Aggregate.Iop.WalkGame
open Aggregate.Iop.Inner hiding Count Middle Filled IsClear linkAt link1 FrontAStmt LinkOneStmt LinkWeightStmt FrontLiveStmt LinesStmt leafVal leafItem packB frontB leafCol Checks FrontBStmt itemLen StepStmt MachineStmt BaseStmt step_checks
open Aggregate.Iop.InnerGame hiding half IsC0 trees Pinned Head Reader reading counts outline_eq runs_r7 runs_machine_of runs_machine runs_link1

namespace Aggregate.Iop.Mod.InnerGame

open Aggregate.Iop.Fields (K E4)

attribute [local irreducible] positions

section Rows
variable {Row : Type} {wd : Row → ℕ → K}

theorem exists_c0 (hw : ∀ f : ℕ → K, ∃ r, ∀ i < 358, wd r i = f i) {Z : Statement} (h : Pinned Z) :
    ∃ c₀, IsC0 wd Z c₀ := by
  have hn : np Z.pins.n % 2 = 0 ∧ np Z.pins.n ≤ 140 := by
    rcases pins_cases h with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> decide
  have e144 : pinned.cols = 144 := by decide
  choose row hrow using hw
  let f : ℕ × ℕ → ℕ → K := fun x i => if i < (292 + np Z.pins.n) / 2 then
    leafItem pinned β Z.l Z.pins.n 0 x i else
    leafItem pinned β Z.l Z.pins.n 1 x (i - (292 + np Z.pins.n) / 2)
  refine ⟨fun j => row (f (if e : ∃ x : ℕ × ℕ, x.1 < 512 ∧ index Z.pins.capLog x = j
    then e.choose else 0)), fun x hx π w => ?_⟩
  have hx' := ((mem_positions x).1 (mem_coe.2 hx)).1
  have e : ∃ y : ℕ × ℕ, y.1 < 512 ∧ index Z.pins.capLog y = index Z.pins.capLog x := ⟨x, hx', rfl⟩
  simp only [dif_pos e, index_inj _ e.choose_spec.1 hx' e.choose_spec.2]
  unfold half
  split_ifs with h0 h1 h1
  · rw [hrow _ _ (by omega), h0]
    simp only [f, zero_add, if_pos (show w < (292 + np Z.pins.n) / 2 by omega)]
  · rw [leafItem, if_pos h0, if_neg (by omega)]
  · obtain rfl : π = 1 := by omega
    rw [hrow _ _ (by omega)]
    simp only [f, if_neg (show ¬ (292 + np Z.pins.n) / 2 + w < (292 + np Z.pins.n) / 2 by omega),
      Nat.add_sub_cancel_left]
  · rw [leafItem, if_neg h0, if_neg (by omega)]

end Rows

theorem inner_live {Row : Type} [Inhabited Row] (wd : Row → ℕ → K) (e4 : (Fin 4 → K) → E4)
    {h : Head} (ok : h.Ok) (ρ : MessageClaim.MsgList) (R : ℕ → ℕ → ℕ → ℕ → ℤ) (ws : ℕ → ℕ → Row) (a : Tab K) :
    let Z := h.on ρ R
    IsC0 wd Z (ws 0) → (∀ f : ℕ → K, ∃ r, ∀ i < 128, wd r i = f i) → Function.Surjective e4 →
    Z.Counted → On h.pins.g₀ h.ids₁ a → a ≠ 0 →
    Commits cm h.pins.g₀ h.ids₁ a (fun x => column wd h.ids₁ (ws 1 x)) →
    Z.parts.Circuit a → Z.parts.Ring a → Z.parts.Tie a →
    Filled pinned h.pins.n h.s (Z.old.slotsOf a) →
    ¬ Doomed (ENNReal.ofReal (1 / 2 ^ 24 : ℚ)) (fun out => ∀ c ∈ out, c.Holds Z.old.data)
      ((innerQ wd e4 (h.on ρ 0)).tree ws) := fun hc hw he h1 h3 h4 h5 h6 h7 h8 h9 hd =>
  (pinned_live _ ok.1 _ _ _ _ a _ ok.2.2.1 ok.2.2.2 h1 h3 h4 h5 h6 h7 h8 h9).2
    ((inner_tree Row wd e4 h ρ R ws _ _ ok hc).2 hw he hd)

end Aggregate.Iop.Mod.InnerGame
