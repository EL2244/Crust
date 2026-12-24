import Common.Hops.Proof.TableName
import Graupel.Flat.Proof.Costs.Numbers
import Graupel.Flat.Proof.Plan.All
import Graupel.Proof.UpPad
/-! # Flat Graupel: the hops joined -/
noncomputable section
namespace Graupel.Flat
open Classical Finset Function Common Common.Threshold Real
open Graupel.Proof
open Graupel.Flat.Signer
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N)

theorem sized : Sized caps := ⟨le_rfl, le_rfl, rfl⟩
theorem chance_nonneg {I Q α : Type} {R : Q → Type} (Γ : Game I R α) (B : I → Prog Q R α) : 0 ≤ Γ.chance B :=
  ENNReal.toReal_nonneg
theorem forge_le_one : forge F T N C A ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one ..)
theorem machinery_nonneg : 0 ≤ machinery F T N C A :=
  add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _))
    (sum_nonneg fun _ _ => abs_nonneg _)) (mul_nonneg (by positivity) (abs_nonneg _))
theorem gather {p a b i i' r l f u x y z ε w : ℝ} (s₁ : p ≤ a + b + x + i) (s₂ : i ≤ i' + y) (s₃ : i' ≤ r) (s₄ : r ≤ l + z)
    (s₅ : l ≤ f + (ε + w)) (s₆ : f ≤ u) : p ≤ a + b + ε + (x + y + z + w) + u := by linarith

variable {F T N C A} (h : Hops) {qH M : ℕ} (b : Bounded F T N A qH M)
include h b
/-- From the real game to the ideal signer. -/
theorem above {ε : ℝ} (tn : T ≤ N) (most : N ≤ 128) (few : #C < T) (pos : 0 ≤ ε) (right : E.Correct ε) :
    let k : ℝ := (qH + 1792 * M : ℕ) + 9 * ((673 * M : ℕ) + 2) + 2 ^ 64
    forge F T N C A ≤ advPrf F T N C A + advCollision F T N C A + ε +
      (1 / 2 ^ 257 + (qH + 2 ^ 13 * (M + 2)) ^ 2 / 2 ^ 512 + (k / 2 ^ 319 + k ^ 2 / 2 ^ 512 + 1 / 2 ^ 257) + 2 ^ (-193 : ℝ)) +
      (1.0045 * (sign caps F.name).chance (central F T N C A)) ^ (4095 / 4096 : ℝ) := by
  intro k
  obtain ⟨calls, sends, -⟩ := h.through E F T N C A qH M b
  have obeys := h.ordered E F T N C A tn most few
  have s₁ := h.outer E F T N C A tn most few
  have s₂ := h.mus E F T N C A tn most few qH M b
  have s₃ := h.mirrors E F T N C A tn most few
  have s₄ := h.seals E F T C _ _ _ calls sends
  have s₅ := (h.waits E F T N C _ obeys).trans <|
    (Up.Pad.uniform (pads C) (fun x y e => (Classical.em (x = y)).imp_right fun u => ⟨e, u⟩) _).trans <|
    (h.agrees E F T N C _ few obeys).trans <| (Hop.Moment.renames.2 ..).le.trans <| (h.drawn E F T C _).trans <|
    h.asked h.rare h.fitted E F T C ε _ few pos right
  have s₆ := (h.floods _ _ Top.dist caps.bits ((asks F T C).run ((toSums F C).run ((toSteps F T N C).run A))) (show 10 ≤ 400 by norm_num)).trans
    (rpow_le_rpow (mul_nonneg (by norm_num) (chance_nonneg ..))
      (mul_le_mul_of_nonneg_left (h.known h.fitted E F T C _ few) (by norm_num)) (by norm_num))
  exact gather s₁ s₂ s₃ s₄ s₅ s₆
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 1500 in
/-- From the ideal signer to the game in which shut attempts show uniform values. -/
theorem below : let m : ℝ := (qH + 3584 * M + 5 : ℕ) + 2 ^ 67
    (sign caps F.name).chance (central F T N C A) ≤ splitFactor * (machinery F T N C A +
      (1 / 2 ^ 1480 + m / 2 ^ 319 + m / 2 ^ 320 + (m / 2 ^ 325 + 1 / 2 ^ 199) + m / 2 ^ 319) +
      (lateGame caps .hidden).chance (freshBlocks F T N C A)) := by
  intro m
  obtain ⟨-, -, upper, lower, -⟩ := h.through E F T N C A qH M b
  have asks := (h.costs E F T N C A qH M b).2.2.2.2.2.1
  have lock : advLock F T N C A = ∑ j : Fin 4, Lock.advantage (2 ^ caps.bits)
    ((Lock.reduction (setting caps) j.castSucc).run ((toLock caps).run (freshBlocks F T N C A)) ()) :=
    sum_congr rfl fun j _ => lock_eq (asks j)
  have last : advLast F T N C A = Lock.advantage (2 ^ caps.bits) ((toLast caps).run (freshBlocks F T N C A) ()) := rfl
  have unlock : 2 ^ 60 * advUnlock F T N C A =
      caps.tries * advantage (unlockProblem caps.bits) ((toUnlock caps).run (freshBlocks F T N C A) ()) :=
    congrArg (· * advUnlock F T N C A) (by norm_num [caps])
  have s₁ := h.blocks caps _ _ sized upper
  have s₂ := h.last caps _ _ sized lower
  have s₃ := h.keyed h.splice caps (freshBlocks F T N C A)
  have s₄ := h.fresh h.spread h.parts caps _ _ sized lower
  have s₅ := h.locks caps _ _ sized lower
  have s₆ := h.unlock caps (freshBlocks F T N C A) sized
  refine (h.rows caps F.name _).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [← lock] at s₅
  rw [← last] at s₂
  rw [← unlock] at s₆
  rw [machinery, advOpening, advCircular, advGenerator, ← tableless]
  rw [← freshBlocks] at s₁
  linarith
set_option exponentiation.threshold 1500 in
/-- The bound for any ending: y bounds the game in which no step reads the key, beside terms on oracle calls. -/
theorem ended {ε y : ℝ} (tn : T ≤ N) (most : N ≤ 128) (few : #C < T) (pos : 0 ≤ ε) (right : E.Correct ε) (y0 : 0 ≤ y)
    (ending : let m : ℝ := (qH + 3584 * M + 5 : ℕ) + 2 ^ 67; (plain caps).chance (freshBlocks F T N C A) ≤
      y + (LastMessage.unseen * (m / 2 ^ 325) + (m / 2 ^ 512 + 1 / 2 ^ 197))) :
    forge F T N C A ≤ bound (calls qH M) ε (advPrf F T N C A + advCollision F T N C A) (machinery F T N C A) y := by
  have q0 : (0 : ℝ) ≤ qH := qH.cast_nonneg
  have M0 : (0 : ℝ) ≤ M := M.cast_nonneg
  have top := above h b tn most few pos right
  have low := below (C := C) h b
  obtain ⟨Z, Z0, room, last⟩ := Numbers.inside y0
    (le_add_of_nonneg_left (Nat.cast_nonneg _)) (chance_nonneg ..) (chance_nonneg ..)
    (h.false h.peeks caps _ sized) (h.early caps _) (h.rejects caps _ sized) ending
  dsimp only at top low
  push_cast at top low last
  have tiny := Two.Flood.two_small (k := 193) 193 (by norm_num)
  have tiny0 := rpow_nonneg zero_le_two (-193 : ℝ)
  have n0 : 0 ≤ calls qH M := by unfold calls; positivity
  have a : (qH + 2 ^ 13 * (M + 2) : ℝ) ^ 2 ≤ calls qH M ^ 2 := pow_le_pow_left₀ (by positivity) (by unfold calls; linarith) 2
  have k : (qH + 1792 * M + 9 * (673 * M + 2) + 2 ^ 64 : ℝ) ≤ calls qH M := by unfold calls; linarith
  have k' := pow_le_pow_left₀ (by positivity) k 2
  have m : (qH + 3584 * M + 5 + 2 ^ 67 : ℝ) ≤ 1.01 * calls qH M := by unfold calls; linarith
  have m0 : (0 : ℝ) ≤ qH + 3584 * M + 5 + 2 ^ 67 := by positivity
  have k0 : (0 : ℝ) ≤ qH + 1792 * M + 9 * (673 * M + 2) + 2 ^ 64 := by positivity
  generalize (qH + 3584 * M + 5 + 2 ^ 67 : ℝ) = m' at low last m m0
  generalize (qH + 1792 * M + 9 * (673 * M + 2) + 2 ^ 64 : ℝ) = k₁ at top k k' k0
  refine Numbers.outside (δ₁ := 1 / 2 ^ 1480 + m' / 2 ^ 319 + m' / 2 ^ 320 + (m' / 2 ^ 325 + 1 / 2 ^ 199) + m' / 2 ^ 319 + m' / 2 ^ 322)
    (forge_le_one F T N C A) (add_nonneg (add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg) pos) (machinery_nonneg F T N C A) n0 Z0
    (chance_nonneg ..) (by positivity) (by positivity) room ?_ top
    (low.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)))
  linarith
omit h b
set_option exponentiation.threshold 600 in
theorem joined : Joined := fun h E F T N C _ A qH M tn most few pos right b => by
  obtain ⟨-, -, -, lower, hinted⟩ := h.through E F T N C A qH M b
  have f0 : 0 ≤ advForgery F T N C A := ENNReal.toReal_nonneg
  refine ended h b tn most few pos right (mul_nonneg (rpow_nonneg zero_le_two _) f0)
    ((h.ending h.spread h.parts caps _ _ sized lower hinted).trans ?_)
  rw [mul_add, add_assoc]
  exact add_le_add_left (mul_le_mul_of_nonneg_right Numbers.unseen_le f0) _
end Graupel.Flat
