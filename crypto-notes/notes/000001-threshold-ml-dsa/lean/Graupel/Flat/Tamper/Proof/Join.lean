import Graupel.Flat.Proof.Top
import Graupel.Flat.Proof.Rejects.Corollaries
import Graupel.Flat.Tamper.Proof.Outer
/-! # Flat Graupel after a choice and a change: the hops joined -/
noncomputable section
namespace Graupel.Flat.Tamper
open Classical Finset Function Common Common.Threshold Real
open Graupel.Proof
variable {G : Drawing} {P : Problems G} {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party}
  {A : Keygen.Adversary G F T N} (h : Hops) {q m : ℕ} (b : Few (onBelow (onBelow Move.isOracle)) A q m)
theorem staying_nonneg : 0 ≤ staying P F T N C A :=
  add_nonneg (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
    (sum_nonneg fun _ _ => abs_nonneg _)) (mul_nonneg (by positivity) (abs_nonneg _))
include h b
/-- From the real game to the ideal signer. -/
theorem above {p o : ℝ} (s₁ : p ≤ o + 1 / 2 ^ 257 + (randomised G F T N C false).chance A) {ε : ℝ} (tn : T ≤ N) (most : N ≤ 128) (few : #C < T) (pos : 0 ≤ ε) (rare : Rare G E (ε + 2 ^ (-193 : ℝ))) :
    let k : ℝ := (q + 1792 * m : ℕ) + 9 * ((673 * m : ℕ) + 2) + 2 ^ 64
    p ≤ o + ε +
      (1 / 2 ^ 257 + (q + 2 ^ 13 * (m + 2)) ^ 2 / 2 ^ 512 + (k / 2 ^ 319 + k ^ 2 / 2 ^ 512 + 1 / 2 ^ 257) + 2 ^ (-193 : ℝ)) +
      (1.0045 * (sign G caps F.name).chance (central F T N C A)) ^ (4095 / 4096 : ℝ) := by
  intro k
  obtain ⟨calls, -⟩ := h.through G E F T N C A q m b
  have obeys := h.ordered G E F T N C A tn most few
  have s₂ := h.mus G E F T N C A tn most few q m b
  have s₃ := h.mirrors G E F T N C A tn most few
  have s₄ := h.seals G E F T C _ _ _ calls
  have s₅ := (h.waits G E F T N C _ obeys).trans <|
    (Up.Pad.uniform (pads C) (fun x y e => (Classical.em (x = y)).imp_right fun u => ⟨e, u⟩) _).trans <|
    (h.agrees G E F T N C _ few obeys).trans <| (Hop.Moment.renames.2 ..).le.trans <| (h.drawn G E F T C _).trans <|
    h.asked G E F T C _ _ few (by positivity) rare
  have s₆ := (floods_hop _ _ Top.dist caps.bits ((asks G F T C).run ((toSums G F C).run ((toSteps G F T N C).run A)))
    (show 10 ≤ 400 by norm_num)).trans (rpow_le_rpow (mul_nonneg (by norm_num) (chance_nonneg ..))
      (mul_le_mul_of_nonneg_left (h.known G E F T C _ few) (by norm_num)) (by norm_num))
  have := gather (show p ≤ 0 + o + 1 / 2 ^ 257 + _ by rwa [zero_add]) s₂ s₃ s₄ s₅ s₆
  rwa [zero_add] at this
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 4100 in
/-- From the ideal signer to the game in which shut attempts show uniform values. -/
theorem below (rows : Rows P) : let n : ℝ := (q + 3584 * m + 5 : ℕ) + 2 ^ 67
    (sign G caps F.name).chance (central F T N C A) ≤ splitFactor *
      (staying P F T N C A + advantage generator (teller F T N C A) +
      (1 / 2 ^ 1480 + n / 2 ^ 319 + n / 2 ^ 320 + (n / 2 ^ 325 + 1 / 2 ^ 199) + n / 2 ^ 319 + n / 2 ^ 400) +
      (lateGame caps .hidden).chance (freshBlocks F T N C A)) := by
  intro n
  obtain ⟨-, top, upper, lower, -⟩ := h.through G E F T N C A q m b
  have asks := (h.costs G P E F T N C A q m b).2.2.2.2.2.1
  have lock : ∑ j : Fin 4, advantage lockLwe ((Lock.reduction (Signer.setting caps) j.castSucc).run
      ((toLock caps).run (freshBlocks F T N C A)) ()) = ∑ j : Fin 4, Lock.advantage (2 ^ caps.bits)
      ((Lock.reduction (Signer.setting caps) j.castSucc).run ((toLock caps).run (freshBlocks F T N C A)) ()) :=
    sum_congr rfl fun j _ => lock_eq (asks j)
  have last : advantage lastLwe ((toLast caps).run (freshBlocks F T N C A) ()) =
    Lock.advantage (2 ^ caps.bits) ((toLast caps).run (freshBlocks F T N C A) ()) := rfl
  have unlock : 2 ^ 60 * advantage unlockLwe ((toUnlock caps).run (freshBlocks F T N C A) ()) =
      caps.tries * advantage (unlockProblem caps.bits) ((toUnlock caps).run (freshBlocks F T N C A) ()) :=
    congrArg (· * advantage unlockLwe ((toUnlock caps).run (freshBlocks F T N C A) ())) (by norm_num [caps])
  have small : (((q + 3584 * m + 5 : ℕ) : ℝ) + 1) / 2 ^ 4000 ≤ n / 2 ^ 400 :=
    div_le_div₀ (by positivity) (add_le_add_right (by norm_num) _) (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  have s₁ := h.blocks caps _ _ sized upper
  have s₂ := h.last caps _ _ sized lower
  have s₃ := h.keyed caps (freshBlocks F T N C A)
  have s₄ := h.fresh caps _ _ _ sized lower (by positivity) (h.parts G _ _ top)
  have s₅ := h.locks caps _ _ sized lower
  have s₆ := h.unlock caps (freshBlocks F T N C A) sized
  refine (rows caps F.name _).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [← lock] at s₅
  rw [← last] at s₂
  rw [← unlock] at s₆
  rw [staying, teller, ← tableless]
  rw [← freshBlocks] at s₁
  generalize (((q + 3584 * m + 5 : ℕ) : ℝ) + 1) / 2 ^ 4000 = δ at small s₄
  linarith
omit b
set_option exponentiation.threshold 1500 in
/-- The bound for any ending: y bounds the game in which no step reads the key, beside terms on oracle calls. -/
theorem ended {p o : ℝ} (s₁ : p ≤ o + 1 / 2 ^ 257 + (randomised G F T N C false).chance A) (one : p ≤ 1) (o0 : 0 ≤ o)
    {qH M : ℕ} (b : Few (onBelow (onBelow Move.isOracle)) A (qH + 1) (M + 1)) (rows : Rows P) {ε y : ℝ} (tn : T ≤ N)
    (most : N ≤ 128) (few : #C < T) (pos : 0 ≤ ε) (rare : Rare G E (ε + 2 ^ (-193 : ℝ))) (y0 : 0 ≤ y)
    (ending : let n : ℝ := (qH + 1 + 3584 * (M + 1) + 5 : ℕ) + 2 ^ 67; (plain caps).chance (freshBlocks F T N C A) ≤
      y + (LastMessage.unseen * (1.001 * n / 2 ^ 325) + (1.001 * n / 2 ^ 512 + 1 / 2 ^ 197))) :
    p ≤ bound (calls qH M) ε o
      (staying P F T N C A + advantage generator (teller F T N C A)) y := by
  have q0 : (0 : ℝ) ≤ qH := qH.cast_nonneg
  have M0 : (0 : ℝ) ≤ M := M.cast_nonneg
  have top := above h b s₁ tn most few pos rare
  have low := below (C := C) h b rows
  obtain ⟨Z, Z0, room, last⟩ := Numbers.inside y0
    (by have : (0 : ℝ) ≤ (qH + 1 + 3584 * (M + 1) + 5 : ℕ) := Nat.cast_nonneg _
        linarith) (chance_nonneg ..) (chance_nonneg ..)
    (h.false caps _ sized) (h.early caps _) (h.rejects caps _ sized) ending
  dsimp only at top low
  push_cast at top low last
  have tiny := Two.Flood.two_small (k := 193) 193 (by norm_num)
  have tiny0 := rpow_nonneg zero_le_two (-193 : ℝ)
  have n0 : 0 ≤ calls qH M := by unfold calls; positivity
  have a : (qH + 1 + 2 ^ 13 * (M + 1 + 2) : ℝ) ^ 2 ≤ calls qH M ^ 2 := pow_le_pow_left₀ (by positivity) (by unfold calls; linarith) 2
  have k : (qH + 1 + 1792 * (M + 1) + 9 * (673 * (M + 1) + 2) + 2 ^ 64 : ℝ) ≤ calls qH M := by unfold calls; linarith
  have k' := pow_le_pow_left₀ (by positivity) k 2
  have n : (qH + 1 + 3584 * (M + 1) + 5 + 2 ^ 67 : ℝ) ≤ 1.01 * calls qH M := by unfold calls; linarith
  have m0 : (0 : ℝ) ≤ qH + 1 + 3584 * (M + 1) + 5 + 2 ^ 67 := by positivity
  have k0 : (0 : ℝ) ≤ qH + 1 + 1792 * (M + 1) + 9 * (673 * (M + 1) + 2) + 2 ^ 64 := by positivity
  generalize (qH + 1 + 3584 * (M + 1) + 5 + 2 ^ 67 : ℝ) = m' at low last n m0
  generalize (qH + 1 + 1792 * (M + 1) + 9 * (673 * (M + 1) + 2) + 2 ^ 64 : ℝ) = k₁ at top k k' k0
  refine Numbers.outside (δ₁ := 1 / 2 ^ 1480 + m' / 2 ^ 319 + m' / 2 ^ 320 + (m' / 2 ^ 325 + 1 / 2 ^ 199) + m' / 2 ^ 319 +
      m' / 2 ^ 400 + 1.001 * m' / 2 ^ 322)
    one (add_nonneg o0 pos) (add_nonneg staying_nonneg (abs_nonneg _)) n0 Z0
    (chance_nonneg ..) (by positivity) (by positivity) room ?_ top
    (low.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)))
  linarith
attribute [local irreducible] Law.Calls Leaves in
set_option exponentiation.threshold 4100 in
theorem under {p o : ℝ} (s₁ : p ≤ o + 1 / 2 ^ 257 + (randomised G F T N C false).chance A) (p1 : p ≤ 1) (o0 : 0 ≤ o)
    {qH M : ℕ} (b : Few (onBelow (onBelow Move.isOracle)) A (qH + 1) (M + 1)) (rows : Rows P) {ε : ℝ} (tn : T ≤ N)
    (most : N ≤ 128) (few : #C < T) (pos : 0 ≤ ε) (rare : Rare G E (ε + 2 ^ (-193 : ℝ))) :
    Under P F T N C A p (calls qH M) ε o := by
  obtain ⟨-, top, -, lower, hinted⟩ := h.through G E F T N C A _ _ b
  have small : (((qH + 1 + 3584 * (M + 1) + 5 : ℕ) : ℝ) + 1) / 2 ^ 4000 ≤
      (((qH + 1 + 3584 * (M + 1) + 5 : ℕ) : ℝ) + 2 ^ 67) / 2 ^ 600 :=
    div_le_div₀ (by positivity) (add_le_add_right (by norm_num) _) (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  obtain ⟨one, two⟩ := h.ending caps _ _ _ sized lower (by positivity) (h.parts G _ _ top) hinted
  have u0 : 0 ≤ LastMessage.unseen := le_trans (by norm_num) LastMessage.unseen_le.1
  have rest {n δ : ℝ} (n0 : 0 ≤ n) (l : δ ≤ n / 2 ^ 600) : LastMessage.unseen * (n / 2 ^ 325 + δ) + (n / 2 ^ 512 + 1 / 2 ^ 197) + δ ≤
      LastMessage.unseen * (1.001 * n / 2 ^ 325) + (1.001 * n / 2 ^ 512 + 1 / 2 ^ 197) := by
    have := mul_le_mul_of_nonneg_left (show n / 2 ^ 325 + δ ≤ 1.001 * n / 2 ^ 325 by linarith) u0
    linarith
  have r := rest (by positivity) small
  have f0 : 0 ≤ World.rom.nma65 true (forger F T N C A) := ENNReal.toReal_nonneg
  have s0 : 0 ≤ World.rom.stmsis65 (targetSolver F T N C A) := ENNReal.toReal_nonneg
  have y0 := add_nonneg (abs_nonneg (World.rom.mlwe65 (keySolver F T N C A))) (mul_nonneg (rpow_nonneg zero_le_two (1.21 : ℝ)) s0)
  refine ⟨ended h s₁ p1 o0 b rows tn most few pos rare (mul_nonneg (rpow_nonneg zero_le_two _) f0)
    (one.trans (add_le_add (mul_le_mul_of_nonneg_right Numbers.unseen_le f0) r)),
    (ended h s₁ p1 o0 b rows tn most few pos rare y0 (two.trans (add_le_add
      (add_le_add_right (mul_le_mul_of_nonneg_right Numbers.unseen_le s0) _) r))).trans
      (bound_mono (by unfold calls; positivity) (add_nonneg staying_nonneg (abs_nonneg _)) y0 (add_le_add_right ?_ _) le_rfl)⟩
  exact Blocks.advantage_le (h.costs G P E F T N C A _ _ b).2.2.2.1
omit h in
theorem signs : Keygen.forge G F T N C A ≤ 1 ∧ 0 ≤ outer F T N C A :=
  ⟨ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one ..), add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg⟩
theorem unforgeable_of : Unforgeable := fun E F T N C ε A qH M tn most few pos right b => by
  rw [show forge F T N C A = _ from h.passes E F T N C _ A]
  exact under h (h.outer _ E F T N C _ tn most few) signs.1 signs.2 (h.chosen E F T N A qH M b) h.wide tn most few pos
    ((h.ranged E ε pos).1 right)
theorem keygen_of : Keygen.Unforgeable := fun E F T N C ε _ _ _ tn most few pos right b =>
  under h (h.outer _ E F T N C _ tn most few) signs.1 signs.2
    (fun x => ⟨Law.calls_mono (b x).1 (Nat.le_succ _), Law.calls_mono (b x).2 (Nat.le_succ _)⟩) h.narrow tn most few pos
    ((h.ranged E ε pos).2 right)
open Outward in
theorem random_of : Keygen.Random := fun E F T N C ε A _ _ tn most few pos right b => by
  refine under (p := (prf F false).chance fun _ => (toPrf ideal F T N C).run A ()) (o := collides F T N C A) h ?_
    (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one ..)) ENNReal.toReal_nonneg (fun x => ⟨Law.calls_mono (b x).1 (Nat.le_succ _), Law.calls_mono (b x).2 (Nat.le_succ _)⟩) h.narrow tn most few pos
    ((h.ranged E ε pos).2 right)
  have random := prf_false ideal F T N C A
  have hash := hashes ideal F T N C A
  have coins := coins_le ideal F T N C A
  have last := checked_le ideal F T N C A
  unfold collides
  generalize (1 / 2 ^ 257 : ℝ) = e at coins ⊢
  linarith
end Graupel.Flat.Tamper
