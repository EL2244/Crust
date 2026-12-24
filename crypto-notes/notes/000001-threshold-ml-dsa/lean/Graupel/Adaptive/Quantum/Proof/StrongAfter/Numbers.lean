import Graupel.Adaptive.Quantum.Proof.Strong.Numbers
import Graupel.Adaptive.Quantum.Proof.StrongAfter.Plan
/-! # The strong form after an altered dealer: the hops add up to the bounds -/
noncomputable section
namespace Graupel.Adaptive.After.Strong
open Classical Finset Function Common Common.Threshold Common.Hop Graupel.Falls Graupel.Falls.Steady Graupel.Proof Real
open Common (Sends Gains Layer)
open Graupel.Adaptive.Strong (noted)
open Graupel.Proof.Sign (eSeed)
set_option exponentiation.threshold 500 in
/-- The bound on the terms of a packed adversary, as runs of one layer on another. -/
def nested {E : Evaluator} {F : Primitives E} {T N : ℕ} (A : Adversary dealer F T N) (D ε : ℝ) : ℝ := let B := Steady.central F T N A
  Adaptive.Steady.bound D ε (advCollision F T N A) (advantage openingLwe (toOpening.run B ()) + advantage circular (toCircular.run B ()) +
    advantage generator ((toBlocks dealt).run (tableless dealt B) ()) +
    ∑ j, advantage lockLwe ((Centre.reduction (Sign.setup caps engine) j).run ((toLock dealt).run (freshBlocks dealt B)) ()))
    (2 ^ (1.21 : ℝ) * World.rom.nma65 true ((Tamper.Strong.toForger dealt.offset).run ((toStatic dealt).run (freshBlocks dealt B))))
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {A : Adversary dealer F T N}
set_option exponentiation.threshold 600 in
attribute [local irreducible] Law.Calls Commit.Parts Gains.Bounds Mixed.part Layer.Own Leaves Game.chance Sound Rare Right in
theorem limited (H : Hops) {ε : ℝ} {q d h M : ℕ} (t : 1 ≤ T) (l : T ≤ N) (l' : N ≤ 128) (e0 : 0 ≤ ε) (right : Right dealer E ε)
    (gains : (Mixed.mixed q d h).Bounds (isOracle F T N) A) (parts : Commit.Parts (isOracle F T N) A (Mixed.part q d h) fun _ _ => 0)
    (sends : Sends (isOracle F T N) A M) (few : ∀ x, Leaves (fun f : Forgery types => Common.weight f.sig.h ≤ 55) (A x))
    (sound : Sound dealer ((Steady.imitate dealer F T N).run ((front dealer F T N).run A))) :
    beyond dealer F T N A ≤ nested A (d * q + Adaptive.calls (q + h) M) ε := by
  have part0 (k n) : 0 ≤ Mixed.part q d h k n := by unfold Mixed.part Mixed.factor; positivity
  have seed : 0 ≤ eSeed := by unfold eSeed; positivity
  have tiny : (0 : ℝ) ≤ 2 ^ 64 / 2 ^ 384 ∧ (0 : ℝ) ≤ 1 / 2 ^ 505 ∧ (0 : ℝ) ≤ (2 ^ 8 * (2 ^ 21 * M + 2) : ℕ) / 2 ^ 445 ∧
    (0 : ℝ) ≤ 1 / 2 ^ 250 ∧ 0 ≤ (2 : ℝ) ^ (1.21 : ℝ) := ⟨by positivity, by positivity, by positivity, by positivity, by positivity⟩
  have small : (0 : ℝ) ≤ 1 / 2 ^ 193 := by positivity
  have one : beyond dealer F T N A ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (ENNReal.ofReal_one ▸ PMF.coe_le_one ..)
  have col : 0 ≤ advCollision F T N A := ENNReal.toReal_nonneg
  unfold nested Adaptive.Steady.bound
  rcases le_total (2 ^ 250) (d * q + Adaptive.calls (q + h) M) with top | top
  · refine one.trans (le_add_of_nonneg_of_le col (one_le_pow₀ ?_))
    exact le_add_of_nonneg_of_le (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) ((one_le_div (by positivity)).2 top)
  obtain ⟨p0, p2, p3⟩ := Steady.profiles dealer E F T N
  have p1 : (front dealer F T N).Profile (isOracle F T N) (isOra dealer) (max · 1) := profile_mono p0 fun _ => le_max_left ..
  have n1 : Nonempty (front dealer F T N).σ := ⟨.inl (false, ⟨.above (Classical.arbitrary _), []⟩)⟩
  obtain ⟨o1, s1⟩ := Steady.fronted dealer E F T N A M t l l' sends
  have w1 := passes _ _ _ _ _ _ _ _ _ _ _ _ p1
  have g1 : (Falls.Steady.atWide (Mixed.mixed q d h) M).Bounds _ _ := w1.1 n1 A _ _ o1 gains
  have c1 := w1.2.1 A _ s1
  have x1 := (Commit.parted _ _ _ _ _).2.2 _ _ _ _ _ _ _ A _ _ _ n1 p1 o1 parts
  obtain ⟨p4, o4, s4⟩ := H.noted dealer E F T N _ _ c1
  have n4 : Nonempty (noting dealer F T N).σ := ⟨.inl (false, .above (Classical.arbitrary _))⟩
  have w4 := passes _ _ _ _ _ _ _ _ _ _ _ _ p4
  have g4 := w4.1 n4 _ _ _ o4 g1
  have c4 := w4.2.1 _ _ s4
  have x4 := (Commit.parted _ _ _ _ _).2.2 _ _ _ _ _ _ _ _ _ _ _ n4 p4 o4 x1
  obtain ⟨w, hw⟩ : ∃ w, w = 160 * (2 ^ 21 * M) + 3 + (2 ^ 14 * M + 3) := ⟨_, rfl⟩
  have sum (n k : ℕ) : n + k * (160 * (2 ^ 21 * M) + 3) + k * (2 ^ 14 * M + 3) = n + k * w := by rw [hw]; ring
  rw [show (Falls.Steady.atWide (Mixed.mixed q d h) M).under id (160 * (2 ^ 21 * M) + 3) = (Mixed.mixed q d h).under (max · 1) w by
    simp only [Falls.Steady.atWide, Gains.under, id, sum]] at g4
  simp only [id, sum] at x4
  obtain ⟨o2, s2⟩ := Steady.imitated dealer E F T N _ _ c1
  have w2 := passes _ _ _ _ _ _ _ _ _ _ _ _ p2
  have g2 : (atSums (Mixed.mixed q d h) M).Bounds _ _ := w2.1 ⟨.inl (false, .above (Classical.arbitrary _), .start,
    ⟨.start _, 0, fun _ => none, .start, fun _ => none, 0, 0, fun _ => none, 0⟩)⟩ _ _ _ o2 g1
  have c2 := w2.2.1 _ _ s2
  obtain ⟨o3, s3⟩ := Steady.paid dealer E T _ _ c2
  have w3 := passes _ _ _ _ _ _ _ _ _ _ _ _ p3
  have g3 : (Falls.Steady.atSign (Mixed.mixed q d h) M).Bounds _ _ := w3.1 ⟨.inl (false, .above (Classical.arbitrary _), .start,
    ⟨fun _ => none, [], fun _ => none, fun _ => none⟩)⟩ _ _ _ o3 g2
  have c3 := w3.2.1 _ _ s3
  have pos := positive q d h (max · 1) w
  have pos3 : Sign.Positive (Falls.Steady.atSign (Mixed.mixed q d h) M) := fun _ _ _ _ u => positive q d h (max · 1) _ _ _ _ _ u
  have m0 := H.outer dealer E F T N A M t l l' sends _ gains
  have m0' := H.mirrors dealer E F T N A M t l l' sends few
  have m1 := H.keyed dealer E F T N _ noted _ t l l' Adaptive.Strong.plain_noted _ _ pos g4 c4
  have m2 := H.gates dealer E F T N _ noted _ t l l' Adaptive.Strong.plain_noted _ _ pos g4 c4
  have m3 := H.seals dealer E F T N _ noted _ t l l' Adaptive.Strong.plain_noted _ _ pos g4 c4 (fun k n => Mixed.part q d h (max k 1) (n + k * w)) (fun _ _ => 0) x4
    (by intro k n; exact ⟨part0 _ _, le_rfl⟩)
  have m4 := H.waits dealer E F T N _ noted ((noting dealer F T N).run ((front dealer F T N).run A)) t l l' Adaptive.Strong.plain_noted
  have m5 := H.tosses dealer E F T N _ noted _ t l l' Adaptive.Strong.plain_noted _ _ pos g4 c4
  have m6 := H.pads dealer E F T N _ noted ((noting dealer F T N).run ((front dealer F T N).run A)) t l l' Adaptive.Strong.plain_noted
  have m7 := H.joins dealer E F T N true ((front dealer F T N).run A) t l l'
  have m7' := H.spares dealer E F T N true ((front dealer F T N).run A) t l l'
  have m8 := H.smudged dealer E T (ε + 1 / 2 ^ 193) _ t (l.trans l') (add_nonneg e0 small) (ranged dealer E T ε t (l.trans l') e0 right) sound
  have m8' := H.fetches dealer E T ((Steady.imitate dealer F T N).run ((front dealer F T N).run A)) t (l.trans l')
  have m9 := H.chain _ _ _ pos3 g3 c3 (Adaptive.Strong.small_beside M q d h top)
  have a1 := pos 1 (2 ^ 9 * (2 ^ 21 * M)) 0 _ seed
  have a2 := pos 1 (56 * (2 ^ 21 * M)) 0 _ seed
  have a3 := pos 1 (2 ^ 8 * (2 ^ 21 * M + 2)) 0 (2 ^ 64 / 2 ^ 384) tiny.1
  have a4 := pos 2 (4 * (2 ^ 21 * M)) (2 ^ 64) (1 / 2 ^ 505) tiny.2.1
  have e3 : 0 ≤ ((Mixed.mixed q d h).under (max · 1) w).hideE 1 (2 ^ 8 * (2 ^ 21 * M + 2)) (2 ^ 64 / 2 ^ 384) + 0 +
      max 0 (((Mixed.mixed q d h).under (max · 1) w).search 1 (2 ^ 8 * (2 ^ 21 * M + 2)) (2 ^ 64 / 2 ^ 512)) +
      (2 ^ 8 * (2 ^ 21 * M + 2) : ℕ) / 2 ^ 445 + 1 / 2 ^ 250 :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg a3.2.2.2 le_rfl) (le_max_left ..)) tiny.2.2.1) tiny.2.2.2.1
  have near := near_join (near_join (near_join m1 m2 (chance_nonneg ..) (chance_nonneg ..) a1.2.2.2 a2.2.2.2 a2.2.2.1) m3
    (chance_nonneg ..) (chance_nonneg ..) (add_nonneg a1.2.2.2 a2.2.2.2) e3 (add_nonneg a3.2.2.1 (part0 ..))) (Steady.near_of_le m4 m5)
    (chance_nonneg ..) (chance_nonneg ..) (add_nonneg (add_nonneg a1.2.2.2 a2.2.2.2) e3) a4.2.1 a4.1
  obtain ⟨x0, b0, s, s0, ins, ins'⟩ := inside M q d h
  obtain ⟨y0, f0, u, y, u0, z0, coll, out, out'⟩ := outside M q d h _ w le_rfl (by omega)
  have j := rejection_nonneg (core := 2 ^ (1.21 : ℝ) * World.rom.nma65 true ((Tamper.Strong.toForger dealt.offset).run
    ((toStatic dealt).run (freshBlocks dealt (Steady.central F T N A)))))
    (mul_nonneg tiny.2.2.2.2 ENNReal.toReal_nonneg)
  have k0 : 0 ≤ Actual.proved.eK := rpow_nonneg zero_le_two _
  have S0 := chance_nonneg (sign dealer) ((After.toSign dealer E T).run ((Steady.imitate dealer F T N).run ((front dealer F T N).run A)))
  have f3 : (1 : ℝ) / 2 ^ 193 = 2 ^ (-193 : ℝ) := by rw [rpow_neg zero_le_two, one_div]; norm_num
  dsimp only
  rw [← f3]
  refine m0.trans (closing e0 S0 (add_nonneg (abs_nonneg _) (abs_nonneg _)) (add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _))
    j k0 b0 x0 s0 ins ins' (m8'.trans m9) (add_assoc ..) y0 f0 u0 z0 coll out out'
    (m0'.trans (Common.chains.2.2.2 _ _ _ _ (chance_nonneg ..) (Common.chains.2.2.1 _ _ _ _ _ _ _
      (add_le_add_left (m6.trans (m7.trans (m7'.trans m8))) _) le_rfl near))))
set_option exponentiation.threshold 500 in
theorem limit_eq (n) (A : Given E → Prog (Call dealer F T N) (Reply dealer F T N) Many) (D ε) :
    limit F T N (advantage Graupel.generator) (World.rom.nma65 true) n A D ε =
      World.rom.msis65 ((toMsis dealer F T N n).run ((sifting dealer F T N n).run A)) + nested ((sorted dealer F T N n).run A) D ε := by
  have c : ((sorted dealer F T N n).comp (Steady.Solver.central dealer F T N)).run A = _ :=
    (composes ..).trans (Steady.Solver.run_central F T N _)
  have u : ((sorted dealer F T N n).comp (Steady.Solver.tableless dealt F T N)).run A = _ :=
    (composes ..).trans (Steady.Solver.run_tableless dealt F T N _)
  have f : ((sorted dealer F T N n).comp (Steady.Solver.freshBlocks dealt F T N)).run A = _ :=
    (composes ..).trans (Steady.Solver.run_fresh dealt F T N _)
  have e0 : (Solver.msis F T N n).run A = _ := composes ..
  have e1 : (Solver.collision F T N n).run A = _ := composes ..
  have e2 : (Solver.opening F T N n).run A = _ := (composes ..).trans (congrArg _ c)
  have e3 : (Solver.circular F T N n).run A = _ := (composes ..).trans (congrArg _ c)
  have e4 : (Solver.generator F T N n).run A = _ := (composes ..).trans (congrArg _ u)
  have e5 (m) : (Solver.lock F T N n m).run A = _ := (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ f)))
  have e6 : (Solver.forger F T N n).run A = _ := (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ f)))
  unfold limit nested advCollision
  simp only [e0, e1, e2, e3, e4, e5, e6]
attribute [local irreducible] Law.Calls Commit.Parts Gains.Bounds Layer.Own Leaves Sound nested in
theorem altered_of (H : Hops) : Altered := fun E F T N B ε q d h M n t l l' e ok caps b => by
  have right := premises.1 E ε ok
  obtain ⟨p, u, c⟩ := H.packed dealer E F T N n
  obtain ⟨own, sends, few, sound⟩ := c B.shadow M fun i => (b i).1
  obtain ⟨gains, parts⟩ := Mixed.meets _ _ _ _ _ B q d h caps
  have g := (passes _ _ _ _ _ _ _ _ _ _ _ _ p).1 u _ _ _ own gains
  have x := (Commit.parted _ _ _ _ _).2.2 _ _ _ _ _ _ _ _ _ _ _ u p own parts
  rw [OneMore.mixed_under] at g
  rw [show (fun a k => Mixed.part q d h (id a) (k + a * (11 * n))) = Mixed.part q d (h + 11 * n) from funext₂ fun a k => by
    simp only [Mixed.part, id]; push_cast; congr 1; ring] at x
  have main := (H.split dealer E F T N _ M t l l' (fun i => (b i).1) n fun i => (b i).2).trans
    (add_le_add le_rfl (limited H t l l' e right g x sends few sound))
  obtain ⟨c1, c2⟩ := H.counts dealer E F T N B.shadow
  simp only [limit_eq]
  refine ⟨c1.trans main, main, (c2 ε e right).trans ((add_le_add_left main ε).trans ((add_assoc ..).trans_le (add_le_add le_rfl ?_)))⟩
  unfold nested
  exact Steady.doubled (by unfold calls; positivity) e
end Graupel.Adaptive.After.Strong
