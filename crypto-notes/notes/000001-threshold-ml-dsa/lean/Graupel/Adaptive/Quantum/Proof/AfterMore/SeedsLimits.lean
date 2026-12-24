import Graupel.Adaptive.Quantum.Proof.After.All
import Graupel.Adaptive.Quantum.Proof.StrongAfter.All
/-! # After influenced keys: the bounds for programs whose gains are read at one call or more for each call -/
noncomputable section
namespace Graupel.Adaptive.After.Steady
open Classical Finset Function Common Common.Threshold Common.Hop Graupel.Falls Graupel.Falls.Steady Graupel.Proof Real
open Common (Sends Gains)
open Graupel.Proof.Sign (eSeed)
variable {S : Source} {E : Evaluator} {F : Primitives E} {T N : ℕ} {A : Adversary S F T N}
set_option exponentiation.threshold 600 in
attribute [local irreducible] Law.Calls Commit.Parts Gains.Bounds Mixed.part Layer.Own Rare Right Leaves Game.chance in
theorem limited' (H : Hops) {D : Drift S} {table} (tab : ∀ rel B, 0 ≤ table rel B) (chain : Chain D table) (rel : Bool) {ε : ℝ} {q d h M : ℕ}
    (t : 1 ≤ T) (l : T ≤ N) (l' : N ≤ 128) (e0 : 0 ≤ ε) (right : Right S E ε) (gains : ((Mixed.mixed q d h).under (max · 1) 0).Bounds (isOracle F T N) A)
    (parts : Commit.Parts (isOracle F T N) A (fun k n => Mixed.part q d h (max k 1) (n + k * 0)) fun _ _ => 0) (sends : Sends (isOracle F T N) A M) :
    forging S F T N rel A ≤ limit F T N A D table rel ε q d h M := by
  have part0 (k n) : 0 ≤ Mixed.part q d h k n := by unfold Mixed.part Mixed.factor; positivity
  have seed : 0 ≤ eSeed := by unfold eSeed; positivity
  have tiny : (0 : ℝ) ≤ 2 ^ 64 / 2 ^ 384 ∧ (0 : ℝ) ≤ 1 / 2 ^ 505 ∧ (0 : ℝ) ≤ (2 ^ 8 * (2 ^ 21 * M + 2) : ℕ) / 2 ^ 445 ∧
    (0 : ℝ) ≤ 1 / 2 ^ 250 ∧ (0 : ℝ) ≤ 1 / 2 ^ 193 ∧ 0 ≤ if rel then 2 ^ (1.21 : ℝ) else (1 : ℝ) :=
    ⟨by positivity, by positivity, by positivity, by positivity, by positivity, by split_ifs <;> positivity⟩
  have one : forging S F T N rel A ≤ 1 := by unfold forging; split_ifs <;> exact chance_le_one ..
  have col : 0 ≤ advCollision F T N A := ENNReal.toReal_nonneg
  unfold limit Adaptive.Steady.bound
  rcases le_total (2 ^ 250) (d * q + Adaptive.calls (q + h) M) with top | top
  · refine one.trans (le_add_of_nonneg_of_le col (one_le_pow₀ ?_))
    exact le_add_of_nonneg_of_le (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) ((one_le_div (by positivity)).2 top)
  obtain ⟨p1, p2, p3⟩ := H.profiles S E F T N
  have n1 : Nonempty (front S F T N).σ := ⟨.inl (false, ⟨.above (Classical.arbitrary _), []⟩)⟩
  obtain ⟨o1, s1⟩ := H.fronted S E F T N A M t l l' sends
  have w1 := passes _ _ _ _ _ _ _ _ _ _ _ _ p1
  have g1 := w1.1 n1 A _ _ o1 gains
  rw [show ((Mixed.mixed q d h).under (max · 1) 0).under id (2 ^ 14 * M + 3) = Falls.Steady.atWide (Mixed.mixed q d h) M by
    simp only [Falls.Steady.atWide, Gains.under, id, mul_zero, add_zero]] at g1
  have c1 := w1.2.1 A _ s1
  have x1 := (Commit.parted _ _ _ _ _).2.2 _ _ _ _ _ _ _ A _ _ _ n1 p1 o1 parts
  simp only [id, mul_zero, add_zero] at x1
  obtain ⟨o2, s2⟩ := H.imitated S E F T N _ _ c1
  have w2 := passes _ _ _ _ _ _ _ _ _ _ _ _ p2
  have g2 : (atSums (Mixed.mixed q d h) M).Bounds _ _ := w2.1 ⟨.inl (false, .above (Classical.arbitrary _), .start,
    ⟨.start _, 0, fun _ => none, .start, fun _ => none, 0, 0, fun _ => none, 0⟩)⟩ _ _ _ o2 g1
  have c2 := w2.2.1 _ _ s2
  obtain ⟨o3, s3⟩ := H.paid S E T _ _ c2
  have w3 := passes _ _ _ _ _ _ _ _ _ _ _ _ p3
  have g3 : (Falls.Steady.atSign (Mixed.mixed q d h) M).Bounds _ _ := w3.1 ⟨.inl (false, .above (Classical.arbitrary _), .start,
    ⟨fun _ => none, [], fun _ => none, fun _ => none⟩)⟩ _ _ _ o3 g2
  have c3 := w3.2.1 _ _ s3
  have pos := positive q d h (max · 1) (2 ^ 14 * M + 3)
  have pos3 : Sign.Positive (Falls.Steady.atSign (Mixed.mixed q d h) M) := fun _ _ _ _ u => pos _ _ _ _ u
  have m0 := H.outer S E F T N A M t l l' sends rel _ gains
  rw [show ((Mixed.mixed q d h).under (max · 1) 0).collide 1 (2 ^ 15 * (M + 2)) = (Mixed.mixed q d h).collide 1 (2 ^ 15 * (M + 2)) from rfl] at m0
  have m0' := H.mirrors S E F T N rel A t l l'
  have m1 := H.keyed S E F T N rel _ t l l' _ _ pos g1 c1
  have m2 := H.gates S E F T N rel _ t l l' _ _ pos g1 c1
  have m3 := H.seals S E F T N rel _ t l l' _ _ pos g1 c1 (fun k n => Mixed.part q d h (max k 1) (n + k * (2 ^ 14 * M + 3))) (fun _ _ => 0) x1
    (by intro k n; exact ⟨part0 _ _, le_rfl⟩)
  have m4 := H.waits S E F T N rel ((front S F T N).run A) t l l'
  have m5 := H.tosses S E F T N rel _ t l l' _ _ pos g1 c1
  have m6 := H.pads S E F T N rel ((front S F T N).run A) t l l'
  have m7 := H.joins S E F T N rel ((front S F T N).run A) t l l'
  have m7' := H.spares S E F T N rel ((front S F T N).run A) t l l'
  have m8 := smudged S E T (ε + 1 / 2 ^ 193) rel ((imitate S F T N).run ((front S F T N).run A)) t (l.trans l')
    (add_nonneg e0 tiny.2.2.2.2.1) (ranged S E T ε t (l.trans l') e0 right)
  have m8' := H.fetches S E T rel ((imitate S F T N).run ((front S F T N).run A)) t (l.trans l')
  have m9 := chain rel _ _ _ pos3 g3 c3 (H.hinted S E F T N A) (small_beside M q d h top)
  have a1 := pos 1 (2 ^ 9 * (2 ^ 21 * M)) 0 _ seed
  have a2 := pos 1 (56 * (2 ^ 21 * M)) 0 _ seed
  have a3 := pos 1 (2 ^ 8 * (2 ^ 21 * M + 2)) 0 (2 ^ 64 / 2 ^ 384) tiny.1
  have a4 := pos 2 (4 * (2 ^ 21 * M)) (2 ^ 64) (1 / 2 ^ 505) tiny.2.1
  have e3 : 0 ≤ (Falls.Steady.atWide (Mixed.mixed q d h) M).hideE 1 (2 ^ 8 * (2 ^ 21 * M + 2)) (2 ^ 64 / 2 ^ 384) + 0 +
      max 0 ((Falls.Steady.atWide (Mixed.mixed q d h) M).search 1 (2 ^ 8 * (2 ^ 21 * M + 2)) (2 ^ 64 / 2 ^ 512)) +
      (2 ^ 8 * (2 ^ 21 * M + 2) : ℕ) / 2 ^ 445 + 1 / 2 ^ 250 :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg a3.2.2.2 le_rfl) (le_max_left ..)) tiny.2.2.1) tiny.2.2.2.1
  have m45 := near_of_le m4 m5
  have near := near_join (near_join (near_join m1 m2 (chance_nonneg ..) (chance_nonneg ..) a1.2.2.2 a2.2.2.2 a2.2.2.1) m3
    (chance_nonneg ..) (chance_nonneg ..) (add_nonneg a1.2.2.2 a2.2.2.2) e3 (add_nonneg a3.2.2.1 (part0 ..))) m45
    (chance_nonneg ..) (chance_nonneg ..) (add_nonneg (add_nonneg a1.2.2.2 a2.2.2.2) e3) a4.2.1 a4.1
  obtain ⟨x0, b0, s, s0, ins, ins'⟩ := inside M q d h
  obtain ⟨y0, f0, u, y, u0, z0, coll, out, out'⟩ := outside M q d h _ (2 ^ 14 * M + 3) le_rfl (by omega)
  have r2 : 0 ≤ advGenerator rel D (central F T N A) + advLock rel D (central F T N A) :=
    add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
  have j := rejection_nonneg (core := (if rel then 2 ^ (1.21 : ℝ) else 1) * advForgery rel D (central F T N A))
    (mul_nonneg tiny.2.2.2.2.2 ENNReal.toReal_nonneg)
  have k0 : 0 ≤ Actual.proved.eK := rpow_nonneg zero_le_two _
  have S0 := chance_nonneg (sign S rel) ((After.toSign S E T).run ((imitate S F T N).run ((front S F T N).run A)))
  have f3 : (1 : ℝ) / 2 ^ 193 = 2 ^ (-193 : ℝ) := by rw [rpow_neg zero_le_two, one_div]; norm_num
  dsimp only
  rw [← f3]
  refine m0.trans (closing e0 S0 (tab rel _) r2 j k0 b0 x0 s0 ins ins' (m8'.trans m9) (add_assoc ..) y0 f0 u0 z0 coll out out'
    (m0'.trans (Common.chains.2.2.2 _ _ _ _ (chance_nonneg ..) (Common.chains.2.2.1 _ _ _ _ _ _ _
      (add_le_add_left (m6.trans (m7.trans (m7'.trans m8))) _) le_rfl near))))
/-- The five counts after the altered dealer. -/
theorem counts_le {A : Adversary dealer F T N} {ε : ℝ} {q d h M : ℕ} (t : 1 ≤ T) (l : T ≤ N) (l' : N ≤ 128) (e : 0 ≤ ε)
    (ok : Tamper.Correct E ε) (gains : ((Mixed.mixed q d h).under (max · 1) 0).Bounds (isOracle F T N) A)
    (parts : Commit.Parts (isOracle F T N) A (fun k n => Mixed.part q d h (max k 1) (n + k * 0)) fun _ _ => 0)
    (sends : Sends (isOracle F T N) A M) : let bound (rel : Bool) (ε : ℝ) := limit F T N A dealt Dealt.table rel ε q d h M
    forge dealer F T N .opened A ≤ bound false ε ∧ forge dealer F T N .answered A ≤ bound true ε ∧
    forgeBy dealer F T N Tamper.Release.Answered A ≤ bound true ε ∧ forgeBy dealer F T N Tamper.Release.Opens A ≤ bound true ε ∧
    forgeBy dealer F T N Tamper.Release.Clear A ≤ bound true (2 * ε) := by
  have r := premises.1 E ε ok
  have a := limited' After.Steady.hops dealt_nonneg After.Steady.chains.1 false t l l' e r gains parts sends
  have c : forgeBy dealer F T N Tamper.Release.Opens A ≤ _ :=
    limited' After.Steady.hops dealt_nonneg After.Steady.chains.1 true t l l' e r gains parts sends
  exact ⟨a, (answered_le dealer E F T N _ _).trans c, (Order.answered_by F T N _ _).trans c, c, (cleared dealer E F T N _ ε e r).trans
    ((add_le_add_left c ε).trans (doubled (by unfold calls; positivity) e))⟩
end Graupel.Adaptive.After.Steady
namespace Graupel.Adaptive.After.Strong
open Classical Finset Function Common Common.Threshold Common.Hop Graupel.Falls Graupel.Falls.Steady Graupel.Proof Real
open Common (Sends Gains Layer)
open Graupel.Adaptive.Strong (noted gains_more parts_more)
open Graupel.Proof.Sign (eSeed)
open Graupel.Tamper.Release (Answered Opens Clear)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {A : Adversary dealer F T N}
set_option exponentiation.threshold 600 in
attribute [local irreducible] Law.Calls Commit.Parts Gains.Bounds Mixed.part Layer.Own Leaves Game.chance Sound Rare Right in
theorem limited' (H : Hops) {ε : ℝ} {q d h M : ℕ} (t : 1 ≤ T) (l : T ≤ N) (l' : N ≤ 128) (e0 : 0 ≤ ε) (right : Right dealer E ε)
    (gains : ((Mixed.mixed q d h).under (max · 1) 0).Bounds (isOracle F T N) A)
    (parts : Commit.Parts (isOracle F T N) A (fun k n => Mixed.part q d h (max k 1) (n + k * 0)) fun _ _ => 0)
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
  obtain ⟨p1, p2, p3⟩ := Steady.profiles dealer E F T N
  have n1 : Nonempty (front dealer F T N).σ := ⟨.inl (false, ⟨.above (Classical.arbitrary _), []⟩)⟩
  obtain ⟨o1, s1⟩ := Steady.fronted dealer E F T N A M t l l' sends
  have w1 := passes _ _ _ _ _ _ _ _ _ _ _ _ p1
  have g1 := w1.1 n1 A _ _ o1 gains
  rw [show ((Mixed.mixed q d h).under (max · 1) 0).under id (2 ^ 14 * M + 3) = Falls.Steady.atWide (Mixed.mixed q d h) M by
    simp only [Falls.Steady.atWide, Gains.under, id, mul_zero, add_zero]] at g1
  have c1 := w1.2.1 A _ s1
  have x1 := (Commit.parted _ _ _ _ _).2.2 _ _ _ _ _ _ _ A _ _ _ n1 p1 o1 parts
  simp only [id, mul_zero, add_zero] at x1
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
  rw [show ((Mixed.mixed q d h).under (max · 1) 0).collide 1 (2 ^ 15 * (M + 2)) = (Mixed.mixed q d h).collide 1 (2 ^ 15 * (M + 2)) from rfl] at m0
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
variable {X : Given E → Prog (Call dealer F T N) (Reply dealer F T N) Many} {ε : ℝ} {q d h M : ℕ} (t : 1 ≤ T) (l : T ≤ N) (l' : N ≤ 128)
  (e : 0 ≤ ε) (ok : Tamper.Correct E ε) (gains : ((Mixed.mixed q d h).under (max · 1) 0).Bounds (isOracle F T N) X)
  (parts : Commit.Parts (isOracle F T N) X (fun k n => Mixed.part q d h (max k 1) (n + k * 0)) fun _ _ => 0)
  (sends : Sends (isOracle F T N) X M) (n : ℕ)
include t l l' e ok gains parts sends
attribute [local irreducible] Law.Calls Commit.Parts Gains.Bounds Layer.Own Leaves Sound nested in
/-- The packed list of the first n signatures. -/
theorem sorted_le : beyond dealer F T N ((sorted dealer F T N n).run X) ≤
    nested ((sorted dealer F T N n).run X) (d * q + Adaptive.calls (q + (h + 11 * n)) M) ε := by
  obtain ⟨p, u, c⟩ := After.Strong.hops.packed dealer E F T N n
  obtain ⟨own, sends', few, sound⟩ := c X M sends
  exact limited' After.Strong.hops t l l' e (premises.1 E ε ok) (gains_more ((passes _ _ _ _ _ _ _ _ _ _ _ _ p).1 u _ _ _ own gains))
    (parts_more ((Commit.parted _ _ _ _ _).2.2 _ _ _ _ _ _ _ _ _ _ _ u p own parts)) sends' few sound
attribute [local irreducible] Law.Calls Commit.Parts Gains.Bounds Layer.Own Leaves Sound nested in
/-- The three counts by points. -/
theorem points_le (short : ∀ x, Leaves (·.2.2.length ≤ n) (X x)) :
    let bound := limit F T N (advantage Graupel.generator) (World.rom.nma65 true) n X (d * q + Adaptive.calls (q + (h + 11 * n)) M)
    forge F T N Answered X ≤ bound ε ∧ forge F T N Opens X ≤ bound ε ∧ forge F T N Clear X ≤ bound (2 * ε) := by
  have main := (After.Strong.hops.split dealer E F T N _ M t l l' sends n short).trans
    (add_le_add le_rfl (sorted_le t l l' e ok gains parts sends n))
  obtain ⟨c1, c2⟩ := After.Strong.hops.counts dealer E F T N X
  simp only [limit_eq]
  refine ⟨c1.trans main, main, (c2 ε e (premises.1 E ε ok)).trans
    ((add_le_add_left main ε).trans ((add_assoc ..).trans_le (add_le_add le_rfl ?_)))⟩
  unfold nested
  exact Steady.doubled (by unfold calls; positivity) e
end Graupel.Adaptive.After.Strong
