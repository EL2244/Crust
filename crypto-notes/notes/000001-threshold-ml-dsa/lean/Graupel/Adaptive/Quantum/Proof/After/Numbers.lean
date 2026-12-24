import Graupel.Adaptive.Quantum.Proof.After.Plan
import Graupel.Adaptive.Quantum.Proof.Numbers
/-! # After influenced keys, with calls in superposition: the hops add up to the bound -/
noncomputable section
namespace Graupel.Adaptive.After.Steady
open Classical Finset Function Common Common.Threshold Common.Hop Graupel.Falls Graupel.Falls.Steady Graupel.Proof Real
open Common (Sends Gains)
open Graupel.Proof.Sign (eSeed)

/-- One more ε outside the root is at most one more ε under it. -/
theorem doubled {D ε a b c : ℝ} (D0 : 0 ≤ D) (e0 : 0 ≤ ε) : Adaptive.Steady.bound D ε a b c + ε ≤ Adaptive.Steady.bound D (2 * ε) a b c := by
  unfold Adaptive.Steady.bound
  dsimp only
  have w : 0 ≤ ε + 2 ^ (-193 : ℝ) + (1.048 * (√(b + rejection c) + √(D / 2 ^ 252)) ^ 2) ^ (4095 / 4096 : ℝ) := by positivity
  have x : 0 ≤ √(D / 2 ^ 251) + D / 2 ^ 250 := by positivity
  rw [show 2 * ε + 2 ^ (-193 : ℝ) + _ = ε + 2 ^ (-193 : ℝ) + (1.048 * (√(b + rejection c) + √(D / 2 ^ 252)) ^ 2) ^ (4095 / 4096 : ℝ) + ε by ring,
    add_assoc (√_), add_assoc (√_)]
  generalize ε + 2 ^ (-193 : ℝ) + _ = u at w ⊢
  generalize √(D / 2 ^ 251) + D / 2 ^ 250 = y at x ⊢
  have := mul_le_mul_of_nonneg_right (sqrt_le_sqrt (le_add_of_nonneg_right e0 : u ≤ u + ε)) x
  nlinarith [sq_sqrt w, sq_sqrt (add_nonneg w e0)]
theorem near_of_le {a a' b x e : ℝ} (l : a ≤ a') (h : Common.Near a' b x e) : Common.Near a b x e := (sqrt_le_sqrt l).trans h
variable {S : Source} {E : Evaluator} {F : Primitives E} {T N : ℕ} {A : Adversary S F T N}
set_option exponentiation.threshold 600 in
attribute [local irreducible] Law.Calls Commit.Parts Gains.Bounds Mixed.part Layer.Own Rare Right Leaves Game.chance in
theorem limited (H : Hops) {D : Drift S} {table} (tab : ∀ rel B, 0 ≤ table rel B) (chain : Chain D table) (rel : Bool) {ε : ℝ} {q d h M : ℕ}
    (t : 1 ≤ T) (l : T ≤ N) (l' : N ≤ 128) (e0 : 0 ≤ ε) (right : Right S E ε) (gains : (Mixed.mixed q d h).Bounds (isOracle F T N) A)
    (parts : Commit.Parts (isOracle F T N) A (Mixed.part q d h) fun _ _ => 0) (sends : Sends (isOracle F T N) A M) :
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
  obtain ⟨p0, p2, p3⟩ := H.profiles S E F T N
  have p1 : (front S F T N).Profile (isOracle F T N) (isOra S) (max · 1) := profile_mono p0 fun _ => le_max_left ..
  have n1 : Nonempty (front S F T N).σ := ⟨.inl (false, ⟨.above (Classical.arbitrary _), []⟩)⟩
  obtain ⟨o1, s1⟩ := H.fronted S E F T N A M t l l' sends
  have w1 := passes _ _ _ _ _ _ _ _ _ _ _ _ p1
  have g1 : (Falls.Steady.atWide (Mixed.mixed q d h) M).Bounds _ _ := w1.1 n1 A _ _ o1 gains
  have c1 := w1.2.1 A _ s1
  have x1 := (Commit.parted _ _ _ _ _).2.2 _ _ _ _ _ _ _ A _ _ _ n1 p1 o1 parts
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
    (m0'.trans (chains.2.2.2 _ _ _ _ (chance_nonneg ..) (chains.2.2.1 _ _ _ _ _ _ _
      (add_le_add_left (m6.trans (m7.trans (m7'.trans m8))) _) le_rfl near))))
theorem joined : Joined := fun H S D table pos chain E F T N B ε q d h M t l l' e r caps sends => by
  obtain ⟨gains, parts⟩ := Mixed.meets _ _ _ _ _ B q d h caps
  have a := limited H pos chain false t l l' e r gains parts sends
  have c : forgeBy S F T N Tamper.Release.Opens B.shadow ≤ _ := limited H pos chain true t l l' e r gains parts sends
  exact ⟨a, (answered_le S E F T N _ _).trans c, (Order.answered_by F T N _ _).trans c, c, (cleared S E F T N _ ε e r).trans
    ((add_le_add_left c ε).trans (doubled (by unfold calls; positivity) e))⟩
end Graupel.Adaptive.After.Steady
