import Quantum.Textbook.Main
import Quantum.Witness.GroverTop
import Quantum.Witness.ReprogramGain
import Quantum.Witness.HideCase
import Quantum.Witness.Collide
import Quantum.Witness.Range
/-! # Small algorithms that meet the premises, beat the classical bounds, and pin terms of the quantum ones -/
noncomputable section
namespace Quantum.Textbook.Witness
open Classical Common Matrix
open scoped ENNReal

/-- Grover's step on four points: mark the value 0 by a sign, reflect in the mean, and measure. -/
def grover : Alg Unit (Fin 4) (Fin 4) (Fin 4) := ⟨Wit.one 4, Wit.first 4, fun _ =>
  .layer {0} (fun x => .ask x fun r => .ret (if r = 0 then 1 else 0)) (.act 3 Wit.reflect .ret)⟩
/-- One quantum query finds a value of share 1/4 with probability 17/32. One classical query gives at most 1/2. -/
def Grover : Prop := Queries grover 1 1 0 ∧ pr (unif (Fin 4)) (· ∈ ({0} : Set (Fin 4))) ≤ 1 / 4 ∧
  search (fun _ => {0}) (grover.shadow ()) = 17 / 32 ∧ ∀ p : Program (Fin 4) (Fin 4) (Fin 4), Calls p 1 → search (fun _ => {0}) p ≤ 1 / 2
/-- The probability that p outputs H 0 + H 1. -/
def sums (p : Program (Fin 2) (ZMod 2) (ZMod 2)) : ℝ :=
  pr (random do let b ← p; pure (decide (b = (← call 0) + (← call 1)))) (· = true)
/-- Deutsch's algorithm gives the sum with one query, where one classical query gives it with probability 1/2. It tells
constant functions, which are independent on one point, from random ones. So Independent needs its factor 2. -/
def Deutsch : Prop := Queries Wit.deutsch 1 1 0 ∧ sums (Wit.deutsch.shadow ()) = 1 ∧ (∀ p, Calls p 1 → sums p = 1 / 2) ∧
  Wise (V := fun _ => ZMod 2) (unif (ZMod 2)) (fun k (_ : Fin 2) => k) 1 ∧
  random (Wit.deutsch.shadow ()) ≠ (unif (ZMod 2)).bind fun k => fixed (fun _ => k) (Wit.deutsch.shadow ())
/-- Two quantum queries notice one reprogrammed point among 101 with advantage 10/101, where the classical bound is 2/101
and the quantum bound lies under 1/6. -/
def Noticed : Prop :=
  (∃ A : Attacker Unit (Reprogram.Call (Fin 101) Unit) (Reprogram.Call.Reply (ZMod 2)) Bool, A.Caps (· matches .ask _) 1 2 2 0 ∧
    Law.Calls (· matches .set _) (A.shadow ()) 1 ∧ Reprogram.masses (A.shadow ()) (fun _ => none) = .ofReal (1 / 101) ∧
    Reprogram.gap (A.shadow ()) = 10 / 101) ∧
  (∃ A : Attacker Unit (ReprogramMany.Call (Fin 101) Unit) (ReprogramMany.Call.Reply (ZMod 2)) Bool, A.Caps (· matches .ask _) 1 2 2 0 ∧
    ReprogramMany.Sets (.ofReal (1 / 101)) (A.shadow ()) 1 ∧
    ReprogramMany.chance false (A.shadow ()) - ReprogramMany.chance true (A.shadow ()) = 10 / 101) ∧
  √(1 * 2 * (1 / 101)) + 1 * 2 * (1 / 101) / 2 < (1 / 6 : ℝ)
/-- One point among eight is marked in world true, and none in world false. -/
def spot : Pair Unit (Fin 8) Bool :=
  ⟨Fin 8, unif _, fun b s x => b && decide (x = s), fun s => {s}, fun _ => (), fun s x h => by simpa using h⟩
/-- One quantum query notices the mark with probability 7/16, where one classical query gains 1/8. So the constant 2 of
Hiding cannot be lowered to 9/5. -/
def Marked : Prop := ∃ A : Alg Unit (Fin 8) Bool Bool, Queries A 1 1 0 ∧
  (∀ z H x, pr spot.ω (fun w => spot.z w = z ∧ spot.F false w = H ∧ x ∈ spot.S w) ≤
    1 / 8 * pr spot.ω fun w => spot.z w = z ∧ spot.F false w = H) ∧
  spot.pr true A.shadow (fun _ b => b = true) = 7 / 16 ∧ spot.pr false A.shadow (fun _ b => b = true) = 0 ∧
  ¬ Close (7 / 16) 0 (9 / 5 * √(1 * 1 * (1 / 8))) 0
/-- One classical query at the first point gains 1/8, so the term h μ of Hiding is needed and is tight here. -/
def Looked : Prop := ∃ A : Alg Unit (Fin 8) Bool Bool, Queries A 0 0 1 ∧
  spot.pr true A.shadow (fun _ b => b = true) = 1 / 8 ∧ spot.pr false A.shadow (fun _ b => b = true) = 0
/-- One layer of 17 queries on 17 points with 16 values always finds a collision, where the quantum bound at q = d = 0 is
1/2. A program with no query meets the classical bound 1/M exactly. -/
def Collides : Prop := (∃ A : Alg Unit (Fin 17) (ZMod 16) (Fin 17 × Fin 17), Queries A 17 1 0 ∧ collision (A.shadow ()) = 1) ∧
  collision (.ret (0, 1) : Program (Fin 2) (ZMod 16) _) = 1 / 16
/-- One quantum query tells a range of 32 values from a random function with advantage 1/128, where the classical bound
for one query is 0 and the quantum bound lies under 1. -/
def Ranged : Prop := ∃ A : Alg Unit Bool (ZMod 32 × ZMod 2) Bool, Queries A 1 1 0 ∧
  pr (random ((A.shadow ()).via factored)) (· = true) - pr (random (A.shadow ())) (· = true) = 1 / 128 ∧
  Real.pi ^ 2 * (2 * 1 + 0) ^ 3 / (3 * 32) < 1
def Claim : Prop := Grover ∧ Deutsch ∧ Noticed ∧ Marked ∧ Looked ∧ Collides ∧ Ranged

theorem pr_point {β : Type} [Fintype β] [Nonempty β] (b : β) : pr (unif β) (· = b) = 1 / Fintype.card β := by
  rw [pr, show {a : β | a = b} = {b} from rfl, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]; simp
theorem grover_holds : Grover := by
  have share (_ : Fin 4) : pr (unif (Fin 4)) (· ∈ ({0} : Set (Fin 4))) ≤ 1 / 4 := (pr_point 0).trans_le (by simp)
  refine ⟨⟨Wit.mass_first (by norm_num), fun _ => ⟨fun x => ⟨rfl, one_pos, fun _ => trivial⟩, (Finset.card_singleton _).le, le_rfl,
    Wit.reflect_keeps.trans (Wit.one_any _ _), fun _ => trivial⟩⟩, share 0, ?_, fun p hp => ?_⟩
  · have e : (0 : ZMod 2) ≠ 1 := by decide
    rw [search, pr_eq, random, ← lazy_rename (R := fun _ => Fin 4) (fun _ => unif _) (Wit.laws 3) .inr (fun _ y => y) Sum.inr_injective
      fun _ => PMF.map_id _, Wit.avg_eq _ _ Wit.four _ (fun v => .ofReal (Wit.hits v)) fun g => ?_, Wit.lazy_four _ fun _ => rfl,
      ← Wit.found_eq, Wit.grover_holds.1, ENNReal.toReal_ofReal (by norm_num)]
    rw [fixed_via (v := fun x => g (.inr x)) fun _ => rfl]
    refine (Wit.val_every (S := Wit.one 4) (fun p : Program (Fin 4) (Fin 4) (Fin 4) => avg (fixed (fun x => g (.inr x))
      (p.bind fun x => .ask x fun y => .ret (y ∈ ({0} : Set (Fin 4))))) (ind id)) (fun x => g (.inr x)) (fun _ => True)
      (fun _ _ _ => rfl) id _ (fun _ => trivial) _).trans ?_
    refine (avg_bind (born Wit.reflect (Wit.post 4 fun x => Wit.mark (m := 3) (g (.inr x))))
      (fun i => PMF.pure (g (.inr i) ∈ ({0} : Set (Fin 4)))) _).trans (Eq.trans ?_ (avg_pure _ _).symm)
    rw [show (![_, _, _, _] : Fin 4 → ZMod 2) = fun x => Wit.mark (m := 3) (g (.inr x)) from funext fun x => by fin_cases x <;> rfl,
      tsum_fintype, Wit.hits, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (Wit.weight_nonneg _ i) (by split <;> norm_num)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Wit.born_eq _ _ _ (Wit.mass_shift_first (by norm_num) _) (Wit.mass_reflect _) (Wit.weight_nonneg _) (Wit.sum_weight _),
      ENNReal.ofReal_mul (Wit.weight_nonneg _ i), avg_pure]
    by_cases h : g (.inr i) = (0 : Fin 4) <;> simp [Wit.mark, ind, h, e]
  · obtain ⟨A, c, e⟩ := classicalCase Unit _ _ _ (fun _ => p) 1 fun _ => hp
    have := search_holds _ _ _ _ A 0 0 1 share c
    rw [e] at this
    refine this.trans (le_of_eq ?_)
    simp only [Nat.cast_zero, zero_mul, Real.sqrt_zero, mul_zero, add_zero]
    rw [Real.sq_sqrt (by norm_num)]; norm_num
theorem fixed_deutsch (g : Fin 2 → ZMod 2) : fixed g (Wit.deutsch.shadow ()) = .pure (g 0 + g 1) := by
  refine (Wit.val_every (S := Wit.one 2) (fixed g) g (fun _ => True) (fun _ _ _ => rfl) id (fun _ r => r) (fun _ => trivial) _).trans ?_
  show (born Wit.signs (shift (S := Wit.one 2) {0} g (Wit.first 2))).bind _ = _
  rw [Wit.born_signs, PMF.pure_bind]
  exact congrArg PMF.pure ((by decide : ∀ b : ZMod 2, (if (if b = 1 then (1 : Fin 2) else 0) = 1 then (1 : ZMod 2) else 0) = b) _)
theorem deutsch_holds : Deutsch := by
  have s (p) : sums p = (Wit.sums p).toReal := pr_true _
  refine ⟨usualCaps _ _ _ _ _ _ _ _ _ _ Wit.deutsch_holds.1, by rw [s, Wit.deutsch_holds.2.1]; rfl,
    fun p hp => by rw [s, Wit.deutsch_holds.2.2 p hp]; simp, Wise.needsTwo.2.2.2.1, fun h => ?_⟩
  rw [(randomFunction _ _ _ _).1] at h
  simp only [fixed_deutsch] at h
  have : (1 : ZMod 2) ∈ ((unif (Fin 2 → ZMod 2)).bind fun g => PMF.pure (g 0 + g 1)).support :=
    (PMF.mem_support_bind_iff _ _ _).2 ⟨![0, 1], by simp, by simp⟩
  rw [show ((unif (Fin 2 → ZMod 2)).bind fun g => PMF.pure (g 0 + g 1)) = (unif (ZMod 2)).bind fun k => PMF.pure (k + k) by
    convert h] at this
  obtain ⟨k, -, hk⟩ := (PMF.mem_support_bind_iff _ _ _).1 this
  exact (by decide : ∀ k : ZMod 2, 1 ≠ k + k) k ((PMF.mem_support_pure_iff _ _).1 hk)
attribute [local irreducible] ReprogramWit.setter ReprogramWit.fresher in
theorem noticed : Noticed := by
  refine ⟨⟨ReprogramWit.setter, ReprogramWit.setter_caps _ (fun _ => rfl) fun _ => rfl, ReprogramWit.setter_sets _ fun _ => rfl, ReprogramWit.setter_gap.2,
    ReprogramWit.setter_gap.1⟩, ⟨ReprogramWit.fresher, ReprogramWit.fresher_caps _ (fun _ => rfl) fun _ => rfl, ReprogramWit.fresher_sets, ?_⟩, ?_⟩
  · rw [ReprogramWit.fresher_chances.1, ReprogramWit.fresher_chances.2]; norm_num
  · have : √(1 * 2 * (1 / 101 : ℝ)) < 15 / 100 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    linarith
theorem marked : Marked := by
  let A : Alg Unit (Fin 8) Bool Bool := Hiding.Wit.probe (M := 8) Hiding.Wit.single (· = 1)
  have value (b : Bool) {a : ℝ} (h : ∀ s, (fixed (spot.F b s) (A.shadow ()) true).toReal = a) :
      spot.pr b A.shadow (fun _ b => b = true) = a := by
    have e (s) : avg ((fixed (spot.F b s) (A.shadow (spot.z s))).map (s, ·)) (ind fun r => r.2 = true) = .ofReal a := by
      rw [avg_map, ← h s, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]; exact avg_true _
    rw [Pair.pr, pr_eq, avg_bind]
    simp only [e, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    exact ENNReal.toReal_ofReal (h (0 : Fin 8) ▸ ENNReal.toReal_nonneg)
  refine ⟨A, Hiding.Wit.probe_meets fun x => ⟨rfl, one_pos, fun _ => trivial⟩, fun z H x => ?_, value _ fun s => ?_,
    value _ fun s => ?_, fun h => ?_⟩
  · by_cases e : H = fun _ => false
    · have a : (fun w => spot.z w = z ∧ spot.F false w = H ∧ x ∈ spot.S w) = (· = x) := funext fun w => propext ⟨fun h => h.2.2.symm, fun h => ⟨rfl, e.symm, h.symm⟩⟩
      have b : (fun w => spot.z w = z ∧ spot.F false w = H) = fun _ => True := funext fun w => by simp [spot, e]
      rw [a, b]
      exact (pr_point (β := Fin 8) x).trans_le (by simp [pr_eq, ind, avg, PMF.tsum_coe])
    · have a : (fun w => spot.z w = z ∧ spot.F false w = H ∧ x ∈ spot.S w) = fun _ => False :=
        funext fun w => by simp [spot, Ne.symm e]
      rw [a]
      exact le_trans (by simp [pr]) (mul_nonneg (by norm_num) (pr_nonneg _ _))
  · exact (Hiding.Wit.probe_value (Hiding.Wit.spot 8 true s) true s _ fun x => Hiding.Wit.law_single _ x).trans (by norm_num)
  · exact (Hiding.Wit.probe_value (Hiding.Wit.spot 8 false s) false s _ fun x => Hiding.Wit.law_single _ x).trans (by norm_num)
  · exact Hiding.Wit.gains.2.2.2.2 (by simpa [Near] using h.2.1)
theorem looked : Looked := by
  obtain ⟨A, c, e⟩ := classicalCase Unit (Fin 8) Bool Bool (fun _ => call 0) 1 fun _ => ⟨le_rfl, fun _ => trivial⟩
  have value (b : Bool) : spot.pr b (fun _ => call 0) (fun _ b => b = true) = pr (unif (Fin 8)) fun s => (b && decide (0 = s)) = true := by
    rw [Pair.pr, pr_eq, pr_eq, avg_bind]
    exact congrArg _ (tsum_congr fun s => congrArg _ ((avg_map _ _ _).trans (avg_pure _ _)))
  refine ⟨A, c, ?_, ?_⟩ <;> rw [e, value]
  · simpa [eq_comm] using pr_point (0 : Fin 8)
  · simp [pr]
theorem collision_fixed {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y] (p : Program X Y (X × X)) (out : (X → Y) → X × X)
    (h : ∀ g, fixed g p = .pure (out g)) : collision p = pr (unif (X → Y)) fun g => (out g).1 ≠ (out g).2 ∧ g (out g).1 = g (out g).2 := by
  rw [collision, (randomFunction _ _ _ _).1, pr_eq, pr_eq, avg_bind]
  refine congrArg _ (tsum_congr fun g => congrArg _ ?_)
  show avg (fixed g (p.bind _)) _ = _
  rw [fixed_bind', h, PMF.pure_bind]
  exact avg_pure _ _
theorem collides : Collides := by
  let pair (i : Fin (288 + 1)) : Fin 17 × Fin 17 := finProdFinEquiv.symm (i : Fin (17 * 17))
  let pick (y : Fin 17 → ZMod (15 + 1)) : Fin (288 + 1) := Classical.epsilon fun i => (pair i).1 ≠ (pair i).2 ∧ y (pair i).1 = y (pair i).2
  refine ⟨⟨⟨CollideWit.regs 17 15 17, Pi.single (id, 0, ()) 1, fun _ => .layer Finset.univ (fun x => .ask x .ret)
    (.act 288 (CollideWit.op pick) fun i => .ret (pair i))⟩, ⟨CollideWit.mass_single (d := _) _, fun _ =>
      ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, (Finset.card_fin 17).le, le_rfl, CollideWit.kraus (d := _) pick, fun _ => trivial⟩⟩, ?_⟩, ?_⟩
  · rw [collision_fixed _ (fun g => pair (pick g)) fun g => ?_]
    · have all (g : Fin 17 → ZMod 16) : (pair (pick g)).1 ≠ (pair (pick g)).2 ∧ g (pair (pick g)).1 = g (pair (pick g)).2 := by
        obtain ⟨a, b, hab, e⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by rw [ZMod.card, Fintype.card_fin]; norm_num)
        exact Classical.epsilon_spec (p := fun i => (pair i).1 ≠ (pair i).2 ∧ g (pair i).1 = g (pair i).2)
          ⟨(finProdFinEquiv (a, b) : Fin (17 * 17)), by simp only [pair, Equiv.symm_apply_apply]; exact ⟨hab, e⟩⟩
      simp only [pr_eq, avg, ind, if_pos (all _), mul_one, PMF.tsum_coe, ENNReal.toReal_one]
    · refine (Hiding.Wit.fixed_layer (S := CollideWit.regs 17 15 17) g (v := g) (f := fun x => .ask x .ret)
        (fun x => law_val g (o := fun _ => true) (j := 1) ⟨rfl, one_pos, fun _ => trivial⟩) _).trans ?_
      rw [CollideWit.shift_start, shadow_act, CollideWit.born_single]
      exact PMF.pure_bind _ _
  · rw [collision, random, pr_eq]
    show (avg (lazy (V := fun _ => ZMod 16) _ (.ask (0 : Fin 2) fun u => .ask (1 : Fin 2) fun v => .ret ((0 : Fin 2) ≠ 1 ∧ u = v)) _) _).toReal = _
    rw [lazy_ask_none _ rfl, avg_bind]
    have each (u : ZMod 16) : avg (lazy (V := fun _ : Fin 2 => ZMod 16) (fun _ => unif (ZMod 16))
        (.ask 1 fun v => .ret ((0 : Fin 2) ≠ 1 ∧ u = v)) (Function.update (fun _ => none) 0 (some u))) (ind id) = avg (unif _) (ind (· = u)) := by
      rw [lazy_ask_none _ (by simp), avg_bind]
      exact tsum_congr fun v => congrArg _ ((avg_pure _ _).trans (by simp [ind, eq_comm]))
    have one (u : ZMod 16) : avg (unif _) (ind (· = u)) = .ofReal (1 / 16) := by
      rw [← ENNReal.ofReal_toReal (avg_ne_top _ _), ← pr_eq, pr_point, ZMod.card]; norm_num
    refine (congrArg ENNReal.toReal (tsum_congr fun u => congrArg _ ((by convert each u : _ = _).trans (one u)))).trans ?_
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    exact ENNReal.toReal_ofReal (by norm_num)
theorem ranged : Ranged := by
  let B := Range.Wit.both (Y := ZMod 32) (Z := ZMod 2)
  let host (c : Probe Bool) (_ : Unit) : Program Bool (ZMod 32 × ZMod 2) _ := (·, ()) <$> call c.point
  have sh : ((B.tree ()).serve host (fun a _ => .ret a) ()).shadow B.start = (B.shadow ()).via fun c => call c.point :=
    (shadow_serve_eq _ (every_true _ fun f => stays_unit f) B.start ()).symm.trans (fst_serve _ _)
  refine ⟨⟨B.S, B.start, fun _ => (B.tree ()).serve host (fun a _ => .ret a) ()⟩, ⟨Range.Wit.both_usual.1, fun _ =>
    ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, (Finset.card_singleton _).le, le_rfl, (Range.Wit.both_usual.2 ()).2.2.2.1, fun _ => trivial⟩⟩,
    ?_, by simpa using Range.Wit.lives.choose_spec.choose_spec.2.2.1⟩
  rw [Attacker.shadow, sh, ← (factor_point _).1, ← (factor_point _).2, Range.Wit.both_chances.1, Range.Wit.both_chances.2,
    Range.Wit.cards.1, Range.Wit.cards.2]
  norm_num
theorem witnesses : Claim := ⟨grover_holds, deutsch_holds, noticed, marked, looked, collides, ranged⟩
end Quantum.Textbook.Witness
