import Graupel.Flat.Statement.Corollaries
import Graupel.Generator.Blocks.Main
/-! # Flat Graupel: a block made from 2,304 samples has the distribution of the generator's game -/
noncomputable section
namespace Graupel.Flat.Blocks
open Common Classical Function Matrix Graupel.Generator Graupel.Generator.Blocks

/-- Within the cap, the game draws the seed, and then each call gets a fresh draw. -/
theorem chance_capped {X : Type} [Nonempty X] (ans : GeneratorSeed → PMF X) {D : Prog Unit (fun _ => X) Bool} {n : ℕ}
    (h : Asks D n) : (oracleGame (R := fun _ : Unit => X) n (unif GeneratorSeed) fun K _ => ans K).chance (fun _ => D) =
      (((unif GeneratorSeed).bind fun K => fresh (fun _ => ans K) D) true).toReal := by
  rw [oracleGame, Common.Hop.chance_on]
  refine congrArg (fun p : PMF Bool => (p true).toReal) (congrArg (unif GeneratorSeed).bind (funext fun s => ?_))
  induction D generalizing n with
  | ret a => rfl
  | draw p k ih =>
    refine PMF.ext fun b => (PMF.bind_apply ..).trans ((tsum_congr fun y => ?_).trans (PMF.bind_apply ..).symm)
    by_cases z : p y = 0
    · simp [z]
    · exact congrArg (fun u : PMF Bool => p y * u b) (ih y (h y z))
  | ask x k ih =>
    obtain _ | n := n
    · exact absurd h.1 (by simp)
    · exact congrArg (ans s).bind (funext fun y => ih y (h.2 y))
/-- The answer to one call of the generator's game. -/
def answer (real : Bool) (K : GeneratorSeed) : PMF (Streams × Clear) :=
  (unif Streams).bind fun α => (if real then pure (generate K α) else freshClear).map (α, ·)
/-- The public values of the ninth residue that hold the vectors v a. -/
def ninthOf (v : Fin 256 → Fin 768 → ZMod 769) : Ninth := streamsOf (fun _ => v) 0
theorem ninth_eq (v) : (fun _ : Fin 8 => ninthOf v) = streamsOf fun _ => v := by funext i g r x; rfl
theorem unif_ninth : (unif (Fin 256 → Fin 768 → ZMod 769)).map ninthOf = unif Ninth :=
  unif_map_injective (fun v v' h => congrFun (streamsOf_injective (a₁ := fun _ => v) (a₂ := fun _ => v') (funext fun _ => h)) 0) (by
    iterate 5 rw [Nat.card_fun]
    rw [card_field, Nat.card_zmod]
    iterate 4 rw [← pow_mul]
    congr 1; simp)
theorem answer_eq (real K) : answer real K = (unif Graupel.Streams).bind fun α => (unif (Fin 256 → Fin 768 → ZMod 769)).bind
    fun v => (if real then pure (generate K (α, ninthOf v)) else freshClear).map ((α, ninthOf v), ·) := by
  refine (Generator.unif_prod _).trans (congrArg (PMF.bind _) (funext fun α => ?_))
  rw [← unif_ninth, PMF.bind_map]; rfl

theorem fresh_block {X : Type} [Fintype X] [Nonempty X] (f : Query 769 16 60 2 ℤ → X → Answer 769 767 60 ℤ) :
    fresh (fun x => (unif X).map (f x)) block = (fresh (fun x => (unif X).map (f x)) Generator.Blocks.block).bind fun y =>
      (unif (Fin 256 → X)).map fun w => ((y.1, ninthOf fun a => (f (⟨a / 128, by omega⟩, fun _ => arcsQuarter) (w a)).1), y.2,
        fun r (a : Fin 256) => (f (⟨a / 128, by omega⟩, fun _ => arcsQuarter) (w a)).2 r) := by
  have one (x : Query 769 16 60 2 ℤ) : fresh (A := fun _ => Answer 769 767 60 ℤ) (fun x => (unif X).map (f x)) (call x) =
      (unif X).map (f x) := PMF.bind_pure _
  refine (fresh_bind ..).trans (congrArg (PMF.bind _) (funext fun y => (fresh_bind ..).trans ?_))
  simp only [fresh_each, one, each_pmf_map, ← unif_pi, PMF.bind_map]
  rfl
theorem real_block (k : Generator.Secrets 769 767 60 2) :
    fresh (fun x : Query 769 16 60 2 ℤ => (unif (Fin (767 + 1) → ZMod 769)).map fun a =>
      ((a, fun r => (x.2 r).at (a ⬝ᵥ k r x.1)) : Answer 769 767 60 ℤ)) block = answer true (seedOfSecrets k) := by
  rw [fresh_block, Generator.Blocks.real_block, answer_eq, Generator.Blocks.answer, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun α => ?_)
  refine (congrArg (PMF.bind · _) (PMF.pure_map ..)).trans ((PMF.pure_bind ..).trans ?_)
  refine congrArg (PMF.bind _) (funext fun v => Eq.trans (congrArg PMF.pure ?_) (PMF.pure_map _ _).symm)
  refine Prod.ext rfl (Prod.ext rfl (funext fun r => funext fun a => ?_))
  simp only [generate, ninth_eq, arcsQuarter_at, residue_eq]
theorem ideal_block :
    fresh (fun x : Query 769 16 60 2 ℤ => (unif ((Fin (767 + 1) → ZMod 769) × (Fin 60 → ZMod 769))).map fun d =>
      ((d.1, fun r => (x.2 r).at (d.2 r)) : Answer 769 767 60 ℤ)) block = answer false 0 := by
  let e : (Fin 256 → Fin 768 → ZMod 769) × (Fin 60 → Fin 256 → ZMod 769) ≃
      (Fin 256 → (Fin (767 + 1) → ZMod 769) × (Fin 60 → ZMod 769)) :=
    ⟨fun d a => (d.1 a, fun r => d.2 r a), fun w => (fun a => (w a).1, fun r a => (w a).2 r), fun _ => rfl, fun _ => rfl⟩
  rw [fresh_block, Generator.Blocks.ideal_block, answer_eq, Generator.Blocks.answer, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun α => (PMF.bind_map ..).trans ?_)
  refine Eq.trans (congrArg (PMF.bind _) (funext fun b => (unif_bind_equiv e _).symm.trans (Generator.unif_prod _))) ?_
  refine (PMF.bind_comm ..).trans (congrArg (PMF.bind _) (funext fun v => Eq.trans ?_ (PMF.map_bind ..).symm))
  refine congrArg (PMF.bind _) (funext fun b => Eq.trans ?_ (PMF.map_comp ..).symm)
  refine congrArg (PMF.bind _) (funext fun u => congrArg PMF.pure (Prod.ext rfl (Prod.ext rfl ?_)))
  exact funext fun r => funext fun a => arcsQuarter_at _

/-- The distinguisher of the generator's game on samples. -/
def toSamples (D : Teller) : Distinguisher 769 767 16 60 2 ℤ := (D.via fun _ => block).bind fun b => .ret (b = true)
theorem fresh_toSamples (g : (x : Query 769 16 60 2 ℤ) → PMF (Answer 769 767 60 ℤ)) (D : Teller) :
    fresh g (toSamples D) = (fresh (fun _ => fresh g block) D).bind fun b => PMF.pure (b = true) := by
  rw [toSamples, fresh_bind, fresh_via]; rfl
theorem advantage_eq {D : Teller} (h : Asks D (2 ^ 64)) :
    Graupel.advantage Flat.generator D = |Generator.generator (toSamples D)| := by
  refine (congrArg₂ (fun a b : ℝ => |a - b|) (chance_capped (answer true) h) (chance_capped (answer false) h)).trans ?_
  rw [Generator.generator, samples_Pr, samples_Pr]
  congr 3
  · rw [← unif_seed, PMF.bind_map, ← Generator.Blocks.verdict, PMF.bind_bind]
    refine congrFun (congrArg _ (congrArg (PMF.bind _) (funext fun k => ?_))) True
    rw [fresh_toSamples, Function.comp_apply, ← real_block k]
    exact congrArg (fun g => (fresh (fun _ => fresh g block) D).bind _) (funext fun x => rfl)
  · have same (K : GeneratorSeed) : answer false K = answer false 0 := by
      simp only [answer, Bool.false_eq_true, if_false]
    simp only [same, PMF.bind_const]
    rw [← Generator.Blocks.verdict, fresh_toSamples, ← ideal_block]
    refine congrFun (congrArg _ (congrArg (fun g => (fresh (fun _ => fresh g block) D).bind _) (funext fun x => ?_))) True
    exact Generator.unif_prod _
theorem advantage_le {D : Teller} (h : Asks D (2 ^ 64)) : Graupel.advantage Flat.generator D ≤ advLwe D := by
  have near := (Generator.from_lwe 769 767 16 60 2 ℤ (toSamples D)).1
  have sum := Finset.abs_sum_le_sum_abs (fun h => lweRamp 769 767 16 (toLwe h D)) Finset.univ
  have tri := abs_sub_abs_le_abs_sub (Generator.generator (toSamples D)) (∑ h, lweRamp 769 767 16 (toLwe h D))
  have count : ((60 : ℕ) : ℝ) * (2 : ℕ) / ((769 : ℕ) : ℝ) ^ (767 + 1) = 120 / 769 ^ 768 := by
    congr 1; norm_num
  rw [count] at near
  rw [advantage_eq h, advLwe]
  generalize (120 : ℝ) / 769 ^ 768 = ε at near ⊢
  exact (sub_le_iff_le_add'.1 (tri.trans near)).trans (add_le_add_left sum _)

theorem block_calls : block.Calls (fun _ => true) 2304 :=
  Prog.Calls.bind_le Generator.Blocks.block_calls (fun _ => Prog.Calls.bind_le (Prog.Calls.each fun _ => Prog.Calls.call_one _)
    (fun _ => Prog.Calls.pure _ 0) (le_refl 256)) (by norm_num)
theorem toLwe_calls {D : Teller} {m : ℕ} (h : Fin 60) (hD : Asks D m) : Asks (toLwe h D) (2304 * m) := fun _ _ _ _ => by
  refine law_mono (law_via (c := 1) (fun _ => ?_)
    (law_bind (b := 0) (law_via (fun _ => block_calls.law) hD) fun _ => trivial)) (one_mul _).le
  exact ⟨le_rfl, fun _ _ _ _ _ => trivial⟩
theorem from_lwe : Claim := fun _ => ⟨advantage_le, fun _ => toLwe_calls⟩
end Graupel.Flat.Blocks
