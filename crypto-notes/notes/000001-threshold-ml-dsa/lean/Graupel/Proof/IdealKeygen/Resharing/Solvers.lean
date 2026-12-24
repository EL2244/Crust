import Graupel.Proof.IdealKeygen.Resharing.Callers
import Graupel.Proof.StrongCorollaries
import Graupel.Reshare.Proof.Corollaries
open Common.Hop Graupel.Proof
/-! # Graupel across resharing after the ideal key generation: the counts of the reductions, and standard problems -/
noncomputable section
namespace Graupel.Reshare.AfterKeygen.Solver
open Classical Finset Function Common Common.Threshold
open Common (Layer Sends)
open Graupel.Proof.Hops.Tool Graupel.Proof.Two
open Graupel.Proof.Whole (Pays byMark costs_call costs_ite costs_sample)
open Graupel.Proof.Solver (messages own_messages)
open Graupel.Tamper (ora)
open Graupel.IdealKeygen (core_stepped core_sends inner_stepped lock_stepped blocks_stepped forger_stepped)
variable {E : Evaluator} {L : Line} {kem : Kem} {d p s : ℕ} (F : Prims E L kem.CT) (C : Finset (Seat L))
attribute [local irreducible] rings

/-! ## The reductions above the key stores -/
theorem pays_capsules : Pays (capsules F C) (fun _ => p) d (price F d d (p + 2 * d)) (0 + (0 + d * 3)) (d * 4 + 0 + 0) :=
  (pays_toStores F C).comp (pays_toKem F C)
theorem pays_prf (level) (l : p ≤ s) (l' : d ≤ s) :
    Pays (prf F C level) (fun _ => p) d (price F d s (2 * s)) (0 + (0 + d * 3)) (d * 4 + 0 + 0) :=
  (pays_toStores F C).comp (pays_stores F C fun _ _ _ => costs_ite (fun _ => costs_call _ l) (costs_call _ l'))
theorem pays_collision : Pays (toCollision F C) (fun _ => 0) d (price F d 0 (2 * 0)) (0 + (0 + d * 3)) (d * 4 + 0 + 0) :=
  (pays_picked F C fun _ _ _ _ => by exact trivial).comp (pays_stores F C fun _ _ _ => costs_sample _)
variable (A : Adversary F)
theorem run_central : (central F C).run A = AfterKeygen.central F C A :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (composes ..))))))
theorem run_tableless : (tableless F C).run A = AfterKeygen.tableless F C A :=
  (composes ..).trans (congrArg _ (run_central F C A))
theorem run_fresh : (freshBlocks F C).run A = AfterKeygen.freshBlocks F C A :=
  (composes ..).trans (congrArg _ (run_tableless F C A))
theorem run_opening : (opening F C).run A = IdealKeygen.toOpening.run (AfterKeygen.central F C A) :=
  (composes ..).trans (congrArg _ (run_central F C A))
theorem run_circular : (circular F C).run A = IdealKeygen.toCircular.run (AfterKeygen.central F C A) :=
  (composes ..).trans (congrArg _ (run_central F C A))
theorem run_generator : (generator F C).run A = IdealKeygen.toBlocks.run (AfterKeygen.tableless F C A) :=
  (composes ..).trans (congrArg _ (run_tableless F C A))
theorem run_lock (m) : (lock F C m).run A =
    (Lock.reduction (Sign.setup caps engine) m).run (IdealKeygen.toLock.run (AfterKeygen.freshBlocks F C A)) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (run_fresh F C A))))
theorem run_forger : (forger F C).run A = IdealKeygen.toForger.run (AfterKeygen.freshBlocks F C A) :=
  (composes ..).trans (congrArg _ (run_fresh F C A))
theorem run_capsules : (capsules F C).run A = (toKem F C).run (caller F C A) := composes ..
theorem run_prf (level) : (prf F C level).run A = (toPrf F C level).run (caller F C A) := composes ..
theorem named : Named := fun _ _ _ F C A => by
  simp only [run_opening, run_circular, run_generator, run_lock, run_forger, run_capsules, run_prf]
  exact ⟨rfl, rfl, rfl⟩

/-! ## The chain down to the ideal signer -/
theorem profile_central : (central F C).Profile (isOracle F) (onBelow ora) fun k => max (max k 2) 1 :=
  let ⟨a, b, e, f⟩ := tallied F C
  Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (tallied_toWide F C).1 a.1) b.1) e.1) f.1
theorem profile_forger : (forger F C).Profile (isOracle F) (fun _ => true) (max · 2) :=
  profile_mono (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (profile_central F C) core_stepped.1)
    inner_stepped.1.1) forger_stepped.1) fun k => by omega
/-- Each step of the adversary costs at most 5,749,072 calls below and of the layers' own oracles. -/
theorem pays_central : Pays (central F C) (byMark (onBelow ora) 1 1) 1 (byMark (isOracle F) 2 5749072)
    (134 + (265 + (396 + (50752 + 5749072)))) (5749072 + 50752 + 396 + 265 + 134) :=
  let ⟨a, b, e, f⟩ := tallied F C
  (((((tallied_toWide F C).pays (d := 2) (d' := 2) (g := 50752) (k := 5749072) le_rfl le_rfl (by norm_num)).comp
    (a.pays (d := 2) (d' := 2) (g := 396) (k := 50752) le_rfl le_rfl (by norm_num))).comp
    (b.pays (d := 1) (d' := 2) (g := 265) (k := 396) le_rfl le_rfl (by norm_num))).comp
    (e.pays (d := 1) (d' := 1) (g := 134) (k := 265) le_rfl le_rfl (by norm_num))).comp
    (f.pays (d := 1) (d' := 1) (g := 1) (k := 134) le_rfl le_rfl (by norm_num))
theorem asks_below : Asks ((opening F C).run A ()) 1 ∧ Asks ((circular F C).run A ()) 1 ∧
    Asks ((generator F C).run A ()) (2 ^ 64) ∧ ∀ m, Asks ((lock F C m).run A ()) (2 ^ 60 * 768 * 64) := by
  simp only [run_opening, run_circular, run_generator, run_lock]
  exact ⟨IdealKeygen.opening_asks _, IdealKeygen.circular_asks _, IdealKeygen.blocks_asks _, fun m => lock_asks _ m _⟩
attribute [local irreducible] Layer.Own
variable {A} {M : ℕ} (sends : Sends (isOracle F) A M)
include sends
theorem counted_central : Graupel.Solver.Counted (central F C) (isOracle F) (onBelow ora) A 2 (6000000 * (M + 2)) :=
  ⟨⟨_, profile_central F C, rfl⟩, (pays_central F C).own sends (k := 6000000) (fun x hx => (if_neg hx).trans_le (by norm_num))
    (by rintro (y | y); exacts [(Bool.toNat_le _).trans (ite_self 1).ge, le_rfl]) (by omega)⟩
theorem told_central : (central F C).Own (isOracle F) (messages (onBelow ora)) A (14336 * (M + 2) + 262) := by
  obtain ⟨a, b, e, f⟩ := tallied F C
  have := own_messages f.1 f.2.2.1 (own_messages e.1 e.2.2.1 (own_messages b.1 b.2.2.1 (own_messages a.1 a.2.2.1
    ((Pass.owns _ _ _ _ _ _ _ _ _ _ _ A M sends).1 _ _ (tallied_toWide F C).2.2.1))))
  exact (Pass.owns _ _ _ _ _ _ _ _ _ _ _ A M sends).2.2 _ _ (by omega) this
theorem counted_fresh : Graupel.Solver.Counted (freshBlocks F C) (isOracle F) ora A 2 (6000000 * (M + 2)) ∧
    (freshBlocks F C).Own (isOracle F) (messages ora) A (14336 * (M + 2) + 266) := by
  have told := told_central F C sends
  have told2 := own_messages core_stepped.1 core_sends told
  have three := Tamper.Solver.below (Tamper.Solver.below (counted_central F C sends) told core_stepped rfl) told2 inner_stepped.1 rfl
  have told3 := own_messages inner_stepped.1.1 inner_stepped.2 told2
  simp only [zero_mul, add_zero, one_mul] at three told3
  exact ⟨three, told3⟩
theorem counted_forger : Graupel.Solver.Counted (forger F C) (isOracle F) (fun _ => true) A 2
    (6000000 * (M + 2) + 34 * (14336 * (M + 2) + 266 + 2)) :=
  Tamper.Solver.below (counted_fresh F C sends).1 (counted_fresh F C sends).2 forger_stepped rfl
theorem counted_generator : ∃ n, n ≤ 2 ^ 23 * (M + 2) ∧ Graupel.Solver.Counted (generator F C) (isOracle F) (fun _ => false) A 2 n :=
  have told := told_central F C sends
  have b := Tamper.Solver.below (Tamper.Solver.below (counted_central F C sends) told core_stepped rfl)
    (own_messages core_stepped.1 core_sends told) blocks_stepped rfl
  ⟨_, by omega, b⟩
theorem asks_capsules (x) : Asks ((capsules F C).run A x) (2 ^ 9 * (M + 2)) :=
  Pass.sends_layer (profile_picked F C _) ((pays_capsules F C (d := 0) (p := 1)).own (k := 2 ^ 9) sends
    (price_le F (by norm_num)) (by rintro (_ | _) <;> exact le_rfl) (by omega)) x
theorem asks_prf (level) : Asks ((prf F C level).run A ()) (2 ^ 14 * (M + 2)) :=
  Pass.sends_layer (profile_picked F C _) ((pays_prf F C (d := 0) (p := 1) level le_rfl zero_le_one).own (k := 2 ^ 14)
    sends (price_le F (by norm_num)) (by rintro (_ | _) <;> exact le_rfl) (by omega)) ()
omit sends
attribute [local irreducible] Law.Calls
theorem costs : Costs := fun _ _ _ F C A qH M b => by
  obtain ⟨u, v, w, y⟩ := asks_below F C A
  refine ⟨asks_capsules F C fun x => (b x).2, asks_prf F C fun x => (b x).2, u, v, w, y, fun x => ?_⟩
  exact Law.calls_mono (calls_layer (k := 2) (profile_forger F C) (by decide) (Proof.Solver.own_weaker
    (by rintro (_ | _) _ <;> rfl) (counted_forger F C fun x => (b x).2).2) (fun x => (b x).1) x) (by omega)
theorem lifted : Lifted := fun E L kem F C B q d h M caps' sends => by
  obtain ⟨-, -, -, -, -, ⟨-, -, arms⟩, -⟩ := Sign.profiles caps engine
  obtain ⟨lane, -⟩ := Lock.profiles Hops.tools
  have one := counted_central F C sends
  have told := told_central F C sends
  obtain ⟨three, told3⟩ := counted_fresh F C sends
  have four := Tamper.Solver.below three told3 lock_stepped.1 rfl
  have told4 := own_messages lock_stepped.1.1 lock_stepped.2 told3
  have a : Graupel.Solver.Counted (opening F C) _ _ _ _ _ := Tamper.Solver.below one told IdealKeygen.opening_stepped rfl
  have b : Graupel.Solver.Counted (circular F C) _ _ _ _ _ := Tamper.Solver.below one told IdealKeygen.circular_stepped rfl
  obtain ⟨_, room, g⟩ := counted_generator F C sends
  have e (m) : Graupel.Solver.Counted (lock F C m) _ _ _ _ _ := four.comp told4
    (fun x s hx => ⟨_, (lane _ m).1.host s x hx, fun k => (lane _ m).1.weigh _ x k hx⟩) rfl ((lane _ m).2.1 16 arms)
  have t : Graupel.Solver.Counted (capsules F C) (isOracle F) (fun _ => false) B.shadow 1 (2 ^ 15 * (M + 2)) :=
    ⟨⟨_, profile_picked F C _, rfl⟩, (pays_capsules F C (d := 1) (p := 0)).own (k := 2 ^ 15) sends
      (price_le F (by norm_num)) (by rintro (_ | _) <;> simp) (by omega)⟩
  have u (level) : Graupel.Solver.Counted (prf F C level) (isOracle F) (fun _ => false) B.shadow 1 (2 ^ 15 * (M + 2)) :=
    ⟨⟨_, profile_picked F C _, rfl⟩, (pays_prf F C (d := 1) (p := 0) level zero_le_one le_rfl).own (k := 2 ^ 15) sends
      (price_le F (by norm_num)) (by rintro (_ | _) <;> simp) (by omega)⟩
  have v : Graupel.Solver.Counted (toCollision F C) (isOracle F) (fun _ => false) B.shadow 1 (2 ^ 15 * (M + 2)) :=
    ⟨⟨_, profile_picked F C _, rfl⟩, (pays_collision F C (d := 1)).own (k := 2 ^ 15) sends (price_le F (by norm_num))
      (by rintro (_ | _) <;> simp) (by omega)⟩
  obtain ⟨a', b', g', e'⟩ := asks_below F C B.shadow
  exact ⟨v.row caps' (by omega) fun _ => Graupel.Solver.calls_closed _, t.row caps' (by omega) (asks_capsules F C sends),
    fun level => (u level).row caps' (by omega) fun _ => asks_prf F C sends level, a.row caps' (by omega) fun _ => a',
    b.row caps' (by omega) fun _ => b', g.row caps' room fun _ => g', fun m => (e m).row caps' (by omega) fun _ => e' m,
    (counted_forger F C sends).row caps' (by omega) fun _ => _root_.Common.calls_none _, fun a n m => by
      simpa only [one_mul] using Proof.Solver.parted _ _ _ _ _ _ _ _ _ _ _ _ B 1 q d h 2 1 n m a (profile_forger F C) caps' (by decide)⟩

/-! ## Standard problems -/
theorem standardSolvers : StandardSolvers := fun E L kem F C M => by
  have profile := profile_forger F C
  have forger {A : Adversary F} (sends : Sends (isOracle F) A M) : ∃ n, n + 8 ≤ 2 ^ 23 * (M + 2) ∧
      Graupel.Solver.Counted (forger F C) (isOracle F) (fun _ => true) A 2 n :=
    have a := counted_forger F C sends; ⟨_, by omega, a⟩
  refine ⟨fun A qH b => Standard.few (forger fun x => (b x).2) profile (fun x => (b x).1) (asks_below F C A).2.2.1,
    fun B q d h caps sends => ⟨Standard.solved caps (forger sends) profile (counted_generator F C sends)
      (asks_below F C B.shadow).2.2.1, fun a => ?_⟩⟩
  obtain ⟨-, k, p, -⟩ := lifted E L kem F C B q d h M caps sends
  have one (real) : Graupel.Solver.Hosted (kems L kem real) := Graupel.Solver.hosted fun z => z.elim
  have yes : Graupel.Solver.Hosted (prfs F true) := Graupel.Solver.hosted fun _ => inferInstanceAs (Countable Key)
  have no : Graupel.Solver.Hosted (prfs F false) := Graupel.Solver.hosted fun z => Top.countable_prf z.2
  refine (named E L kem F C B.shadow).1.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (congrArg _ (congrArg₂ (· - ·)
    (one _ _ _ _ _ _ _ _ _ _ _ _ _ (k a)).1.symm (one _ _ _ _ _ _ _ _ _ _ _ _ _ (k a)).1.symm))) (sum_congr rfl fun l _ => ?_))
  exact congrArg abs (congrArg₂ (· - ·) (yes _ _ _ _ _ _ _ _ _ _ _ _ (p l a)).1.symm (no _ _ _ _ _ _ _ _ _ _ _ _ (p l a)).1.symm)
set_option exponentiation.threshold 600
variable (A) {x : Generator.Blocks.Teller → ℝ} {y : Ladder.KeyOnly .rom → ℝ}
theorem rises (u : x ∈ generatorTerms) (f : ∀ B, World.rom.nma65 true B ≤ y B) {n ε : ℝ} (n0 : 0 ≤ n) (e : 0 ≤ ε) :
    let a := staying F C A + x ((generator F C).run A ()); let b := 2 ^ (1.21 : ℝ) * y ((forger F C).run A)
    bound n ε (outer F C A) (machinery F C A) (core F C A) ≤ bound n ε (outer F C A) a b ∧
    quantumBound n ε (outer F C A) (machinery F C A) (core F C A) ≤ quantumBound n ε (outer F C A) a b := by
  obtain ⟨-, m, k⟩ := named E L kem F C A
  refine Sizes.claims.2.1 _ _ _ _ _ _ _ _ _ _ n0 e
    (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)) (sum_nonneg fun _ _ => abs_nonneg _))
    (mul_nonneg (Real.rpow_nonneg zero_le_two _) ENNReal.toReal_nonneg) le_rfl le_rfl le_rfl
    ((m.trans (add_right_comm ..)).trans_le (add_le_add le_rfl (Top.generator_term u _ (asks_below F C A).2.2.1)))
    (k.trans_le (mul_le_mul_of_nonneg_left (f _) (by positivity)))
theorem fromStandard_of (classical : Unforgeable) (quantum : QuantumUnforgeable) : FromStandard := fun x u => by
  have first {y : Ladder.KeyOnly .rom → ℝ} (f : ∀ B, World.rom.nma65 true B ≤ y B) : UnforgeableWith x y :=
    fun E L kem F C ε A qH M fits e ok b =>
      (classical E L kem F C ε A qH M fits e ok b).trans (rises F C A u f (Top.calls_nonneg _ M) e).1
  exact ⟨fun _ v => ⟨first (Top.key_term v), fun E L kem F C ε B q d h M fits e ok caps b =>
    (quantum E L kem F C ε B q d h M fits e ok caps b).trans
      (rises F C B.shadow u (Top.key_term v) (add_nonneg (by positivity) (Top.calls_nonneg _ M)) e).2⟩,
    fun passes pre S low high => first fun B => Graupel.Ending.toStock B passes pre S low high⟩
end Graupel.Reshare.AfterKeygen.Solver
