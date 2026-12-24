import Graupel.Proof.IdealKeygen.Strong.Join
import Graupel.Proof.IdealKeygen.Strong.MsisCounts
import Graupel.Proof.IdealKeygen.Strong.PrfCounts
import Graupel.Proof.IdealKeygen.Strong.RowCounts
import Graupel.Proof.StrongCorollaries
import Graupel.Statement.IdealKeygen.Strong.Costs
open Common.Hop Graupel.Proof
/-! # Graupel after the ideal key generation: the counts of the reductions for the strong form by points -/
noncomputable section
namespace Graupel.IdealKeygen.Strong
open Classical Finset Function Common Common.Threshold
open Common (Layer Sends)
open Graupel.Proof.Hops.Tool Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Whole (Pays byMark)
open Graupel.Proof.Solver (oracles messages own_messages)
open Graupel.Solver (Counted)
open Graupel.Top (calls_nonneg)
open Graupel.Tamper (ora)
namespace Solver
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (n : ℕ) (A : Lister F T N)
theorem run_front : (front F T N n).run A = sorted F T N n A := composes ..
theorem run_msis : (msis F T N C n).run A = ((course F T N C Tamper.Release.Opens).toMsis C n).run (sifted F T N n A) := composes ..
theorem run_keyed : (keyed F T N C n).run A = (toPrf F T N C).run (sorted F T N n A) :=
  (composes ..).trans (congrArg _ (run_front F T N n A))
theorem run_collision : (collision F T N C n).run A = (toCollision F T N C).run (sorted F T N n A) :=
  (composes ..).trans (congrArg _ (run_front F T N n A))
theorem run_central : (central F T N C n).run A = IdealKeygen.central F T N C (sorted F T N n A) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ ((composes ..).trans
    (congrArg _ ((composes ..).trans (congrArg _ (run_front F T N n A))))))))))
theorem run_tableless : (tableless F T N C n).run A = IdealKeygen.tableless F T N C (sorted F T N n A) :=
  (composes ..).trans (congrArg _ (run_central F T N C n A))
theorem run_fresh : (freshBlocks F T N C n).run A = IdealKeygen.freshBlocks F T N C (sorted F T N n A) :=
  (composes ..).trans (congrArg _ (run_tableless F T N C n A))
theorem run_opening : (opening F T N C n).run A = toOpening.run (IdealKeygen.central F T N C (sorted F T N n A)) :=
  (composes ..).trans (congrArg _ (run_central F T N C n A))
theorem run_circular : (circular F T N C n).run A = toCircular.run (IdealKeygen.central F T N C (sorted F T N n A)) :=
  (composes ..).trans (congrArg _ (run_central F T N C n A))
theorem run_generator : (generator F T N C n).run A = (Tamper.Strong.toBlocks drawing).run (IdealKeygen.tableless F T N C (sorted F T N n A)) :=
  (composes ..).trans (congrArg _ (run_tableless F T N C n A))
theorem run_lock (m) : (lock F T N C n m).run A = (Lock.reduction (Sign.setup caps engine) m).run
    ((Tamper.Strong.toLock drawing).run (IdealKeygen.freshBlocks F T N C (sorted F T N n A))) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (run_fresh F T N C n A))))
theorem run_forger : (forger F T N C n).run A = (Tamper.Strong.toForger Drift.real).run (IdealKeygen.freshBlocks F T N C (sorted F T N n A)) :=
  (composes ..).trans (congrArg _ (run_fresh F T N C n A))
theorem msis_asks (x) : Asks ((msis F T N C n).run A x) 0 := by rw [run_msis]; exact asks_msis F T N C n _ x
theorem generator_asks : Asks ((generator F T N C n).run A ()) (2 ^ 64) := by rw [run_generator]; exact Tamper.Strong.blocks_asks _ _
theorem profile_front : (front F T N n).Profile (isOracle F T N) (isOracle F T N) id :=
  Pass.profile_comp (Tamper.Strong.Front.profile_sifting n) (Tamper.Strong.Front.profile_packing n)
theorem pays_front {d k e : ℕ} : Pays (front F T N n) (byMark (isOracle F T N) d k) e (byMark (isOracle F T N) d k) (0 + 0)
    (d * (4 * n) + d * (7 * 1 * n)) :=
  (Tamper.Strong.Front.pays_sifting n (single F T N)).comp (Tamper.Strong.Front.pays_packing n (single F T N))
theorem profile_central : (central F T N C n).Profile (isOracle F T N) (onBelow ora) fun k => max (max k 2) 1 :=
  let ⟨a, b, e, f⟩ := IdealKeygen.tallied F T N C
  Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (profile_front F T N n)
    (tallied_toWide F T N C).1) a.1) b.1) e.1) f.1
theorem profile_forger : (forger F T N C n).Profile (isOracle F T N) (fun _ => true) (max · 2) :=
  profile_mono (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (profile_central F T N C n) core_stepped.1)
    IdealKeygen.inner_stepped.1.1) (Tamper.Strong.forger_stepped _).1) fun k => by omega
theorem pays_central : Pays (central F T N C n) (byMark (onBelow ora) 1 1) 1 (byMark (isOracle F T N) 2 5684568)
    (134 + (265 + (396 + (50752 + (5684568 + (0 + 0)))))) (2 * (4 * n) + 2 * (7 * 1 * n) + 5684568 + 50752 + 396 + 265 + 134) :=
  let ⟨a, b, e, f⟩ := IdealKeygen.tallied F T N C
  (((((pays_front F T N n).comp ((tallied_toWide F T N C).pays (d := 2) (d' := 2) (g := 50752) (k := 5684568) le_rfl le_rfl
    (by norm_num))).comp (a.pays (d := 2) (d' := 2) (g := 396) (k := 50752) le_rfl le_rfl (by norm_num))).comp
    (b.pays (d := 1) (d' := 2) (g := 265) (k := 396) le_rfl le_rfl (by norm_num))).comp
    (e.pays (d := 1) (d' := 1) (g := 134) (k := 265) le_rfl le_rfl (by norm_num))).comp
    (f.pays (d := 1) (d' := 1) (g := 1) (k := 134) le_rfl le_rfl (by norm_num))
attribute [local irreducible] Layer.Own
variable {A} {M : ℕ} (sends : Sends (isOracle F T N) A M)
include sends
theorem told_front : (front F T N n).Own (isOracle F T N) (messages (isOracle F T N)) A M :=
  (pays_front F T N n (d := 0) (k := 1) (e := 0)).own sends (k := 1) (fun x hx => (if_neg hx).le)
    (by rintro (y | y); exacts [by cases u : isOracle F T N y <;> simp [byMark, u], le_rfl]) (by omega)
theorem counted_central : Counted (central F T N C n) (isOracle F T N) (onBelow ora) A 2 (6000000 * (M + 2) + 22 * n) :=
  ⟨⟨_, profile_central F T N C n, rfl⟩, (pays_central F T N C n).own sends (k := 6000000)
    (fun x hx => (if_neg hx).trans_le (by norm_num))
    (by rintro (y | y); exacts [(Bool.toNat_le _).trans (ite_self 1).ge, le_rfl]) (by omega)⟩
theorem told_central : (central F T N C n).Own (isOracle F T N) (messages (onBelow ora)) A (2 ^ 14 * (M + 2)) := by
  obtain ⟨a, b, e, f⟩ := IdealKeygen.tallied F T N C
  have w := tallied_toWide F T N C
  have := own_messages f.1 f.2.2.1 (own_messages e.1 e.2.2.1 (own_messages b.1 b.2.2.1 (own_messages a.1 a.2.2.1
    (own_messages w.1 w.2.2.1 (told_front F T N n sends)))))
  exact (Pass.owns _ _ _ _ _ _ _ _ _ _ _ A M sends).2.2 _ _ (by omega) this
theorem counted_fresh : Counted (freshBlocks F T N C n) (isOracle F T N) ora A 2 (6000000 * (M + 2) + 22 * n) ∧
    (freshBlocks F T N C n).Own (isOracle F T N) (messages ora) A (2 ^ 14 * (M + 2) + 2 + 2) := by
  have told := told_central F T N C n sends
  have told2 := own_messages core_stepped.1 core_sends told
  have three := Tamper.Solver.below (Tamper.Solver.below (counted_central F T N C n sends) told core_stepped rfl) told2 IdealKeygen.inner_stepped.1 rfl
  have told3 := own_messages IdealKeygen.inner_stepped.1.1 IdealKeygen.inner_stepped.2 told2
  simp only [zero_mul, add_zero, one_mul] at three told3
  exact ⟨three, told3⟩
theorem counted_forger : Counted (forger F T N C n) (isOracle F T N) (fun _ => true) A 2
    (6000000 * (M + 2) + 22 * n + 66 * (2 ^ 14 * (M + 2) + 2 + 2 + 2)) :=
  Tamper.Solver.below (counted_fresh F T N C n sends).1 (counted_fresh F T N C n sends).2 (Tamper.Strong.forger_stepped _) rfl
theorem keyed_asks : Asks ((keyed F T N C n).run A ()) (2 ^ 14 * (M + 2)) := by
  rw [run_keyed]; exact asks_prf F T N C _ M (Tamper.Strong.Front.sends_sorted n (single F T N) sends)
end Solver
open _root_.Graupel.IdealKeygen.Strong.Solver
theorem names : Names := fun _ F T N C n A f => by
  simp only [replaced, run_msis, run_keyed, run_collision, run_opening, run_circular, run_generator, run_lock, run_forger]
  rfl
attribute [local irreducible] Law.Calls Layer.Own
theorem costs : Costs := fun _ F T N C n A qH M b => by
  have sends : Sends (isOracle F T N) A M := fun x => (b x).2
  have few := counted_forger F T N C n sends
  refine ⟨msis_asks F T N C n A, keyed_asks F T N C n sends, ?_, ?_, generator_asks F T N C n A, fun m => ?_, fun x => ?_,
    Standard.few ⟨_, by omega, few⟩ (profile_forger F T N C n) (fun x => (b x).1) (generator_asks F T N C n A)⟩
  · rw [run_opening]; exact Strong.opening_asks _
  · rw [run_circular]; exact Strong.circular_asks _
  · rw [run_lock]; exact lock_asks _ m _
  · exact Law.calls_mono (calls_layer (k := 2) (profile_forger F T N C n) (by decide) (Proof.Solver.own_weaker
      (by rintro (_ | _) _ <;> rfl) few.2) (fun x => (b x).1) x) (by omega)
theorem lifted : Lifted := fun E F T N C n B q d h M caps' sends => by
  obtain ⟨-, -, -, -, -, ⟨-, -, arms⟩, -⟩ := Sign.profiles caps engine
  obtain ⟨lane, -⟩ := Lock.profiles Hops.tools
  have one := counted_central F T N C n sends
  have told := told_central F T N C n sends
  have two : Counted (Solver.tableless F T N C n) _ _ _ _ _ := Tamper.Solver.below one told core_stepped rfl
  have told2 : (Solver.tableless F T N C n).Own _ _ _ _ := own_messages core_stepped.1 core_sends told
  obtain ⟨three, told3⟩ := counted_fresh F T N C n sends
  have four := Tamper.Solver.below three told3 (Tamper.Strong.lock_stepped drawing).1 rfl
  have told4 := own_messages (Tamper.Strong.lock_stepped drawing).1.1 (Tamper.Strong.lock_stepped drawing).2 told3
  have a : Counted (Solver.opening F T N C n) _ _ _ _ _ := Tamper.Solver.below one told Strong.opening_stepped rfl
  have b : Counted (Solver.circular F T N C n) _ _ _ _ _ := Tamper.Solver.below one told Strong.circular_stepped rfl
  have g : Counted (Solver.generator F T N C n) _ _ _ _ _ := Tamper.Solver.below two told2 (Tamper.Strong.blocks_stepped drawing) rfl
  have e (m) : Counted (Solver.lock F T N C n m) _ _ _ _ _ := four.comp told4
    (fun x s hx => ⟨_, (lane _ m).1.host s x hx, fun k => (lane _ m).1.weigh _ x k hx⟩) rfl ((lane _ m).2.1 16 arms)
  have u : Counted (Solver.keyed F T N C n) (isOracle F T N) (fun _ => false) B.shadow 1 (11 * n + 2 ^ 15 * (M + 2)) :=
    ⟨⟨_, Pass.profile_comp (profile_front F T N n) (Strong.profile_toPrf F T N C), rfl⟩, Graupel.Release.Marks.own_budget
      (Strong.profile_toPrf F T N C) le_rfl (budget_toPrf F T N C M) ((pays_front F T N n (d := 1) (k := 0) (e := 1)).own (k := 0) sends
        (fun x hx => (if_neg hx).le) (by rintro (y | y); exacts [by cases u : isOracle F T N y <;> simp [byMark, u], le_rfl])
        (by omega)) (told_front F T N n sends)⟩
  have v : Counted (Solver.collision F T N C n) (isOracle F T N) (fun _ => false) B.shadow 1 (2 ^ 15 * (M + 2) + 11 * n) :=
    ⟨⟨_, Pass.profile_comp (profile_front F T N n) (profile_toCollision F T N C), rfl⟩, ((pays_front F T N n).comp
      (Tamper.Strong.Front.pays_raise (pays_toCollision F T N C (d := 1)) (u := byMark (isOracle F T N) 1 (2 ^ 15))
        (by rintro (((_ | _ | _ | _) | _) | _) <;> simp [byMark, Move.isOracle]))).own (k := 2 ^ 15) sends
        (fun x hx => (if_neg hx).le) (by rintro (_ | _) <;> exact le_rfl) (by omega)⟩
  have w : Counted (Solver.msis F T N C n) (isOracle F T N) (fun _ => false) B.shadow 1 (2 ^ 14 * (M + 2) + 11 * n) :=
    ⟨⟨_, Pass.profile_comp (Tamper.Strong.Front.profile_sifting n) (profile_toMsis F T N C n), rfl⟩, ((Tamper.Strong.Front.pays_sifting n (single F T N)).comp
      (Tamper.Strong.Front.pays_raise (pays_toMsis F T N C n (d := 1)) (u := byMark (isOracle F T N) 1 (2 ^ 14))
        (by rintro (((_ | _ | _ | _) | _) | _) <;> simp [byMark, Move.isOracle]))).own (k := 2 ^ 14) sends
        (fun x hx => (if_neg hx).le) (by rintro (_ | _) <;> exact le_rfl) (by omega)⟩
  have few := counted_forger F T N C n sends
  refine ⟨w.row caps' (by omega) (msis_asks F T N C n _), u.row caps' (by omega) fun _ => keyed_asks F T N C n sends,
    v.row caps' (by omega) fun _ => Graupel.Solver.calls_closed _, a.row caps' (by omega) ?_, b.row caps' (by omega) ?_,
    g.row caps' (by omega) fun _ => generator_asks F T N C n _, fun m => (e m).row caps' (by omega) ?_,
    few.row caps' (by omega) fun _ => _root_.Common.calls_none _, fun a k m => ?_,
    Standard.solved caps' ⟨_, by omega, few⟩ (profile_forger F T N C n) ⟨_, by omega, g⟩ (generator_asks F T N C n _)⟩
  · rw [run_opening F T N C n B.shadow]; exact fun _ => Strong.opening_asks _
  · rw [run_circular F T N C n B.shadow]; exact fun _ => Strong.circular_asks _
  · rw [run_lock F T N C n B.shadow]; exact fun _ => lock_asks _ m _
  · simpa only [one_mul] using Proof.Solver.parted _ _ _ _ _ _ _ _ _ _ _ _ B 1 q d h 2 1 k m a (profile_forger F T N C n) caps'
      (by decide)
set_option exponentiation.threshold 600 in
theorem fromStandard (a : Unforgeable) (b : QuantumUnforgeable) : FromStandard := fun x u => by
  have rise {y : Ladder.KeyOnly .rom → ℝ} (f : ∀ B, World.rom.nma65 true B ≤ y B) {E} (F : Primitives E) (T N C n) (A : Lister F T N)
      {k ε : ℝ} (k0 : 0 ≤ k) (e : 0 ≤ ε) : terms F T N C n A (bound k ε) ≤ replaced F T N C n x y A (bound k ε) ∧
        terms F T N C n A (quantumBound k ε) ≤ replaced F T N C n x y A (quantumBound k ε) := by
    rw [names, names]
    exact (Top.rises k0 e (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
      (sum_nonneg fun _ _ => abs_nonneg _)) ENNReal.toReal_nonneg (Top.generator_term u _ (generator_asks F T N C n A)) (f _)).imp
      (add_le_add_right · _) (add_le_add_right · _)
  have classical {y : Ladder.KeyOnly .rom → ℝ} (f : ∀ B, World.rom.nma65 true B ≤ y B) : UnforgeableWith x y :=
    fun E F T N C ε A qH M n tn most few e ok c => by
      have := a E F T N C ε A qH M n tn most few e ok c
      exact this.trans (rise f F T N C n A (calls_nonneg _ M) e).1
  refine ⟨fun _ v => ⟨classical (Top.key_term v), fun E F T N C ε B q d h M n tn most few e ok caps c => ?_⟩,
    fun passes pre S low high => classical fun B => Graupel.Ending.toStock B passes pre S low high⟩
  have := b E F T N C ε B q d h M n tn most few e ok caps c
  exact this.trans (rise (Top.key_term v) F T N C n B.shadow (add_nonneg (by positivity) (calls_nonneg _ M)) e).2
end Graupel.IdealKeygen.Strong
