import Graupel.Adaptive.Quantum.Proof.SolversBelow
import Graupel.Proof.StandardSolvers
import Graupel.Proof.StrongCorollaries
/-! # The composed layers give the named advantages, and each lifts to a quantum program -/
noncomputable section
namespace Graupel.Adaptive.Steady
open Classical Finset Common Common.Hop Common.Threshold Graupel.Falls Graupel.Proof
open Graupel.Proof.Whole (sided byMark)
open Graupel.Proof.Solver (oracles)
open Graupel.Solver (Counted)
set_option exponentiation.threshold 600
namespace Solver
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (rel : Bool) (A : Adversary F T N)
theorem run_central : (central F T N).run A = Steady.central F T N A := (composes ..).trans (congrArg _ (composes ..))
theorem run_tableless : (tableless F T N).run A = Signer.tableless (Steady.central F T N A) :=
  (composes ..).trans (congrArg _ (run_central F T N A))
theorem run_fresh : (freshBlocks F T N).run A = Signer.freshBlocks (Steady.central F T N A) :=
  (composes ..).trans (congrArg _ (run_tableless F T N A))
theorem run_opening : (opening F T N rel).run A = (Signer.toOpening rel).run (Steady.central F T N A) :=
  (composes ..).trans (congrArg _ (run_central F T N A))
theorem run_circular : (circular F T N rel).run A = (Signer.toCircular rel).run (Steady.central F T N A) :=
  (composes ..).trans (congrArg _ (run_central F T N A))
theorem run_generator : (generator F T N rel).run A = (Signer.toBlocks caps engine rel).run (Signer.tableless (Steady.central F T N A)) :=
  (composes ..).trans (congrArg _ (run_tableless F T N A))
theorem run_lock (m) : (lock F T N rel m).run A = (Centre.reduction (Sign.setup caps engine) m).run
    ((Signer.toLock caps engine rel).run (Signer.freshBlocks (Steady.central F T N A))) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (run_fresh F T N A))))
theorem run_forger : (forger F T N rel).run A =
    (Signer.toForger rel).run ((Signer.late caps engine).run (Signer.freshBlocks (Steady.central F T N A))) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (run_fresh F T N A))))
theorem named : Named := fun _ F T N rel A => by
  simp only [run_opening, run_circular, run_generator, run_lock, run_forger]
  exact ⟨rfl, rfl⟩

/-! ## Profiles -/
theorem profile_central : (central F T N).Profile Move.isOracle Signer.Call.isOra (max · 2) :=
  profile_mono (Pass.profile_comp (Pass.profile_comp (Falls.Steady.profile_front F T N) (Wide.Steady.profile_imitate F T N))
    (Sums.Steady.profile_toSign E T)) fun k => by simp only [id]; omega
theorem profile_tableless : (tableless F T N).Profile Move.isOracle Signer.Call.isOra (max · 2) :=
  profile_mono (Pass.profile_comp (profile_central F T N) (Signer.profile_core caps engine)) fun k => by omega
theorem profile_fresh : (freshBlocks F T N).Profile Move.isOracle Signer.Call.isOra (max · 2) :=
  profile_mono (Pass.profile_comp (profile_tableless F T N) (Signer.profile_inner caps)) fun k => by omega
theorem profile_forger : (forger F T N rel).Profile Move.isOracle (fun _ => true) (max · 2) :=
  profile_mono (Pass.profile_comp (Pass.profile_comp (profile_fresh F T N) (Signer.profile_late caps engine)) (Signer.profile_forger rel))
    fun k => by simp only [id]; omega

/-! ## Own calls, where an oracle call below weighs 1, a string nothing, another message g and a private call e -/
/-- The weight of the own calls above the ideal signer. -/
def above (g e M : ℕ) : ℕ := 12 + 16384 * M * 2 + 967866 * M * (142 + 3 * g + 17665 * e)
variable {A} {M : ℕ} (sends : Sends Move.isOracle A M) (g : ℕ) {e : ℕ} (l : e ≤ 1)
include sends l
theorem owns_central : ∃ n ≤ above g e M, Owns (central F T N) Move.isOracle (sided (Signer.Call.rate 1 0 g) e) A n :=
  ⟨_, by unfold above; omega, ((Falls.Steady.owns_front F T N 2 (142 + 3 * g + 17665 * e) e
    (w := Wide.Steady.rate 1 e (35 * 1 + g + 128 * 0) e) (fun x => by unfold Wide.Steady.rate byMark; split_ifs <;> omega) sends).comp
    (Wide.Steady.funded_imitate F T N)).comp (Sums.Steady.funded_toSign E T 1 0 g e)⟩
theorem owns_tableless : ∃ n ≤ above g e M, Owns (tableless F T N) Move.isOracle (sided (Signer.Call.rate 1 0 g) e) A n :=
  let ⟨_, a, b⟩ := owns_central F T N sends g l
  ⟨_, by omega, b.comp (Signer.pays_core caps engine 1 0 g e l).funded⟩
theorem owns_fresh : ∃ n ≤ above g e M, Owns (freshBlocks F T N) Move.isOracle (sided (Signer.Call.rate 1 0 g) e) A n :=
  let ⟨_, a, b⟩ := owns_tableless F T N sends g l
  ⟨_, by omega, b.comp (Signer.pays_inner caps 1 0 g e l).funded⟩
theorem owns_forger : ∃ n ≤ above 35 e M + 68, Owns (forger F T N rel) Move.isOracle (sided (byMark (fun _ => true) 1 0) e) A n :=
  let ⟨_, a, b⟩ := owns_fresh F T N sends (34 + 1) l
  let ⟨_, c⟩ := Signer.funded_forger rel l
  ⟨_, by have : _ ≤ above 35 e M := a; omega, (b.comp (Signer.pays_late caps engine 1 0 34 e).funded).comp c⟩
omit l
theorem counted_forger : Counted (forger F T N rel) Move.isOracle (fun _ => true) A 2 (2 ^ 35 * (M + 1)) :=
  let ⟨_, a, b⟩ := owns_forger F T N rel sends le_rfl
  ⟨⟨_, profile_forger F T N rel, rfl⟩, b.own (by rintro (_ | _) <;> rfl) (by unfold above at a; omega)⟩
theorem counted_generator : Counted (generator F T N rel) Move.isOracle (fun _ => false) A 2 (2 ^ 35 * (M + 1)) :=
  let ⟨_, a, b⟩ := owns_tableless F T N sends 133 le_rfl
  ⟨⟨_, Pass.profile_comp (profile_tableless F T N) (Signer.blocks_profile caps engine rel), rfl⟩,
    (b.comp (Signer.pays_blocks caps engine rel).funded).own (by rintro (_ | _) <;> rfl) (by unfold above at a; omega)⟩
theorem counted_tabled {Q : Type} {R : Q → Type} (rows) : Counted ((central F T N).comp (Signer.tabled caps engine rel (R := R) rows))
    Move.isOracle (fun _ => false) A 2 (2 ^ 35 * (M + 1)) :=
  let ⟨_, a, b⟩ := owns_central F T N sends 133 le_rfl
  ⟨⟨_, Pass.profile_comp (profile_central F T N) (Signer.tabled_profile caps engine rel rows), rfl⟩,
    (b.comp (Signer.pays_tabled caps engine rel rows).funded).own (by rintro (_ | _) <;> rfl) (by unfold above at a; omega)⟩
theorem counted_lock (m) : Counted (lock F T N rel m) Move.isOracle (fun _ => false) A 2 (2 ^ 35 * (M + 1)) :=
  let ⟨_, a, b⟩ := owns_fresh F T N sends 144 le_rfl
  let ⟨_, c⟩ := Signer.funded_centre caps engine m
  ⟨⟨_, Pass.profile_comp (Pass.profile_comp (profile_fresh F T N) (Signer.profile_lock caps engine rel)) (Signer.profile_centre _ m), rfl⟩,
    ((b.comp (Signer.pays_lock caps engine rel).funded).comp c).own (by rintro (_ | _) <;> rfl) (by unfold above at a; omega)⟩
theorem counted_collision : Counted (Falls.toCollision F T N) Move.isOracle (fun _ => false) A 1 (3 + (2 ^ 14 * M + 0)) :=
  ⟨⟨_, Falls.profile_toCollision F T N, rfl⟩,
    ((Falls.pays_toCollision F T N).funded.owns sends fun _ _ => le_rfl).own (by rintro (⟨⟨⟩⟩ | _); rfl) le_rfl⟩
theorem hashes_forger : (forger F T N rel).Own Move.isOracle (onBelow fun _ => true) A (2 ^ 28 * (M + 1)) :=
  let ⟨_, a, b⟩ := owns_forger F T N rel sends (Nat.zero_le 1)
  b.own (by rintro (_ | _) <;> rfl) (by unfold above at a; omega)
omit sends
attribute [local irreducible] Law.Calls
theorem lifted : Lifted := fun E F T N B _ q d h M _ _ _ _ _ caps' sends rel => by
  have blocks : Asks ((generator F T N rel).run B.shadow ()) (2 ^ 64) := by
    rw [run_generator F T N rel B.shadow]; exact Signer.asks_blocks rel _
  have room : 2 ^ 35 * (M + 1) + 8 ≤ own M := by unfold own; omega
  have room' : 2 ^ 35 * (M + 1) ≤ own M := by omega
  refine ⟨(counted_collision F T N sends).row caps' (by omega) fun _ => Graupel.Solver.calls_closed _,
    (counted_tabled F T N rel sends _).row caps' room' ?_, (counted_tabled F T N rel sends _).row caps' room' ?_,
    (counted_generator F T N rel sends).row caps' room' fun _ => blocks, fun m => (counted_lock F T N rel sends m).row caps' room' ?_,
    (counted_forger F T N rel sends).row caps' room' fun _ => calls_none _, fun a n m => ?_,
    (Pass.owns _ _ _ _ _ _ _ _ _ _ _ _ M sends).2.2 _ _ (by omega) (hashes_forger F T N rel sends),
    Standard.solved caps' ⟨_, room, counted_forger F T N rel sends⟩ (profile_forger F T N rel)
      ⟨_, room', counted_generator F T N rel sends⟩ blocks⟩
  · exact (run_opening F T N rel B.shadow).symm ▸ fun _ => Signer.opening_asks rel _
  · exact (run_circular F T N rel B.shadow).symm ▸ fun _ => Signer.circular_asks rel _
  · rw [run_lock F T N rel B.shadow]; exact fun _ => Signer.asks_lock rel _ m
  · simpa only [one_mul] using Proof.Solver.parted _ _ _ _ _ _ _ _ _ _ _ _ B 1 q d h 2 1 n m a (profile_forger F T N rel) caps' (by decide)
end Solver

/-! ## Standard problems in the bounds -/
theorem bound_rises {D ε o m m' c c' : ℝ} (D0 : 0 ≤ D) (e : 0 ≤ ε) (c0 : 0 ≤ c) (lm : m ≤ m') (lc : c ≤ c') :
    bound D ε o m c ≤ bound D ε o m' c' := by
  obtain ⟨r0, r⟩ := Graupel.Sizes.rejection_mono c0 lc
  simp only [bound]; gcongr
theorem fromStandard_of (a : QuantumUnforgeable) (b : QuantumUnforgeableAtLastMessage) (c : QuantumUnforgeableAtRelease) :
    FromStandard := fun x u y v E F T N B ε q d h M t tn n e ok caps' sends => by
  beta_reduce
  intro A limit
  have rises (rel : Bool) : Steady.limit F T N A rel ε q d h M ≤ limit rel := by
    obtain ⟨m, k⟩ := Solver.named E F T N rel A
    have asks : Asks ((Solver.generator F T N rel).run A ()) (2 ^ 64) := by
      rw [Solver.run_generator]; exact Signer.asks_blocks rel _
    have c : (0 : ℝ) ≤ if rel then 2 ^ (1.21 : ℝ) else 1 := by split_ifs <;> positivity
    unfold Steady.limit
    rw [m, k]
    exact bound_rises (by unfold calls; positivity) e
      (mul_nonneg c ENNReal.toReal_nonneg) (add_le_add (add_le_add le_rfl (Top.generator_term u _ asks)) le_rfl)
      (mul_le_mul_of_nonneg_left (Top.key_term v _) c)
  exact ⟨(a E F T N B ε q d h M t tn n e ok caps' sends).trans (rises false),
    (b E F T N B ε q d h M t tn n e ok caps' sends).trans (rises true), (c E F T N B ε q d h M t tn n e ok caps' sends).trans (rises true)⟩
end Graupel.Adaptive.Steady
