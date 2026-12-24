import Graupel.Adaptive.Quantum.Proof.Strong.SolversBase
/-! # The strong forms under adaptive corruption: each reduction lifts to a quantum program, and standard problems serve -/
noncomputable section
namespace Graupel.Adaptive.Strong
open Classical Finset Common Common.Hop Common.Threshold Graupel.Falls Graupel.Proof Graupel.Adaptive.Strong.Count
open Common (Layer Sends onBelow)
open Graupel.Proof.Whole (sided byMark)
open Graupel.Proof.Solver (oracles Lifts)
open Graupel.Solver (Counted)
set_option exponentiation.threshold 600
namespace Solver
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) {α : Type}
  (P : Layer (Given E) (Moves F T N) α (Given E) (Moves F T N) (Forgery types)) (A : Threshold.Adversary (scheme F T N) α)
theorem run_central : (P.comp (Steady.Solver.central F T N)).run A = Steady.central F T N (P.run A) :=
  (composes ..).trans (Steady.Solver.run_central ..)
theorem run_tableless : (P.comp (Steady.Solver.tableless F T N)).run A = Signer.tableless (Steady.central F T N (P.run A)) :=
  (composes ..).trans (Steady.Solver.run_tableless ..)
theorem run_fresh : (P.comp (Steady.Solver.freshBlocks F T N)).run A = Signer.freshBlocks (Steady.central F T N (P.run A)) :=
  (composes ..).trans (Steady.Solver.run_fresh ..)
theorem run_collision : (collision F T N P).run A = (Falls.toCollision F T N).run (P.run A) := composes ..
theorem run_opening : (opening F T N P).run A = toOpening.run (Steady.central F T N (P.run A)) :=
  (composes ..).trans (congrArg _ (run_central F T N P A))
theorem run_circular : (circular F T N P).run A = toCircular.run (Steady.central F T N (P.run A)) :=
  (composes ..).trans (congrArg _ (run_central F T N P A))
theorem run_generator : (generator F T N P).run A = toBlocks.run (Signer.tableless (Steady.central F T N (P.run A))) :=
  (composes ..).trans (congrArg _ (run_tableless F T N P A))
theorem run_lock (m) : (lock F T N P m).run A = (Centre.reduction (Sign.setup caps engine) m).run
    (toLock.run (Signer.freshBlocks (Steady.central F T N (P.run A)))) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (run_fresh F T N P A))))
theorem run_forger : (forger F T N P).run A = (Release.Marks.toForger caps engine).run
    ((Signer.late caps engine).run (Signer.freshBlocks (Steady.central F T N (P.run A)))) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (run_fresh F T N P A))))
theorem generator_asks : Asks ((generator F T N P).run A ()) (2 ^ 64) := (congrFun (run_generator F T N P A) ()).symm ▸ blocks_asks _
section
attribute [local irreducible] Law.Calls Layer.run
theorem opening_sends : Sends (fun _ => false) ((opening F T N P).run A) 1 := by rw [run_opening]; exact fun _ => Count.opening_asks _
theorem circular_sends : Sends (fun _ => false) ((circular F T N P).run A) 1 := by rw [run_circular]; exact fun _ => Count.circular_asks _
theorem lock_sends (m) : Sends (fun _ => false) ((lock F T N P m).run A) (2 ^ 60 * 768 * 64) := by
  rw [run_lock]; exact fun _ => Signer.asks_centre _ m _
end
/-- The bound on the terms of the packed adversary lies below the bound with two terms replaced. -/
theorem rises {x y} (u : x ∈ generatorTerms) (v : y ∈ keyTerms) {D ε : ℝ} (D0 : 0 ≤ D) (e : 0 ≤ ε) :
    limit F T N (P.run A) D ε ≤ replaced F T N P x y A D ε := by
  have c := Real.rpow_nonneg zero_le_two (1.21 : ℝ)
  have g := Top.generator_term u _ (generator_asks F T N P A)
  have k := Top.key_term v ((forger F T N P).run A)
  unfold limit replaced machinery advForgery advCollision
  simp only [run_collision, run_opening, run_circular, run_lock]
  rw [← run_generator, ← run_forger]
  exact Steady.bound_rises D0 e (mul_nonneg c ENNReal.toReal_nonneg) (add_le_add (add_le_add le_rfl g) le_rfl)
    (mul_le_mul_of_nonneg_left k c)
variable {F T N P A} {k M : ℕ} (f : Front F T N P k)
include f
theorem profile_fresh : (P.comp (Steady.Solver.freshBlocks F T N)).Profile Move.isOracle Signer.Call.isOra (max · 2) :=
  Pass.profile_comp f.profile (Steady.Solver.profile_fresh F T N)
theorem profile_forger : (forger F T N P).Profile Move.isOracle (fun _ => true) (max · 2) :=
  profile_mono (Pass.profile_comp (Pass.profile_comp (profile_fresh f) (Signer.profile_late caps engine)) Count.profile_forger)
    fun k => by simp only [id]; omega
variable (sends : Sends Move.isOracle A M)
include sends
theorem owns_front (d g : ℕ) : Owns P Move.isOracle (sided (moves F T N d g) 1) A (0 + (g * M + d * k)) :=
  (f.pays d g 1).funded.owns sends fun _ hx => (if_neg hx).le
theorem counted_collision : Counted (collision F T N P) Move.isOracle (fun _ => false) A 1 (2 ^ 35 * (M + 1) + 2 * k) :=
  have p := Falls.pays_toCollision F T N
  have p' : Whole.Pays (Falls.toCollision F T N) (fun _ => 0) 1 (moves F T N 1 (2 ^ 14)) 3 0 := ⟨p.first, fun x s => by
    unfold moves byMark; split_ifs with hx
    exacts [Signer.profile_costs (Falls.profile_toCollision F T N) hx s, p.host x s], p.last⟩
  ⟨⟨_, Pass.profile_comp f.profile (Falls.profile_toCollision F T N), rfl⟩,
    ((owns_front f sends 1 (2 ^ 14)).comp p'.funded).own (by rintro (⟨⟨⟩⟩ | _); rfl) (by omega)⟩
theorem counted_tabling {Q : Type} {R : Q → Type} (rows) : Counted ((P.comp (Steady.Solver.central F T N)).comp (tabling (R := R) rows))
    Move.isOracle (fun _ => false) A 2 (2 ^ 35 * (M + 1) + 2 * k) :=
  let ⟨_, _, h⟩ := funded_central F T N 133
  ⟨⟨_, Pass.profile_comp (Pass.profile_comp f.profile (Steady.Solver.profile_central F T N))
      (pointed_profile (Signer.tabled_profile caps engine true rows)), rfl⟩,
    (((owns_front f sends 2 _).comp h).comp (pays_tabling rows).funded).own (by rintro (_ | _) <;> rfl) (by unfold perMove; omega)⟩
theorem counted_generator : Counted (generator F T N P) Move.isOracle (fun _ => false) A 2 (2 ^ 35 * (M + 1) + 2 * k) :=
  let ⟨_, _, h⟩ := funded_tableless F T N 133
  ⟨⟨_, Pass.profile_comp (Pass.profile_comp f.profile (Steady.Solver.profile_tableless F T N))
      (pointed_profile (Signer.blocks_profile caps engine true)), rfl⟩,
    (((owns_front f sends 2 _).comp h).comp pays_blocks.funded).own (by rintro (_ | _) <;> rfl) (by unfold perMove; omega)⟩
theorem owns_fresh (g : ℕ) : ∃ n ≤ perMove g * M + 2 * k + 12,
    Owns (P.comp (Steady.Solver.freshBlocks F T N)) Move.isOracle (sided (Signer.Call.rate 1 0 g) 1) A n :=
  let ⟨_, _, h⟩ := funded_fresh F T N g
  ⟨_, by omega, (owns_front f sends 2 _).comp h⟩
attribute [local irreducible] Steady.Solver.freshBlocks in
theorem counted_lock (m) : Counted (lock F T N P m) Move.isOracle (fun _ => false) A 2 (2 ^ 35 * (M + 1) + 2 * k) :=
  let ⟨_, l, u⟩ := owns_fresh f sends 144
  ⟨⟨_, Pass.profile_comp (Pass.profile_comp (profile_fresh f) Count.profile_lock) (Signer.profile_centre _ m), rfl⟩,
    (Pass.owns _ _ _ _ _ _ _ _ _ _ _ _ M sends).2.2 _ _ (by unfold perMove at l; omega) (Count.owns_lock m u)⟩
attribute [local irreducible] Steady.Solver.freshBlocks in
theorem counted_forger : Counted (forger F T N P) Move.isOracle (fun _ => true) A 2 (2 ^ 35 * (M + 1) + 2 * k) :=
  let ⟨_, l, u⟩ := owns_fresh f sends 67
  ⟨⟨_, profile_forger f, rfl⟩, (Pass.owns _ _ _ _ _ _ _ _ _ _ _ _ M sends).2.2 _ _ (by unfold perMove at l; omega) (Count.owns_forger u)⟩
theorem counted_opening : Counted (opening F T N P) Move.isOracle (fun _ => false) A 2 (2 ^ 35 * (M + 1) + 2 * k) := counted_tabling f sends _
theorem counted_circular : Counted (circular F T N P) Move.isOracle (fun _ => false) A 2 (2 ^ 35 * (M + 1) + 2 * k) := counted_tabling f sends _
omit sends
attribute [local irreducible] Law.Calls
theorem rows {B : Player F T N α} {q d h : ℕ} (caps' : B.Caps Move.isOracle 1 q d h) (sends : Sends Move.isOracle B.shadow M) :
    Rows F T N P B q d h (Steady.Solver.own M + 2 * k) := by
  have room : 2 ^ 35 * (M + 1) + 2 * k + 8 ≤ Steady.Solver.own M + 2 * k := by unfold Steady.Solver.own; omega
  have room' : 2 ^ 35 * (M + 1) + 2 * k ≤ Steady.Solver.own M + 2 * k := by omega
  refine ⟨(counted_collision f sends).row caps' room' fun _ => Graupel.Solver.calls_closed _,
    (counted_opening f sends).row caps' room' (opening_sends F T N P _), (counted_circular f sends).row caps' room' (circular_sends F T N P _),
    (counted_generator f sends).row caps' room' fun _ => generator_asks F T N P _,
    fun m => (counted_lock f sends m).row caps' room' (lock_sends F T N P _ m),
    (counted_forger f sends).row caps' room' fun _ => calls_none _, fun a n m => ?_,
    Standard.solved caps' ⟨_, room, counted_forger f sends⟩ (profile_forger f) ⟨_, room', counted_generator f sends⟩
      (generator_asks F T N P _)⟩
  simpa only [one_mul] using Proof.Solver.parted _ _ _ _ _ _ _ _ _ _ _ _ B 1 q d h 2 1 n m a (profile_forger f) caps' (by decide)
omit f
/-- The reduction to MSIS below a first layer that makes k oracle calls. -/
theorem msis_row {P : Layer (Given E) (Moves F T N) α (Given E) (Moves F T N) Many} (f : Front F T N P k) (n : ℕ) {B : Player F T N α}
    {q d h own : ℕ} (caps' : B.Caps Move.isOracle 1 q d h) (sends : Sends Move.isOracle B.shadow M)
    (room : 2 ^ 14 * M + k + 7 * n + 3 ≤ own) (a) : Lifts (P.comp (toMsis F T N n)) (fun _ => false) B a 1 q d (own + h) 0 := by
  have pr := Pass.profile_comp f.profile (profile_toMsis F T N n)
  have u : Counted (P.comp (toMsis F T N n)) Move.isOracle (fun _ => false) B.shadow 1 own :=
    ⟨⟨_, pr, rfl⟩, ((f.pays 1 (16384 * 1) 1).comp (pays_toMsis F T N n (w := fun _ => 0))).own (k := 16384 * 1) sends
      (fun x hx => (if_neg hx).le) (by rintro (_ | _) <;> exact le_rfl) (by omega)⟩
  simpa only [one_mul] using u.row caps' le_rfl (Pass.sends_layer pr (((f.pays 0 (16384 * 0) 0).comp
    (pays_toMsis F T N n (w := fun _ => 1))).own (k := 0) (n := 0) sends (fun x hx => (if_neg hx).le)
      (by rintro (_ | _) <;> exact le_rfl) (by omega))) a
end Solver
theorem lifted : Lifted := by
  refine ⟨fun _ F T N B _ q d h M _ _ _ _ _ c s n => ⟨?_, Solver.msis_row (k := 4 * n) ⟨fun _ _ _ => pays_sifting F T N n,
      profile_ending F T N⟩ n c s (by unfold Steady.Solver.own; omega)⟩,
    fun _ F T N B _ q d h M _ _ _ _ _ c s => ⟨Solver.rows (front_alone F T N) c s, Solver.msis_row (k := 0) ⟨fun _ _ _ => pays_both F T N,
      profile_ending F T N⟩ 2 c s (by unfold Steady.Solver.own; omega)⟩⟩
  exact (show 2 * (11 * n) = 22 * n by omega) ▸ Solver.rows (front_sorted F T N n) c s
theorem fromStandard_of (a : ByPoints) (b : ByHashes) : FromStandard := fun _ u _ v =>
  ⟨fun E F T N B ε q d h M t l l' e ok c s n short => (a E F T N B ε q d h M t l l' e ok c s n short).trans
      (add_le_add le_rfl (Solver.rises F T N _ _ u v (by unfold calls; positivity) e)),
    fun E F T N B ε q d h M t l l' e ok c s => (b E F T N B ε q d h M t l l' e ok c s).trans
      (add_le_add le_rfl (Solver.rises F T N _ _ u v (by unfold calls; positivity) e))⟩
end Graupel.Adaptive.Strong
