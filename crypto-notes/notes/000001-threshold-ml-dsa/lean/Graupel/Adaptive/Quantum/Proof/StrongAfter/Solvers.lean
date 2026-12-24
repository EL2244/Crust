import Graupel.Adaptive.Quantum.Proof.StrongAfter.SolversBase
/-! # The strong form after an altered dealer: each reduction lifts to a quantum program, and standard problems serve -/
noncomputable section
namespace Graupel.Adaptive.After.Strong
open Classical Finset Common Common.Hop Common.Threshold Graupel.Falls Graupel.Proof Graupel.Adaptive.After.Strong.Count
open Common (Layer Sends onBelow)
open Graupel.Adaptive.Strong.Count (perMove tabling)
open Graupel.Proof.Whole (sided byMark)
open Graupel.Solver (Counted)
set_option exponentiation.threshold 600
namespace Solver
variable {E : Evaluator} (F : Primitives E) (T N n : ℕ) (A : Given E → Prog (Call dealer F T N) (Reply dealer F T N) Many)
theorem run_central : ((sorted dealer F T N n).comp (Steady.Solver.central dealer F T N)).run A =
    Steady.central F T N ((sorted dealer F T N n).run A) := (composes ..).trans (Steady.Solver.run_central ..)
theorem run_tableless : ((sorted dealer F T N n).comp (Steady.Solver.tableless dealt F T N)).run A =
    tableless dealt (Steady.central F T N ((sorted dealer F T N n).run A)) := (composes ..).trans (Steady.Solver.run_tableless ..)
theorem run_fresh : ((sorted dealer F T N n).comp (Steady.Solver.freshBlocks dealt F T N)).run A =
    freshBlocks dealt (Steady.central F T N ((sorted dealer F T N n).run A)) := (composes ..).trans (Steady.Solver.run_fresh ..)
theorem run_msis : (msis F T N n).run A = (toMsis dealer F T N n).run ((sifting dealer F T N n).run A) := composes ..
theorem run_collision : (collision F T N n).run A = (toCollision dealer F T N).run ((sorted dealer F T N n).run A) := composes ..
theorem run_opening : (opening F T N n).run A = toOpening.run (Steady.central F T N ((sorted dealer F T N n).run A)) :=
  (composes ..).trans (congrArg _ (run_central F T N n A))
theorem run_circular : (circular F T N n).run A = toCircular.run (Steady.central F T N ((sorted dealer F T N n).run A)) :=
  (composes ..).trans (congrArg _ (run_central F T N n A))
theorem run_generator : (generator F T N n).run A =
    (toBlocks dealt).run (tableless dealt (Steady.central F T N ((sorted dealer F T N n).run A))) :=
  (composes ..).trans (congrArg _ (run_tableless F T N n A))
theorem run_lock (m) : (lock F T N n m).run A = (Centre.reduction (Sign.setup caps engine) m).run
    ((toLock dealt).run (freshBlocks dealt (Steady.central F T N ((sorted dealer F T N n).run A)))) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (run_fresh F T N n A))))
theorem run_forger : (forger F T N n).run A = (Tamper.Strong.toForger dealt.offset).run
    ((toStatic dealt).run (freshBlocks dealt (Steady.central F T N ((sorted dealer F T N n).run A)))) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (run_fresh F T N n A))))
theorem generator_asks : Asks ((generator F T N n).run A ()) (2 ^ 64) := (congrFun (run_generator F T N n A) ()).symm ▸ blocks_asks _ _
section
attribute [local irreducible] Law.Calls Layer.run
theorem opening_sends : Sends (fun _ => false) ((opening F T N n).run A) 1 := by rw [run_opening]; exact fun _ => Count.opening_asks _
theorem circular_sends : Sends (fun _ => false) ((circular F T N n).run A) 1 := by rw [run_circular]; exact fun _ => Count.circular_asks _
theorem lock_sends (m) : Sends (fun _ => false) ((lock F T N n m).run A) (2 ^ 60 * 768 * 64) := by
  rw [run_lock]; exact fun _ => Signer.asks_centre _ m _
end
attribute [local irreducible] Law.Calls Layer.run generator in
/-- The bound rises when the two terms are replaced. -/
theorem rises {x y} (u : x ∈ generatorTerms) (v : y ∈ keyTerms) {D ε : ℝ} (D0 : 0 ≤ D) (e : 0 ≤ ε) :
    limit F T N (advantage Graupel.generator) (World.rom.nma65 true) n A D ε ≤ limit F T N x y n A D ε := by
  have c := Real.rpow_nonneg zero_le_two (1.21 : ℝ)
  have g := Top.generator_term u _ (generator_asks F T N n A)
  have k := Top.key_term v ((forger F T N n).run A)
  have z : 0 ≤ World.rom.nma65 true ((forger F T N n).run A) := ENNReal.toReal_nonneg
  unfold limit
  generalize (generator F T N n).run A () = G at g ⊢
  generalize (forger F T N n).run A = K at k z ⊢
  exact add_le_add le_rfl (Adaptive.Steady.bound_rises D0 e (mul_nonneg c z) (add_le_add (add_le_add le_rfl g) le_rfl)
    (mul_le_mul_of_nonneg_left k c))
theorem profile_fresh : ((sorted dealer F T N n).comp (Steady.Solver.freshBlocks dealt F T N)).Profile (isOracle F T N)
    (onBelow Signer.Call.isOra) (max · 2) := Pass.profile_comp (profile_sorted dealer F T N n) (Steady.Solver.profile_fresh dealt F T N)
theorem profile_forger : (forger F T N n).Profile (isOracle F T N) (fun _ => true) (max · 2) :=
  profile_mono (Pass.profile_comp (Pass.profile_comp (profile_fresh F T N n) (Steady.Count.profile_toStatic dealt))
    (profile_toForger _)) fun k => by simp only [id]; omega
variable {A} {M : ℕ} (sends : Sends (isOracle F T N) A M)
include sends
theorem owns_sorted (d g : ℕ) : Owns (sorted dealer F T N n) (isOracle F T N) (sided (Count.calls dealer F T N d g) 1) A (0 + (g * M + d * (11 * n))) :=
  (pays_sorted dealer F T N n).funded.owns sends fun _ hx => (if_neg hx).le
theorem counted_collision : Counted (collision F T N n) (isOracle F T N) (fun _ => false) A 1 (2 ^ 35 * (M + 1) + 22 * n) :=
  ⟨⟨_, Pass.profile_comp (profile_sorted dealer F T N n) (Steady.Count.profile_toCollision dealer F T N), rfl⟩,
    ((owns_sorted F T N n sends 1 (2 ^ 14)).comp (pays_collision dealer F T N).funded).own (by rintro (⟨⟨⟩⟩ | _); rfl) (by omega)⟩
theorem counted_later {Q : Type} {R : Q → Type} (rows move) : Counted (((sorted dealer F T N n).comp (Steady.Solver.central dealer F T N)).comp
    (later (tabling (R := R) rows) move)) (isOracle F T N) (fun _ => false) A 2 (2 ^ 35 * (M + 1) + 22 * n) :=
  let ⟨_, _, h⟩ := funded_central dealer F T N 133
  ⟨⟨_, Pass.profile_comp (Pass.profile_comp (profile_sorted dealer F T N n) (Steady.Solver.profile_central dealer F T N))
      (Count.profile_later rows move), rfl⟩,
    (((owns_sorted F T N n sends 2 _).comp h).comp (Count.pays_later rows move).funded).own (by rintro (_ | _) <;> rfl)
      (by unfold perMove; omega)⟩
theorem counted_opening : Counted (opening F T N n) (isOracle F T N) (fun _ => false) A 2 (2 ^ 35 * (M + 1) + 22 * n) :=
  counted_later F T N n sends _ _
theorem counted_circular : Counted (circular F T N n) (isOracle F T N) (fun _ => false) A 2 (2 ^ 35 * (M + 1) + 22 * n) :=
  counted_later F T N n sends _ _
theorem counted_generator : Counted (generator F T N n) (isOracle F T N) (fun _ => false) A 2 (2 ^ 35 * (M + 1) + 22 * n) := by
  obtain ⟨_, _, h⟩ := funded_tableless F T N dealt 133
  have p := Pass.profile_comp (profile_sorted dealer F T N n) (Steady.Solver.profile_tableless dealt F T N)
  have o := (owns_sorted F T N n sends 2 _).comp h
  have p' := Count.profile_toBlocks dealt
  have o' := (Count.pays_toBlocks dealt).funded
  unfold generator
  generalize (sorted dealer F T N n).comp (Steady.Solver.tableless dealt F T N) = L at p o ⊢
  generalize toBlocks dealt = L' at p' o' ⊢
  exact ⟨⟨_, Pass.profile_comp p p', rfl⟩, (o.comp o').own (by rintro (_ | _) <;> rfl) (by unfold perMove; omega)⟩
theorem owns_fresh (g : ℕ) : ∃ k ≤ perMove g * M + 22 * n + 12, Owns ((sorted dealer F T N n).comp (Steady.Solver.freshBlocks dealt F T N))
    (isOracle F T N) (sided (Sum.elim (Signer.Call.rate 1 0 g) fun _ => g) 1) A k :=
  let ⟨_, _, h⟩ := funded_fresh F T N dealt g
  ⟨_, by omega, (owns_sorted F T N n sends 2 _).comp h⟩
attribute [local irreducible] Steady.Solver.freshBlocks in
theorem counted_lock (m) : Counted (lock F T N n m) (isOracle F T N) (fun _ => false) A 2 (2 ^ 35 * (M + 1) + 22 * n) :=
  let ⟨_, l, u⟩ := owns_fresh F T N n sends 144
  ⟨⟨_, Pass.profile_comp (Pass.profile_comp (profile_fresh F T N n) (Count.profile_toLock dealt)) (Signer.profile_centre _ m), rfl⟩,
    (Pass.owns _ _ _ _ _ _ _ _ _ _ _ _ M sends).2.2 _ _ (by unfold perMove at l; omega) (Count.owns_lock dealt m u)⟩
attribute [local irreducible] Steady.Solver.freshBlocks in
theorem counted_forger : Counted (forger F T N n) (isOracle F T N) (fun _ => true) A 2 (2 ^ 35 * (M + 1) + 22 * n) :=
  let ⟨_, l, u⟩ := owns_fresh F T N n sends 67
  ⟨⟨_, profile_forger F T N n, rfl⟩,
    (Pass.owns _ _ _ _ _ _ _ _ _ _ _ _ M sends).2.2 _ _ (by unfold perMove at l; omega) (Count.owns_forger dealt u)⟩
theorem counted_msis : Counted (msis F T N n) (isOracle F T N) (fun _ => false) A 1 (2 ^ 35 * (M + 1) + 22 * n) ∧
    Sends (fun _ => false) ((msis F T N n).run A) 0 :=
  have pr := Pass.profile_comp (profile_sifting dealer F T N n) (profile_toMsis dealer F T N n)
  ⟨⟨⟨_, pr, rfl⟩, ((pays_sifting dealer F T N (d := 1) (g := 16384 * 1) (e := 1) n).comp (pays_toMsis dealer F T N n (w := fun _ => 0))).own
      (k := 16384 * 1) sends (fun x hx => (if_neg hx).le) (by rintro (_ | _) <;> exact le_rfl) (by omega)⟩,
    Pass.sends_layer pr (((pays_sifting dealer F T N (d := 0) (g := 16384 * 0) (e := 0) n).comp (pays_toMsis dealer F T N n (w := fun _ => 1))).own
      (k := 0) (n := 0) sends (fun x hx => (if_neg hx).le) (by rintro (_ | _) <;> exact le_rfl) (by omega))⟩
end Solver
attribute [local irreducible] Law.Calls in
theorem lifted : Lifted := fun E F T N B q d h M n _ _ _ caps' sends => by
  have room : 2 ^ 35 * (M + 1) + 22 * n + 8 ≤ Adaptive.Steady.Solver.own M + 22 * n := by unfold Adaptive.Steady.Solver.own; omega
  have room' : 2 ^ 35 * (M + 1) + 22 * n ≤ Adaptive.Steady.Solver.own M + 22 * n := by omega
  refine ⟨(Solver.counted_msis F T N n sends).1.row caps' room' (Solver.counted_msis F T N n sends).2,
    (Solver.counted_collision F T N n sends).row caps' room' fun _ => Graupel.Solver.calls_closed _,
    (Solver.counted_opening F T N n sends).row caps' room' (Solver.opening_sends F T N n _),
    (Solver.counted_circular F T N n sends).row caps' room' (Solver.circular_sends F T N n _),
    (Solver.counted_generator F T N n sends).row caps' room' fun _ => Solver.generator_asks F T N n _,
    fun m => (Solver.counted_lock F T N n sends m).row caps' room' (Solver.lock_sends F T N n _ m),
    (Solver.counted_forger F T N n sends).row caps' room' fun _ => calls_none _, fun a k m => ?_,
    Standard.solved caps' ⟨_, room, Solver.counted_forger F T N n sends⟩ (Solver.profile_forger F T N n)
      ⟨_, room', Solver.counted_generator F T N n sends⟩ (Solver.generator_asks F T N n _)⟩
  simpa only [one_mul] using Proof.Solver.parted _ _ _ _ _ _ _ _ _ _ _ _ B 1 q d h 2 1 k m a (Solver.profile_forger F T N n) caps' (by decide)
attribute [local irreducible] Law.Calls Leaves limit forge in
theorem fromStandard_of (a : Altered) : FromStandard := fun _ u _ v E F T N B ε q d h M n t l l' e ok c s => by
  have D0 : (0 : ℝ) ≤ d * q + Adaptive.calls (q + (h + 11 * n)) M := by unfold Adaptive.calls; positivity
  obtain ⟨a1, a2, a3⟩ := a E F T N B ε q d h M n t l l' e ok c s
  exact ⟨a1.trans (Solver.rises F T N n _ u v D0 e), a2.trans (Solver.rises F T N n _ u v D0 e),
    a3.trans (Solver.rises F T N n _ u v D0 (by positivity))⟩
end Graupel.Adaptive.After.Strong
