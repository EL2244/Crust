import Graupel.Proof.Strong.Release.Main
import Graupel.Reshare.Strong.Proof.Front
import Graupel.Reshare.Strong.Proof.Num
open Common Common.Hop Graupel.Proof Graupel.Proof.Commit Graupel.Proof.Hops Graupel.Reductions
/-! # Graupel across resharing from a dealt key, the strong form by points: the hops joined -/
noncomputable section
namespace Graupel.Reshare.Strong.Dealt
open Classical Finset Function Common.Threshold Real
open Common (Game Gains Sends)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Actual (proved)
open Graupel.Proof.Sign (phi eCell)
open Graupel.Proof.Sign.Low (Gives Sound trueAsk)
open Graupel.Release.Marks (beside counted_beside mixed_beside)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) (B : Adversary F)
attribute [local irreducible] rings

/-! ## The terms for a packed list -/
def upper : ℝ := advantage openingLwe (Graupel.Release.Marks.toOpening.run (Release.central F C B) ()) +
  advantage Graupel.circular (Graupel.Release.Marks.toCircular.run (Release.central F C B) ())
set_option exponentiation.threshold 600 in
def lower : ℝ := (∑ m, advantage lockLwe ((Lock.reduction (Sign.setup caps engine) m).run
    ((Graupel.Release.Marks.toLock caps engine).run (Release.freshBlocks F C B)) ())) +
  advantage generator ((Graupel.Release.Marks.toBlocks caps engine).run (Release.tableless F C B) ())
def core : ℝ := 2 ^ (1.21 : ℝ) * World.rom.nma65 true ((Graupel.Release.Marks.toForger caps engine).run (Release.freshBlocks F C B))
theorem asks_blocks : Asks ((Graupel.Release.Marks.toBlocks caps engine).run (Release.tableless F C B) ()) (2 ^ 64) :=
  Graupel.Release.Marks.blocks_sends caps engine _ ()
theorem signs : beyond F C B ≤ 1 ∧ 0 ≤ outer F C B ∧ 0 ≤ upper F C B ∧ 0 ≤ lower F C B ∧ 0 ≤ core F C B :=
  ⟨ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one ..),
    add_nonneg (add_nonneg ENNReal.toReal_nonneg (le_max_left ..)) (sum_nonneg fun _ _ => abs_nonneg _), add_nonneg (abs_nonneg _) (abs_nonneg _),
    add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _), mul_nonneg (rpow_nonneg zero_le_two _) ENNReal.toReal_nonneg⟩
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 600 in
theorem sign_le {v : Gains} {M : ℕ} (p : Sign.Positive (atSign v M)) (b : (atSign v M).Bounds Sign.Call.isOra (Release.central F C B)) :
    (Graupel.Release.Marks.sign caps engine).chance (Release.central F C B) ≤ splitFactor * (upper F C B + proved.eK +
      (√(Sign.eb caps (atSign v M) + lower F C B + phi ^ caps.tries * (proved.CG * (proved.eγ + proved.Fρ * keyTestRate⁻¹ *
        (core F C B + beside v M)) ^ (1 - 1 / 450 : ℝ) + proved.est)) + Sign.xb caps (atSign v M)) ^ 2) := by
  have h := Graupel.Release.Marks.hops
  have P := Actual.premised caps _ _ _ _ ready
  have b1 := (Sign.through _).1 engine _ b
  have y := h.ending Filter.rate caps engine.toEngine (Release.freshBlocks F C B) _ rfl LastMessage.capped ((Sign.through _).2 _ b1)
  simp only [Gains.under, max_self, mul_zero, add_zero] at y
  have y' := y.trans (le_of_le_of_eq (add_le_add_left (LastMessage.unseen_fold ENNReal.toReal_nonneg
    (p _ _ _ _ (by unfold eCell; positivity)).2.1) _) (add_assoc ..))
  have low := Graupel.Release.Marks.core_le h P _ p.under b1 y'
  have e : Sign.xb caps ((atSign v M).under (max · 1) 0) = Sign.xb caps (atSign v M) ∧
      Sign.eb caps ((atSign v M).under (max · 1) 0) = Sign.eb caps (atSign v M) := by
    simp only [Sign.xb, Sign.eb, Gains.under, max_self, mul_zero, add_zero, and_self]
  rw [e.1, e.2] at low
  have d : lower F C B = _ := congrArg₂ (· + ·) (sum_congr rfl fun m _ => lock_eq (lock_asks _ m _)) (generator_eq (asks_blocks F C B))
  rw [d]
  exact (h.rows _ (Release.central F C B) P).trans (mul_le_mul_of_nonneg_left ((add_le_add_left low _).trans_eq (add_comm ..)) (sq_nonneg _))
set_option exponentiation.threshold 600 in
theorem le_gained (h : Hops) {ε v x e M} (fits : Fits C) (pos : 0 ≤ ε) (right : E.Correct ε) (gains : v.Bounds Move.isOracle B)
    (parts : Commit.Parts Move.isOracle B x e) (sends : Sends Move.isOracle B M) (signs : Sign.Positive v)
    (signs' : ∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n)
    (sound : ∀ v M i, Gives (trueAsk v i.1.rho M) (Sound v ⟨i.1.rho, M, high i.1.T⟩) ((toHanded (rosters E C) (links F C) caps _).run
      ((control (rosters E C) (links F C) caps _).run ((toWide F C).run B)) i)) :
    beyond F C B ≤ gained (outer F C B) ε (upper F C B) (lower F C B) (core F C B + beside v M) v x e M := by
  have r := ranged E L C ε fits pos right
  have lim := limits_pass E L kem F C .opened B fits v x e M gains parts sends signs signs'
  obtain ⟨g, s⟩ := Wide.through caps engine _ (rosters E C) (links F C) _ _ _ _ lim.gains lim.sends
  have w := (Up.Held.through caps (2 ^ 32) engine _ (rosters E C) Sign.Output _ _).2 _ (fun a _ _ => a) _ g s
  have sign := sign_le F C B (v := v) (M := M) (fun _ _ _ _ u => signs _ _ _ _ u)
    ((Graupel.Release.counts_toSign (rosters E C) caps (2 ^ 32) _).gains w.2 le_rfl w.1)
  have wide := Graupel.Release.Marks.wide_le Graupel.Release.Marks.hops (N := links F C) r.fits _ lim
    (Graupel.Release.Marks.handed_le Graupel.Release.Marks.hops r _ sound sign)
  have a := h.layered E L kem F C B fits
  have k := stores_le (F := F) C (caller F C B)
  have c := (Keys.derived E L kem F C (caller F C B)).2.2
  have d := Keys.tagged E L kem F C (caller F C B) _ (Release.tests F C _ B M sends :)
  have d' : Game.chance (named F C 1 Reshare.sound) (caller F C B) = (Release.staged F C (apart F) 1).chance B := (chance_comp ..).symm
  have f := Release.coins F C (apart F) B; have f' := h.novel E L kem F C B fits; have p := h.placed E L kem F C B fits
  have m := h.mus E L kem F C B fits v M gains sends; have z := h.sorted E L kem F C B fits; have i := h.mirrors E L kem F C B fits
  refine le_trans (b := outer F C B + chances M + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512) + 2 ^ (-1248 : ℝ) +
    (Graupel.Release.Marks.wide (rosters E C) (links F C) caps (2 ^ 32)).chance ((toWide F C).run B)) ?_ (add_le_add le_rfl wide)
  have join {s₀ s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ w o₁ o₂ o₃ t₁ t₂ t₃ t₄ y u : ℝ} (a : s₀ ≤ o₁ + t₁ + s₁) (k : s₁ ≤ o₂ + o₃ + s₂) (c : s₂ ≤ s₃)
      (d : s₃ ≤ s₄ + t₂) (f : s₄ ≤ s₅ + t₃) (f' : s₅ ≤ s₆ + t₄) (p : s₆ ≤ s₇) (m : s₇ ≤ s₈ + y) (z : s₈ ≤ s₉) (i : s₉ ≤ w + u) :
      s₀ ≤ o₁ + o₂ + o₃ + (t₁ + t₂ + t₃ + t₄) + y + u + w := by linarith
  exact join a k c d (d'.trans_le f) f' p m z i

/-! ## The solvers -/
variable (n : ℕ) (A : Lister F (Moves F))
theorem run_generator : (solvers F C n).generator.run A =
    (Graupel.Release.Marks.toBlocks caps engine).run (Release.tableless F C ((front F n).run A)) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (Release.Solver.run_tableless F C _)))
set_option exponentiation.threshold 600 in
theorem terms_eq (u f) : (solvers F C n).terms A (advantage generator) (World.rom.nma65 true) u f = let B := (front F n).run A
    World.rom.msis65 ((solvers F C n).msis.run A) + f u (upper F C B + lower F C B) (core F C B) := by
  have a : ((front F n).comp (Release.Solver.central F C)).run A = _ := (composes ..).trans (Release.Solver.run_central F C _)
  have b : ((front F n).comp (Release.Solver.freshBlocks F C)).run A = _ := (composes ..).trans (Release.Solver.run_fresh F C _)
  have o : (solvers F C n).opening.run A = _ := (composes ..).trans (congrArg _ a)
  have c : (solvers F C n).circular.run A = _ := (composes ..).trans (congrArg _ a)
  have l (m) : ((solvers F C n).lock m).run A = _ := (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ b)))
  have k : (solvers F C n).forger.run A = _ := (composes ..).trans (congrArg _ b)
  simp only [Solvers.terms, o, c, l, k, run_generator]
  exact congrArg (_ + f u · _) ((add_assoc ..).trans (congrArg _ (add_comm ..)))
theorem outer_eq : (solvers F C n).outer C A = outer F C ((front F n).run A) := by
  have s : (solvers F C n).stores.run A = caller F C ((front F n).run A) := composes ..
  have a : ((solvers F C n).capsules C).run A = _ := (composes ..).trans (congrArg _ s)
  have b (level) : ((solvers F C n).prf C level).run A = _ := (composes ..).trans (congrArg _ s)
  have c : (solvers F C n).collision.run A = _ := composes ..
  simp only [Solvers.outer, Solvers.links, a, b, c]
  rfl

/-! ## The claims -/
set_option exponentiation.threshold 600 in
theorem unforgeable_of (h : Hops) : Unforgeable := fun E L kem F C ε A qH M n fits pos right b => by
  have one := Front.single_dealt F
  have sends : Sends Move.isOracle A M := fun x => (b x).2.1
  have gains := Front.counted_front n one sends fun x => (b x).1
  obtain ⟨top, o, r, l, c⟩ := signs F C ((front F n).run A)
  intro S
  rw [terms_eq, outer_eq]
  exact (h.split E L kem F C n A fun x => (b x).2.2).trans (add_le_add_right (classical_fold top o pos r l rfl c (counted_beside _ M)
    (le_gained F C _ h fits pos right gains ((parted _ _ _ _ _).1 _ _ gains) (Front.sends_front n one sends) (counted_signs _).1
      (counted_signs _).2 (h.sounds E L kem F C n A))) _)
set_option exponentiation.threshold 600 in
theorem quantumUnforgeable_of (h : Hops) : QuantumUnforgeable := fun E L kem F C ε B q d k M n fits pos right b => by
  have one := Front.single_dealt F
  have sends : Sends Move.isOracle B.shadow M := fun x => (b.2 x).1
  obtain ⟨gains, parts⟩ := Front.mixed_front n one sends (Mixed.meets _ _ _ _ _ B q d k b.1).1 (Mixed.meets _ _ _ _ _ B q d k b.1).2
  obtain ⟨top, o, r, l, c⟩ := signs F C ((front F n).run B.shadow)
  intro S
  rw [terms_eq, outer_eq]
  exact (h.split E L kem F C n _ fun x => (b.2 x).2).trans (add_le_add_right (quantum_fold top o pos r l rfl c (mixed_beside q d _ M)
    (le_gained F C _ h fits pos right gains parts (Front.sends_front n one sends) (mixed_signs ..).1 (mixed_signs ..).2
      (h.sounds E L kem F C n _))) _)
theorem generator_asks : Asks ((solvers F C n).generator.run A ()) (2 ^ 64) := by rw [run_generator]; exact asks_blocks F C _
attribute [local irreducible] Solvers.terms solvers in
theorem fromStandard_of (h : Hops) : FromStandard := fun x u => by
  have classical {y : Ladder.KeyOnly .rom → ℝ} (f : ∀ B, World.rom.nma65 true B ≤ y B) : UnforgeableWith x y :=
    fun E L kem F C ε A qH M n fits e ok b => by
      have := unforgeable_of h E L kem F C ε A qH M n fits e ok b
      exact this.trans ((solvers F C n).rises A u f (generator_asks F C n A) (Top.calls_nonneg _ M) e _).1
  refine ⟨fun _ v => ⟨classical (Top.key_term v), fun E L kem F C ε B q d k M n fits e ok b => ?_⟩,
    fun passes pre S low high => classical fun B => Graupel.Ending.toStock B passes pre S low high⟩
  have := quantumUnforgeable_of h E L kem F C ε B q d k M n fits e ok b
  exact this.trans ((solvers F C n).rises _ u (Top.key_term v) (generator_asks F C n _)
    (add_nonneg (by positivity) (Top.calls_nonneg _ M)) e _).2
end Graupel.Reshare.Strong.Dealt
