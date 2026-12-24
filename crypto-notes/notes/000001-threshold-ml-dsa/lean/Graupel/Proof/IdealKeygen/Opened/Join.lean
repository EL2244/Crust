import Graupel.Proof.IdealKeygen.Opened.LowJoin
import Graupel.Proof.IdealKeygen.Opened.Middle
import Graupel.Proof.IdealKeygen.Opened.Mirrors
import Graupel.Proof.IdealKeygen.Opened.Rows
import Graupel.Proof.IdealKeygen.Opened.Solvers
import Graupel.Proof.IdealKeygen.Ranged
import Graupel.Proof.Tamper.Join
open Common Common.Hop Graupel.Proof Graupel.Proof.Commit Graupel.Proof.Hops
/-! # Graupel after the ideal key generation, first online round: the parts joined -/
noncomputable section
namespace Graupel.IdealKeygen.Opened
open Classical Finset Function Common.Threshold Real
open Common (Game Gains Sends Layer)
open Graupel.Proof.Up (tests xa ea)
open Graupel.Proof.Actual (proved)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Sign (phi eb xb eCell eTau eName eSmooth eApart gap six phi_nonneg Positive)
open Graupel.Tamper (ora)
variable {v : Gains}
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N)
/-- The terms on the table, and those on the lock and the generator. -/
def onTable : ℝ := advantage openingLwe (toOpening.run (central F T N C A) ()) + advantage circular (toCircular.run (central F T N C A) ())
set_option exponentiation.threshold 600 in
def offTable : ℝ := ∑ m, advantage lockLwe ((Lock.reduction (Sign.setup caps engine) m).run (toLock.run (freshBlocks F T N C A)) ()) +
  advantage generator (toBlocks.run (tableless F T N C A) ())
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 600 in
theorem sign_le {M : ℕ} (p : Positive (atSign v M)) (b : (atSign v M).Bounds (onBelow ora) (central F T N C A)) :
    Game.chance sign (central F T N C A) ≤ splitFactor * (onTable F T N C A + proved.eK + (√(eb caps (atSign v M) + offTable F T N C A +
      phi ^ caps.tries * (proved.CG * (proved.eγ + proved.Fρ * keyTestRate⁻¹ * (core F T N C A + looping v M)) ^ (1 - 1 / 450 : ℝ) +
        proved.est)) + xb caps (atSign v M)) ^ 2) := by
  have c := lower (tableless F T N C A) _ p.under (through_core b) (hinted_tableless F T N C A)
  have e : xb caps ((atSign v M).under (max · 1) 0) = xb caps (atSign v M) ∧
      eb caps ((atSign v M).under (max · 1) 0) = eb caps (atSign v M) := by
    simp only [xb, eb, Gains.under, max_self, mul_zero, add_zero, and_self]
  rw [e.1, e.2] at c
  simp only [Gains.under, max_self, mul_zero, add_zero] at c
  have k := (Actual.premised caps _ _ _ _ ready).signs.2.2.2.2
  have one : 1 ≤ splitFactor := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  refine ((rows _).trans ((add_le_add_left c _).trans_eq (add_comm ..))).trans (le_trans ?_ (le_mul_of_one_le_left ?_ one))
  · exact add_le_add_left (le_add_of_nonneg_right k) _
  · exact add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) k) (sq_nonneg _)
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 600 in
theorem random_gained {ε x e M} (tn : T ≤ N) (most : N ≤ 128) (few : #C < T) (pos : 0 ≤ ε) (right : Correct E ε)
    (gains : v.Bounds (isOracle F T N) A) (parts : Commit.Parts (isOracle F T N) A x e) (sends : Sends (isOracle F T N) A M)
    (signs : Positive v) (signs' : ∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n) :
    (prf F false).chance (fun _ => (toPrf F T N C).run A ()) ≤ OneMore.gained N (collision F ((toCollision F T N C).run A ())) ε (onTable F T N C A) (offTable F T N C A) (core F T N C A + looping v M) v x e M := by
  have μ (S : Commit.Setup) : 0 ≤ Commit.eSeed S := by unfold Commit.eSeed; positivity
  have e0 : 0 ≤ ε + 2 ^ (-194 : ℝ) := add_nonneg pos (by positivity)
  have e1 : 0 ≤ (2 : ℝ) ^ (-1248 : ℝ) := by positivity
  have pass {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o o' c w m B K n x e}
      (k : Up.Counts L o o' c w m) (s : Sends o B K) (l : w * (K + 2) ≤ n) (u : Commit.Parts o B x e) :=
    (parted _ _ _ _ _).2.2 _ _ _ _ _ _ _ B _ x e k.some k.profile (k.own s l) u
  have k₁ := counts_toWide F T N C; have k₂ := counts_control F T N C; have k₃ := counts_toHanded F T N C
  have k₄ := counts_toHeld E T N C; have k₅ := counts_shares F T N C; have k₇ := counts_toSign E T N C
  have s₁ : Sends (onBelow (onBelow Wide.Call.isOra)) ((toWide F T N C).run A) (sentWide M) := fun i => Law.calls_mono (k₁.sent sends i) (by unfold sentWide; omega)
  have g₁ := k₁.gains (n := ownWide M) sends (by unfold ownWide; omega) gains
  have s₂ := k₂.sent s₁; have g₂ := k₂.gains s₁ le_rfl g₁
  have s₃ : Sends (onBelow (onBelow Up.Held.Ask.isOra)) ((toHanded F T N C).run ((control F T N C).run ((toWide F T N C).run A))) (tests (sentWide M)) := fun i => Law.calls_mono (k₃.sent s₂ i) (one_mul _).le
  have s₄ : Sends (onBelow (onBelow Up.Held.Call.isOra)) ((toHeld E T N C).run ((toHanded F T N C).run ((control F T N C).run ((toWide F T N C).run A)))) (tests (sentWide M) + 2) := fun i => Law.calls_mono (k₄.sent s₃ i) (one_mul _).le
  have sign := sign_le F T N C A (v := v) (M := M) (fun _ _ _ _ u => signs _ _ _ _ u)
    (k₇.gains s₄ le_rfl (k₄.gains s₃ le_rfl (k₃.gains s₂ le_rfl g₂)))
  have below := middle E F T N C A tn most few _ _ e0 (ranged E T N C ε pos right) sign
  have room : 6 * (128 * (sentWide M + 2) + 2) ≤ Up.own (sentWide M) - 32 * (sentWide M + 2) := by unfold Up.own; omega
  have k : tests (sentWide M) + 1 * (Up.own (sentWide M) - 32 * (sentWide M + 2)) + 1 * (32 * (sentWide M + 2)) =
    tests (sentWide M) + Up.own (sentWide M) := by unfold Up.own; omega
  have near := Commit.bound (Up.seals caps engine.toEngine) _ (tests (sentWide M)) _ _ _ (Up.calls_narrow (fun y hy => by
      cases y <;> first | rfl | cases hy) (Law.calls_mono (k₅.sent s₂ ()) (one_mul _).le))
    (k₅.gains s₂ room g₂) (pass k₅ s₂ room (pass k₂ s₁ le_rfl (pass k₁ (n := ownWide M) sends (by unfold ownWide; omega) parts)))
    (signs _ _ 0 _ (μ _)).2.2.2 (signs' _ _).1 (signs' _ _).2
  simp only [Gains.under, id_eq, k] at near
  have fold {a l b x e : ℝ} (near : Common.Near a l x e) (below : l ≤ b) (a0 : 0 ≤ a) : a ≤ (√(b + e) + x) ^ 2 :=
    chains.2.2.2 _ _ _ _ a0 (chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left below _) le_rfl near)
  have wide := fold near below (Sign.chance_nonneg ..)
  have a := upper E F T N C A tn most few _ M gains sends
  refine le_trans ?_ (add_le_add_right wide _)
  linarith
theorem le_gained {ε x e M} (tn : T ≤ N) (most : N ≤ 128) (few : #C < T) (pos : 0 ≤ ε) (right : Correct E ε)
    (gains : v.Bounds (isOracle F T N) A) (parts : Commit.Parts (isOracle F T N) A x e) (sends : Sends (isOracle F T N) A M)
    (signs : Positive v) (signs' : ∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n) : forge F T N C A ≤ OneMore.gained N
      (outer F T N C A) ε (onTable F T N C A) (offTable F T N C A) (core F T N C A + looping v M) v x e M := by
  have a := random_gained F T N C A tn most few pos right gains parts sends signs signs'
  have b := real E F T N C A
  have c : (prf F true).chance (fun _ => (toPrf F T N C).run A ()) ≤
      (prf F false).chance (fun _ => (toPrf F T N C).run A ()) + advantage (prf F) ((toPrf F T N C).run A ()) :=
    sub_le_iff_le_add'.1 (le_abs_self _)
  unfold OneMore.gained at a ⊢
  unfold outer
  linarith
theorem signs : 0 ≤ outer F T N C A ∧ 0 ≤ onTable F T N C A ∧ 0 ≤ offTable F T N C A ∧
    machinery F T N C A = onTable F T N C A + offTable F T N C A ∧ 0 ≤ core F T N C A ∧ forge F T N C A ≤ 1 :=
  ⟨add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg, add_nonneg (abs_nonneg _) (abs_nonneg _),
    add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _), by unfold machinery onTable offTable; ring,
    ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one ..)⟩
omit F T N C A in
set_option exponentiation.threshold 600 in
theorem unforgeable : Unforgeable := fun E F T N C ε A qH M tn most few pos right b => by
  have gains : (Gains.counted qH).Bounds (isOracle F T N) A := (Hop.Pass.meets _ _ _ _ _).1 A qH fun x => (b x).1
  have main := le_gained F T N C A tn most few pos right gains ((Commit.parted _ _ _ _ _).1 A _ gains)
    (fun x => (b x).2) (fun _ _ _ _ _ => by simp only [Gains.counted]; refine ⟨le_rfl, ?_, le_rfl, ?_⟩ <;> positivity)
    fun k n => ⟨le_rfl, by
      have := pairs_nonneg (k * qH + n); push_cast at this; simp only [Gains.counted]; positivity⟩
  obtain ⟨o, r, l, s, c, one⟩ := signs F T N C A
  exact OneMore.classical_fold one o most pos r l s c (fun top => ⟨looping_nonneg _ M, (counted_looping qH M top).trans (by norm_num)⟩) main
omit F T N C A in
set_option exponentiation.threshold 600 in
theorem quantumUnforgeable : QuantumUnforgeable := fun E F T N C ε B q d k M tn most few pos right cap b => by
  intro A
  have main := le_gained F T N C A tn most few pos right (Mixed.meets _ _ _ _ _ B q d k cap).1
    (Mixed.meets _ _ _ _ _ B q d k cap).2 b
    (fun _ _ _ _ _ => by simp only [Mixed.mixed, Gains.quantum]; refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity)
    fun _ _ => ⟨by unfold Mixed.part Mixed.factor; positivity, le_rfl⟩
  obtain ⟨o, r, l, s, c, one⟩ := signs F T N C A
  exact OneMore.quantum_fold one o most pos r l s c (fun top => ⟨looping_nonneg _ M, (mixed_looping q d k M top).trans (by norm_num)⟩) main
omit F T N C A in
set_option exponentiation.threshold 600 in
theorem random (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : Adversary F T N) (qH M : ℕ) (tn : T ≤ N)
    (most : N ≤ 128) (few : #C < T) (pos : 0 ≤ ε) (right : Correct E ε)
    (b : ∀ x, Law.Calls (isOracle F T N) (A x) qH ∧ Law.Calls (!isOracle F T N ·) (A x) M) : (prf F false).chance (fun _ => (toPrf F T N C).run A ()) ≤
      bound (calls qH M) ε (collision F ((toCollision F T N C).run A ())) (machinery F T N C A) (core F T N C A) := by
  have gains : (Gains.counted qH).Bounds (isOracle F T N) A := (Hop.Pass.meets _ _ _ _ _).1 A qH fun x => (b x).1
  have main := random_gained F T N C A tn most few pos right gains ((Commit.parted _ _ _ _ _).1 A _ gains)
    (fun x => (b x).2) (fun _ _ _ _ _ => by simp only [Gains.counted]; refine ⟨le_rfl, ?_, le_rfl, ?_⟩ <;> positivity)
    fun k n => ⟨le_rfl, by
      have := pairs_nonneg (k * qH + n); push_cast at this; simp only [Gains.counted]; positivity⟩
  obtain ⟨-, r, l, s, c, -⟩ := signs F T N C A
  exact OneMore.classical_fold (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _))
    ENNReal.toReal_nonneg most pos r l s c (fun top => ⟨looping_nonneg _ M, (counted_looping qH M top).trans (by norm_num)⟩) main
omit F T N C A in
set_option exponentiation.threshold 600 in
theorem quantumRandom (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
    (B : Quantum.Attacker (Given E) (Call F T N) (Reply F T N) (Forgery types)) (q d k M : ℕ) (tn : T ≤ N) (most : N ≤ 128) (few : #C < T)
    (pos : 0 ≤ ε) (right : Correct E ε) (cap : B.Caps (isOracle F T N) 1 q d k) (b : ∀ x, Law.Calls (!isOracle F T N ·) (B.shadow x) M) :
    let A : Adversary F T N := B.shadow
    (prf F false).chance (fun _ => (toPrf F T N C).run A ()) ≤ quantumBound (d * q + calls (q + k) M) ε
      (collision F ((toCollision F T N C).run A ())) (machinery F T N C A) (core F T N C A) := by
  intro A
  have main := random_gained F T N C A tn most few pos right (Mixed.meets _ _ _ _ _ B q d k cap).1
    (Mixed.meets _ _ _ _ _ B q d k cap).2 b
    (fun _ _ _ _ _ => by simp only [Mixed.mixed, Gains.quantum]; refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity)
    fun _ _ => ⟨by unfold Mixed.part Mixed.factor; positivity, le_rfl⟩
  obtain ⟨-, r, l, s, c, -⟩ := signs F T N C A
  exact OneMore.quantum_fold (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _))
    ENNReal.toReal_nonneg most pos r l s c (fun top => ⟨looping_nonneg _ M, (mixed_looping q d k M top).trans (by norm_num)⟩) main
end Graupel.IdealKeygen.Opened
