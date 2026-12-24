import Graupel.Proof.IdealKeygen.LowJoin
import Graupel.Proof.IdealKeygen.Resharing.Counts
import Graupel.Proof.IdealKeygen.Resharing.Middle
import Graupel.Proof.IdealKeygen.Rows
import Graupel.Proof.Resharing.Release.Join
open Common Common.Hop Graupel.Proof Graupel.Proof.Commit Graupel.Proof.Hops
/-! # Graupel across resharing after the ideal key generation: the hops joined -/
noncomputable section
namespace Graupel.Reshare.AfterKeygen
open Classical Finset Function Common.Threshold Real
open Common (Game Gains Sends Layer)
open Graupel.Proof.Up (xa ea)
open Graupel.Proof.Actual (proved)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Sign (phi eb xb Positive)
open Graupel.Tamper (ora)
open Graupel.Tamper.Release (Opens)
open Graupel.IdealKeygen (Correct)
variable {v : Gains} {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) (A : Adversary F)
attribute [local irreducible] rings
/-- The terms on the table, and those on the lock and the generator. -/
def onTable : ℝ := advantage IdealKeygen.openingLwe (IdealKeygen.toOpening.run (central F C A) ()) +
  advantage IdealKeygen.circular (IdealKeygen.toCircular.run (central F C A) ())
def offTable : ℝ := IdealKeygen.lowTerms (tableless F C A)
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 600 in
theorem sign_le {M : ℕ} (p : Positive (atSign v M)) (b : (atSign v M).Bounds (onBelow ora) (central F C A)) :
    Game.chance IdealKeygen.sign (central F C A) ≤ splitFactor * (onTable F C A + proved.eK + (√(eb caps (atSign v M) + offTable F C A +
      phi ^ caps.tries * (proved.CG * (proved.eγ + proved.Fρ * keyTestRate⁻¹ * (core F C A + LastMessage.beside v M)) ^ (1 - 1 / 450 : ℝ) +
        proved.est)) + xb caps (atSign v M)) ^ 2) := by
  have c := IdealKeygen.free_le (tableless F C A) p.under (IdealKeygen.through_core b) (hinted_tableless F C A)
  have e : xb caps ((atSign v M).under (max · 1) 0) = xb caps (atSign v M) ∧
      eb caps ((atSign v M).under (max · 1) 0) = eb caps (atSign v M) := by
    simp only [xb, eb, Gains.under, max_self, mul_zero, add_zero, and_self]
  rw [e.1, e.2] at c
  simp only [Gains.under, max_self, mul_zero, add_zero] at c
  have k := (Actual.premised caps _ _ _ _ ready).signs.2.2.2.2
  have one : 1 ≤ splitFactor := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  refine ((IdealKeygen.rows _).trans ((add_le_add_left c _).trans_eq (add_comm ..))).trans (le_trans ?_ (le_mul_of_one_le_left ?_ one))
  · exact add_le_add_left (le_add_of_nonneg_right k) _
  · exact add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) k) (sq_nonneg _)
/-- The hops down to ideal links. -/
theorem linked_le (h : Hops) (fits : Fits C) : forge F C Opens A ≤ outer F C A + 1 / 2 ^ 321 + ideal F C A := by
  have a := h.layered E L kem F C A fits
  obtain ⟨l, l'⟩ := Keys.lasting E L kem F C (caller F C A)
  obtain ⟨b, b'⟩ := Keys.capsules E L kem F C (caller F C A)
  obtain ⟨c, c', -⟩ := Keys.derived E L kem F C (caller F C A)
  have k1 := le_max_right 0 ((kems L kem true).chance ((toKem F C).run (caller F C A)) - (kems L kem false).chance ((toKem F C).run (caller F C A)))
  have k2 (n : ℕ) : (prfs F true).chance ((toPrf F C n).run (caller F C A)) - (prfs F false).chance ((toPrf F C n).run (caller F C A)) ≤
      advantage (prfs F) ((toPrf F C n).run (caller F C A) ()) := le_abs_self _
  have k3 := k2 1; have k4 := k2 2; have k5 := k2 4; have k6 := k2 5; have k7 := k2 6
  simp only [outer, ideal]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
  linarith
set_option exponentiation.threshold 600 in
/-- The hops from ideal links down to the simulation. -/
theorem ideal_le (h : Hops) {M} (fits : Fits C) (gains : v.Bounds (isOracle F) A) (sends : Sends (isOracle F) A M) :
    1 / 2 ^ 321 + ideal F C A ≤ chances M + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512) + sorted F C A := by
  obtain ⟨-, -, c⟩ := Keys.derived E L kem F C (caller F C A)
  have d := Keys.tagged E L kem F C (caller F C A) _ (h.tests E L kem F C A fits M sends)
  have d' := h.flat E L kem F C A fits
  have f := h.coins E L kem F C A fits; have f' := h.new E L kem F C A fits; have p := h.placed E L kem F C A fits
  have m := h.mus E L kem F C A fits v M gains sends; have z := h.sorted E L kem F C A fits
  rw [chances, ideal]
  linarith
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 600 in
theorem sorted_gained (h : Hops) {ε x e M : _} {p o : ℝ}
    (above : p ≤ o + chances M + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512) + sorted F C A) (fit : Fits C) (pos : 0 ≤ ε) (right : Correct E ε)
    (gains : v.Bounds (isOracle F) A) (parts : Commit.Parts (isOracle F) A x e) (sends : Sends (isOracle F) A M)
    (signs : Positive v) (signs' : ∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n) :
    p ≤ Release.gained o ε (onTable F C A) (offTable F C A) (core F C A) v x e M := by
  have μ (S : Commit.Setup) : 0 ≤ Commit.eSeed S := by unfold Commit.eSeed; positivity
  have e0 : 0 ≤ ε + 2 ^ (-194 : ℝ) := add_nonneg pos (by positivity)
  have e1 : 0 ≤ (2 : ℝ) ^ (-1248 : ℝ) := by positivity
  have room : 6 * (128 * (sentWide M + 2) + 2) ≤ Up.own (sentWide M) - 32 * (sentWide M + 2) := by unfold Up.own; omega
  have k : Up.tests (sentWide M) + 1 * (Up.own (sentWide M) - 32 * (sentWide M + 2)) + 1 * (32 * (sentWide M + 2)) =
    Up.tests (sentWide M) + Up.own (sentWide M) := by unfold Up.own; omega
  have fits := fits_rosters (E := E) fit
  have pass {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o o' c w m B K n x e}
      (k : Up.Counts L o o' c w m) (s : Sends o B K) (l : w * (K + 2) ≤ n) (u : Commit.Parts o B x e) :=
    (parted _ _ _ _ _).2.2 _ _ _ _ _ _ _ B _ x e k.some k.profile (k.own s l) u
  have k₁ := counts_toWide F C; have k₂ := counts_control F C; have k₃ := counts_toHanded F C
  have k₄ := counts_toHeld E C; have k₅ := counts_sharing F C; have k₆ := counts_listing F C; have k₇ := counts_toSign E C
  have s₁ : Sends (onBelow (onBelow Wide.Call.isOra)) ((toWide F C).run A) (sentWide M) :=
    fun i => Law.calls_mono (k₁.sent sends i) (by unfold sentWide; omega)
  have r₁ : 8960 * (M + 2) ≤ ownWide M := Nat.mul_le_mul_right _ (by norm_num)
  have g₁ := k₁.gains sends r₁ gains
  have s₂ := k₂.sent s₁; have g₂ := k₂.gains s₁ le_rfl g₁
  have s₃ : Sends (onBelow (onBelow Up.Held.Ask.isOra)) ((toHanded F C).run ((control F C).run ((toWide F C).run A)))
    (Up.tests (sentWide M)) := fun i => Law.calls_mono (k₃.sent s₂ i) (one_mul _).le
  have s₄ : Sends (onBelow (onBelow Up.Held.Call.isOra)) ((toHeld E C).run ((toHanded F C).run ((control F C).run ((toWide F C).run A))))
    (Up.tests (sentWide M) + 2) := fun i => Law.calls_mono (k₄.sent s₃ i) (one_mul _).le
  have sign := sign_le F C A (v := v) (M := M) (fun _ _ _ _ u => signs _ _ _ _ u)
    (k₇.gains s₄ le_rfl (k₄.gains s₃ le_rfl (k₃.gains s₂ le_rfl g₂)))
  have six := Up.Held.hop6 _ _ (Sign.Top.dist engine.toEngine) 128 (2 ^ 32) (2 ^ caps.bits) 4096 ((asks E C).run ((offsets E C).run
    ((guard E C).run ((toHanded F C).run ((control F C).run ((toWide F C).run A)))))) le_rfl
    (Nat.pow_le_pow_right two_pos (by decide)) (by norm_num) le_rfl
  have stored := (h.relayed E L kem F C fits _).trans
    ((h.hop5 E L kem F C fits _ e0 (h.ranged E L C ε pos right) _).trans ((add_comm _ _).trans_le (add_le_add_right (six.trans
      (rpow_le_rpow (mul_nonneg (exp_pos _).le (Sign.chance_nonneg ..))
        (mul_le_mul_of_nonneg_left ((h.known E L kem F C fits _).trans sign) (exp_pos _).le) (by norm_num))) _)))
  have below := (h.waits E L kem F C fits _).trans <| (Up.Pad.uniform (Wide.pads _ (links F C))
    (fun x y e => Wide.names engine _ _ x y (congrArg Prod.snd e)) _).trans <| (h.agrees E L kem F C fits _).trans <|
      (Moment.renames.2 _ _ Up.Draws.dist _).le.trans <| (h.freshly E L kem F C fits _).trans stored
  have near := Commit.bound (Up.seals caps engine.toEngine) _ (Up.tests (sentWide M)) _ _ _ (Up.calls_narrow (fun y hy => by
      cases y <;> first | rfl | cases hy) (Law.calls_mono (k₅.sent (k₆.sent s₁) ()) (one_mul _).le))
    (k₅.gains (k₆.sent s₁) room (k₆.gains s₁ le_rfl g₁))
    (pass k₅ (k₆.sent s₁) room (pass k₆ s₁ le_rfl (pass k₁ sends r₁ parts)))
    (signs _ _ 0 _ (μ _)).2.2.2 (signs' _ _).1 (signs' _ _).2
  simp only [Gains.under, id_eq, k] at near
  have fold {a l b x e : ℝ} (near : Common.Near a l x e) (below : l ≤ b) (a0 : 0 ≤ a) : a ≤ (√(b + e) + x) ^ 2 :=
    chains.2.2.2 _ _ _ _ a0 (chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left below _) le_rfl near)
  exact above.trans (add_le_add (le_add_of_nonneg_right e1)
    ((h.mirrors E L kem F C A fit).trans (fold near below (Sign.chance_nonneg ..))))
theorem signs : forge F C Opens A ≤ 1 ∧ 0 ≤ outer F C A ∧ 0 ≤ onTable F C A ∧ 0 ≤ offTable F C A ∧
    machinery F C A = onTable F C A + offTable F C A ∧ 0 ≤ core F C A :=
  ⟨ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one ..),
    add_nonneg (add_nonneg ENNReal.toReal_nonneg (le_max_left ..)) (sum_nonneg fun _ _ => abs_nonneg _), add_nonneg (abs_nonneg _) (abs_nonneg _),
    add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _), (add_assoc ..).trans (congrArg _ (add_comm ..)),
    mul_nonneg (rpow_nonneg zero_le_two _) ENNReal.toReal_nonneg⟩
variable {F C} {p o ε : ℝ} {M : ℕ}
theorem classical_le (h : Hops) {A : Adversary F} {qH} (one : p ≤ 1) (o0 : 0 ≤ o) (above : p ≤ o + (1 / 2 ^ 321 + ideal F C A))
    (fits : Fits C) (pos : 0 ≤ ε) (right : Correct E ε) (b : Bounded F A qH M) :
    p ≤ bound (calls qH M) ε o (machinery F C A) (core F C A) := by
  have gains : (Gains.counted qH).Bounds (isOracle F) A := (Hop.Pass.meets _ _ _ _ _).1 A qH fun x => (b x).1
  obtain ⟨-, -, r, l, s, c⟩ := signs F C A
  have top := ideal_le F C A h fits gains fun x => (b x).2
  exact Release.classical_fold one o0 pos r l s c (sorted_gained F C A h (by linarith) fits pos right gains ((parted _ _ _ _ _).1 A _ gains)
    (fun x => (b x).2) (fun _ _ _ _ _ => by simp only [Gains.counted]; refine ⟨le_rfl, ?_, le_rfl, ?_⟩ <;> positivity)
    fun k n => ⟨le_rfl, by have := pairs_nonneg (k * qH + n); push_cast at this; simp only [Gains.counted]; positivity⟩)
theorem quantum_le (h : Hops) {B : Attacker F} {q d k} (one : p ≤ 1) (o0 : 0 ≤ o) (above : p ≤ o + (1 / 2 ^ 321 + ideal F C B.shadow))
    (fits : Fits C) (pos : 0 ≤ ε) (right : Correct E ε) (cap : B.Caps (isOracle F) 1 q d k)
    (b : ∀ x, Law.Calls (!isOracle F ·) (B.shadow x) M) :
    p ≤ quantumBound (d * q + calls (q + k) M) ε o (machinery F C B.shadow) (core F C B.shadow) := by
  obtain ⟨-, -, r, l, s, c⟩ := signs F C B.shadow
  have top := ideal_le F C B.shadow h fits (Mixed.meets _ _ _ _ _ B q d k cap).1 b
  exact Release.quantum_fold one o0 pos r l s c (sorted_gained F C B.shadow h (by linarith) fits pos right
    (Mixed.meets _ _ _ _ _ B q d k cap).1 (Mixed.meets _ _ _ _ _ B q d k cap).2 b
    (fun _ _ _ _ _ => by simp only [Mixed.mixed, Gains.quantum]; refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity)
    fun _ _ => ⟨by unfold Mixed.part Mixed.factor; positivity, le_rfl⟩)
theorem unforgeable_of (h : Hops) : Unforgeable := fun _ _ _ F C _ A _ _ fits pos right b =>
  classical_le h (signs F C A).1 (signs F C A).2.1 ((linked_le F C A h fits).trans_eq (add_assoc ..)) fits pos right b
theorem quantumUnforgeable_of (h : Hops) : QuantumUnforgeable := fun _ _ _ F C _ B _ _ _ _ fits pos right cap b =>
  quantum_le h (signs F C _).1 (signs F C _).2.1 ((linked_le F C B.shadow h fits).trans_eq (add_assoc ..)) fits pos right cap b
theorem ideal_of (h : Hops) : Ideal := fun _ _ _ F C _ _ fits pos right => by
  have one (A : Adversary F) : ideal F C A ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one ..)
  have up (A : Adversary F) : ideal F C A ≤ 0 + (1 / 2 ^ 321 + ideal F C A) :=
    (le_add_of_nonneg_left (by positivity)).trans_eq (zero_add _).symm
  exact ⟨fun A _ b => classical_le h (one A) le_rfl (up A) fits pos right b,
    fun B _ _ _ cap b => quantum_le h (one _) le_rfl (up _) fits pos right cap b⟩
end Graupel.Reshare.AfterKeygen
