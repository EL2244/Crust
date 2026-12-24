import Graupel.Proof.IdealKeygen.Join
import Graupel.Proof.IdealKeygen.Strong.Guard
import Graupel.Proof.IdealKeygen.Strong.MsisCounts
import Graupel.Proof.Tamper.Strong.FrontJoin
import Graupel.Proof.Tamper.Strong.LowCounts
import Graupel.Proof.Tamper.Strong.LowJoin
open Common Common.Hop Graupel.Proof Graupel.Proof.Commit Graupel.Proof.Hops
/-! # Graupel after the ideal key generation: the hops joined for the strong form by points -/
noncomputable section
namespace Graupel.IdealKeygen.Strong
open Classical Finset Function Common.Threshold Real
open Common (Game Gains Sends Layer)
open Graupel.Proof.Up (tests xa ea)
open Graupel.Proof.Actual (proved)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Sign (phi eb xb Positive)
open Graupel.Release.Marks (beside counted_beside mixed_beside)
open Graupel.Tamper (ora)
open Graupel.Tamper.Release (Opens)
open Graupel.Tamper.Strong (okBelow)
variable (h : Hops) {v : Gains} {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (B : Adversary F T N)
/-- The terms on the table. -/
def onTable : ℝ := advantage openingLwe (toOpening.run (central F T N C B) ()) + advantage circular (toCircular.run (central F T N C B) ())
theorem signs : 0 ≤ outer F T N C B ∧ 0 ≤ onTable F T N C B ∧ 0 ≤ Tamper.Strong.lowTerms drawing (tableless F T N C B) ∧
    machinery F T N C B = onTable F T N C B + Tamper.Strong.lowTerms drawing (tableless F T N C B) ∧ 0 ≤ core F T N C B ∧ beyond F T N C B ≤ 1 :=
  ⟨add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg, add_nonneg (abs_nonneg _) (abs_nonneg _),
    add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _), (add_assoc ..).trans (congrArg _ (add_comm ..)),
    mul_nonneg (rpow_nonneg zero_le_two _) ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one ..)⟩
include h
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 600 in
theorem sign_le {M : ℕ} (p : Positive (atSign v M)) (b : (atSign v M).Bounds (onBelow ora) (central F T N C B)) :
    Game.chance sign (central F T N C B) ≤ splitFactor * (onTable F T N C B + proved.eK + (√(eb caps (atSign v M) +
      Tamper.Strong.lowTerms drawing (tableless F T N C B) + phi ^ caps.tries * (proved.CG * (proved.eγ + proved.Fρ * keyTestRate⁻¹ *
        (core F T N C B + beside v M)) ^ (1 - 1 / 450 : ℝ) + proved.est)) + xb caps (atSign v M)) ^ 2) := by
  have c := Tamper.Strong.free_le h.low h.turn (tableless F T N C B) p (through_core b) (Tamper.Strong.blocks_asks _ _)
  have k := (Actual.premised caps _ _ _ _ ready).signs.2.2.2.2
  have one : 1 ≤ splitFactor := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  refine ((h.rows _).trans ((add_le_add_left c _).trans_eq (add_comm ..))).trans (le_trans ?_ (le_mul_of_one_le_left ?_ one))
  · exact add_le_add_left (le_add_of_nonneg_right k) _
  · exact add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) k) (sq_nonneg _)
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 600 in
theorem le_gained {ε x e M} (tn : T ≤ N) (most : N ≤ 128) (few : #C < T) (pos : 0 ≤ ε) (right : Correct E ε)
    (gains : v.Bounds (isOracle F T N) B) (parts : Commit.Parts (isOracle F T N) B x e) (sends : Sends (isOracle F T N) B M)
    (signs : Positive v) (signs' : ∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n)
    (light : ∀ x, Leaves (fun f : Forgery types => weight f.sig.h ≤ 55) (B x))
    (sound : ∀ v M i, Sign.Low.Gives (okBelow (okBelow (Sign.Low.trueAsk v i.1.rho M))) (Sign.Low.Sound v ⟨i.1.rho, M, high i.1.T⟩)
      ((toHanded F T N C).run ((control F T N C).run ((toWide F T N C).run B)) i))
    {p o : ℝ} (a₁ : p ≤ o + 1 / 2 ^ 257 + Game.chance (ideal F T N C false) B) :
    p ≤ OneMore.gained N o ε (onTable F T N C B) (Tamper.Strong.lowTerms drawing (tableless F T N C B))
      (core F T N C B + beside v M) v x e M := by
  have μ (S : Commit.Setup) : 0 ≤ Commit.eSeed S := by unfold Commit.eSeed; positivity
  have e0 : 0 ≤ ε + 2 ^ (-194 : ℝ) := add_nonneg pos (by positivity)
  have e1 : 0 ≤ (2 : ℝ) ^ (-1248 : ℝ) := by positivity
  have fits : (rosters E T N C).Fits := ⟨fun _ => Actual.fits _ _ _ E.host _ _ _ tn most few, fun _ => le_rfl, most⟩
  have pass {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o o' c w m B K n x e}
      (k : Up.Counts L o o' c w m) (s : Sends o B K) (l : w * (K + 2) ≤ n) (u : Commit.Parts o B x e) :=
    (parted _ _ _ _ _).2.2 _ _ _ _ _ _ _ B _ x e k.some k.profile (k.own s l) u
  have k₁ := counts_toWide F T N C; have k₂ := counts_control F T N C; have k₃ := counts_toHanded F T N C
  have k₄ := counts_toHeld E T N C; have k₅ := Strong.counts_shares F T N C; have k₆ := Strong.counts_listing F T N C
  have k₇ := counts_toSign E T N C
  have s₁ : Sends (onBelow (onBelow Wide.Call.isOra)) ((toWide F T N C).run B) (sentWide M) :=
    fun i => Law.calls_mono (k₁.sent sends i) (by unfold sentWide; omega)
  have g₁ := k₁.gains (n := ownWide M) sends (by unfold ownWide; omega) gains
  have s₂ := k₂.sent s₁; have g₂ := k₂.gains s₁ le_rfl g₁
  have s₃ : Sends (onBelow (onBelow Up.Held.Ask.isOra)) ((toHanded F T N C).run ((control F T N C).run ((toWide F T N C).run B)))
    (tests (sentWide M)) := fun i => Law.calls_mono (k₃.sent s₂ i) (one_mul _).le
  have s₄ : Sends (onBelow (onBelow Up.Held.Call.isOra)) ((toHeld E T N C).run ((toHanded F T N C).run ((control F T N C).run
    ((toWide F T N C).run B)))) (tests (sentWide M) + 2) := fun i => Law.calls_mono (k₄.sent s₃ i) (one_mul _).le
  have sign := sign_le h F T N C B (v := v) (M := M) (fun _ _ _ _ u => signs _ _ _ _ u)
    (k₇.gains s₄ le_rfl (k₄.gains s₃ le_rfl (k₃.gains s₂ le_rfl g₂)))
  have six := Up.Held.hop6 _ _ (Sign.Top.dist engine.toEngine) N 0 (2 ^ caps.bits) 4096 ((asks E T N C).run ((offsets E T N C).run
    ((guard E T N C).run ((toHanded F T N C).run ((control F T N C).run ((toWide F T N C).run B)))))) most
    (Nat.pow_le_pow_right two_pos (by decide)) (by norm_num) le_rfl
  have stored := (h.relayed E F T N C fits _ (h.avoids E F T N C B tn most few)).trans
    ((h.hop5 E F T N C fits _ e0 (ranged E T N C ε pos right) _).trans ((add_comm _ _).trans_le (add_le_add_right (six.trans
      (rpow_le_rpow (mul_nonneg (exp_pos _).le (Sign.chance_nonneg ..))
        (mul_le_mul_of_nonneg_left ((h.known E F T N C fits _ sound).trans sign) (exp_pos _).le) (by norm_num))) _)))
  have below := (h.waits E F T N C fits _).trans <| (Up.Pad.uniform (Wide.pads _ (links F T N C))
    (fun x y e => Wide.names engine _ _ x y (congrArg Prod.snd e)) _).trans <| (h.agrees E F T N C fits _).trans <|
      (Moment.renames.2 _ _ Up.Draws.dist _).le.trans <| (h.fresh E F T N C fits _).trans stored
  have room : 6 * (128 * (sentWide M + 2) + 2) ≤ Up.own (sentWide M) - 32 * (sentWide M + 2) := by unfold Up.own; omega
  have k : tests (sentWide M) + 1 * (Up.own (sentWide M) - 32 * (sentWide M + 2)) + 1 * (32 * (sentWide M + 2)) =
    tests (sentWide M) + Up.own (sentWide M) := by unfold Up.own; omega
  have near := Commit.bound (Up.seals caps engine.toEngine) _ (tests (sentWide M)) _ _ _ (Up.calls_narrow (fun y hy => by
      cases y <;> first | rfl | cases hy) (Law.calls_mono (k₅.sent (k₆.sent s₁) ()) (one_mul _).le))
    (k₅.gains (k₆.sent s₁) room (k₆.gains s₁ le_rfl g₁))
    (pass k₅ (k₆.sent s₁) room (pass k₆ s₁ le_rfl (pass k₁ (n := ownWide M) sends (by unfold ownWide; omega) parts)))
    (signs _ _ 0 _ (μ _)).2.2.2 (signs' _ _).1 (signs' _ _).2
  simp only [Gains.under, id_eq, k] at near
  have fold {a l b x e : ℝ} (near : Common.Near a l x e) (below : l ≤ b) (a0 : 0 ≤ a) : a ≤ (√(b + e) + x) ^ 2 :=
    chains.2.2.2 _ _ _ _ a0 (chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left below _) le_rfl near)
  have wide := fold near below (Sign.chance_nonneg ..)
  have a₂ := h.mus E F T N C B tn most few _ M gains sends
  have a₃ := h.mirrors E F T N C B tn most few light
  refine le_trans ?_ (add_le_add_right wide _)
  linarith
omit F T N C B
set_option exponentiation.threshold 600 in
theorem classical_of : Unforgeable := fun E F T N C ε A qH M n tn most few pos right b => by
  have one := single F T N
  have sends : Sends (isOracle F T N) A M := fun x => (b x).2.1
  have gains := Tamper.Strong.Front.counted_sorted n one sends fun x => (b x).1
  have main := le_gained h F T N C (sorted F T N n A) tn most few pos right gains ((Commit.parted _ _ _ _ _).1 _ _ gains)
    (Tamper.Strong.Front.sends_sorted n one sends) (fun _ _ _ _ _ => by simp only [Gains.counted]; refine ⟨le_rfl, ?_, le_rfl, ?_⟩ <;> positivity)
    (fun k m => ⟨le_rfl, by
      have := pairs_nonneg (k * (qH + 11 * n) + m); push_cast at this; simp only [Gains.counted]; push_cast; positivity⟩)
    (Tamper.Strong.Front.packed_light n _) (h.sounds E F T N C n A) (h.outer E F T N C _ tn most few)
  obtain ⟨o, r, l, s, c, top⟩ := signs F T N C (sorted F T N n A)
  exact (h.split E F T N C n A fun x => (b x).2.2).trans (add_le_add_right
    (OneMore.classical_fold top o most pos r l s c (counted_beside _ M) main) _)
set_option exponentiation.threshold 600 in
theorem quantum_of : QuantumUnforgeable := fun E F T N C ε B q d k M n tn most few pos right cap b => by
  have one := single F T N
  have sends : Sends (isOracle F T N) B.shadow M := fun x => (b x).1
  obtain ⟨gains, parts⟩ := Tamper.Strong.Front.mixed_sorted n one sends (Mixed.meets _ _ _ _ _ B q d k cap).1 (Mixed.meets _ _ _ _ _ B q d k cap).2
  have main := le_gained h F T N C (sorted F T N n B.shadow) tn most few pos right gains parts (Tamper.Strong.Front.sends_sorted n one sends)
    (fun _ _ _ _ _ => by simp only [Mixed.mixed, Gains.quantum]; refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity)
    (fun _ _ => ⟨by unfold Mixed.part Mixed.factor; positivity, le_rfl⟩) (Tamper.Strong.Front.packed_light n _) (h.sounds E F T N C n B.shadow)
    (h.outer E F T N C _ tn most few)
  obtain ⟨o, r, l, s, c, top⟩ := signs F T N C (sorted F T N n B.shadow)
  exact (h.split E F T N C n B.shadow fun x => (b x).2).trans (add_le_add_right
    (OneMore.quantum_fold top o most pos r l s c (mixed_beside q d _ M) main) _)
end Graupel.IdealKeygen.Strong
