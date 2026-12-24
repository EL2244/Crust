import Graupel.Proof.LastMessage.NumJoin
import Graupel.Proof.Release.Upward
import Graupel.Proof.Tamper.Avoids
import Graupel.Proof.Tamper.Join
import Graupel.Proof.Tamper.Ranged
import Graupel.Proof.Tamper.Release.Clear
import Graupel.Proof.Tamper.Release.Solvers
open Common Common.Hop Graupel.Proof Graupel.Proof.Commit Graupel.Proof.Hops
/-! # Graupel after a tampered key generation: the hops joined for the count at a true release -/
noncomputable section
namespace Graupel.Tamper.Release
open Classical Finset Function Common.Threshold Real
open Common (Gains Sends)
open Graupel.Proof.Up (tests xa ea)
open Graupel.Proof.Actual (proved)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Sign (phi eb xb eCell eTau eName eSmooth eApart gap six phi_nonneg Positive)
variable (h : Hops) {v : Gains}
include h
/-- The game with no table, from a bound y on the simulated game. -/
theorem core_le (B) (p : Positive v) (b : v.Bounds ora B) {y : ℝ} (hy : plain.chance (toInner.run B) ≤ y) :
    tableFree.chance B ≤ (√(eb caps v + (Lock.advantages (Sign.setup caps engine) (toLock.run (toInner.run B)) +
      gap (Sign.blocks engine.toEngine) (toBlocks.run B ())) + phi ^ caps.tries * (proved.CG *
        (proved.eγ + proved.Fρ * keyTestRate⁻¹ * y) ^ (1 - 1 / 450 : ℝ) + proved.est)) + xb caps v) ^ 2 := by
  obtain ⟨cg, es, -, fρ, -⟩ := (Actual.premised caps _ _ _ _ ready).signs
  have b2 := through_inner b
  have a12 := h.hop12 B v p b
  have a7 := chains.1 _ _ _ (h.hop7 (toInner.run B))
  have a8 := h.hop8 _ _ b2
  have a9 := h.hop9 _ _ p.under b2
  have a10 := h.hop10 _ _ p.under b2
  have u : (tried .sim).chance (toInner.run B) ≤ proved.eγ + proved.Fρ * keyTestRate⁻¹ * y := (h.hop15 _).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hy (mul_nonneg fρ (inv_nonneg.2 ENNReal.toReal_nonneg))) _)
  have a13 := chains.1 _ _ _ ((h.hop13 (toInner.run B)).trans (add_le_add_left (mul_le_mul_of_nonneg_left
    ((h.hop14 _).trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Sign.chance_nonneg ..) u (by norm_num)) cg) _)) (pow_nonneg phi_nonneg _)) _))
  simp only [Gains.under, max_self, mul_zero, add_zero] at a8 a9 a10
  have s (μ : ℝ) (m : ℕ) (h : 0 ≤ μ) := p 1 (Sign.own caps) m μ h
  have ⟨_, e1, _⟩ := s eTau caps.blocks (by unfold eTau; positivity)
  have ⟨_, e2, _⟩ := s eName caps.blocks (by unfold eName; positivity)
  have ⟨x3, e3, _⟩ := s eCell caps.tries (by unfold eCell; positivity)
  have ⟨x4, e4, _⟩ := s Lock.mass caps.tries (by unfold Lock.mass; positivity)
  have ⟨_, _, x5, e5⟩ := s Sign.eSeed 0 (by unfold Sign.eSeed; positivity)
  have g3 : 0 ≤ gap (Sign.blocks engine.toEngine) (toBlocks.run B ()) := abs_nonneg _
  have g4 : 0 ≤ Lock.advantages (Sign.setup caps engine) (toLock.run (toInner.run B)) := sum_nonneg fun _ _ => abs_nonneg _
  have m1 : 0 ≤ eSmooth := by unfold eSmooth; positivity
  have m2 : 0 ≤ eApart := by unfold eApart; positivity
  have y0 : 0 ≤ proved.eγ + proved.Fρ * keyTestRate⁻¹ * y := (Sign.chance_nonneg ..).trans u
  have tail : 0 ≤ phi ^ caps.tries * (proved.CG * (proved.eγ + proved.Fρ * keyTestRate⁻¹ * y) ^ (1 - 1 / 450 : ℝ) + proved.est) :=
    mul_nonneg (pow_nonneg phi_nonneg _) (add_nonneg (mul_nonneg cg (Real.rpow_nonneg y0 _)) es)
  have two {x : ℝ} (h : 0 ≤ x) : 0 ≤ 2 * x := mul_nonneg zero_le_two h
  have j := six a12 a7 a8 a9 a10 a13 (Sign.chance_nonneg _ _) (Sign.chance_nonneg _ _) (Sign.chance_nonneg _ _)
    (Sign.chance_nonneg _ _) (Sign.chance_nonneg _ _) tail (add_nonneg (add_nonneg (two e1) e2) g3) (add_nonneg m1 m2) e3
    (add_nonneg (two e4) g4) e5 m1 x3 (two x4) x5
  have := chains.2.2.1 _ _ (eb caps v + (Lock.advantages (Sign.setup caps engine) (toLock.run (toInner.run B)) +
      gap (Sign.blocks engine.toEngine) (toBlocks.run B ())) + phi ^ caps.tries * (proved.CG *
        (proved.eγ + proved.Fρ * keyTestRate⁻¹ * y) ^ (1 - 1 / 450 : ℝ) + proved.est)) _ (xb caps v) _ 0
    (by unfold eb; linarith) (by unfold xb; linarith) j
  simpa only [add_zero] using chains.2.2.2 _ _ _ _ (Sign.chance_nonneg _ _) this
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N)
omit h
/-- The terms on the table, and those on the lock and the generator. -/
def upper : ℝ := advantage openingLwe (toOpening.run (central F T N C A) ()) + advantage circular (toCircular.run (central F T N C A) ())
set_option exponentiation.threshold 600 in
def lower : ℝ := ∑ m, advantage lockLwe ((Lock.reduction (Sign.setup caps engine) m).run (toLock.run (freshBlocks F T N C A)) ()) +
  advantage generator (toBlocks.run (tableless F T N C A) ())
include h
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 600 in
theorem sign_le {M : ℕ} (p : Positive (atSign v M)) (b : (atSign v M).Bounds ora (central F T N C A)) :
    sign.chance (central F T N C A) ≤ splitFactor * (upper F T N C A + proved.eK + (√(eb caps (atSign v M) + lower F T N C A +
      phi ^ caps.tries * (proved.CG * (proved.eγ + proved.Fρ * keyTestRate⁻¹ * (core F T N C A + LastMessage.beside v M)) ^ (1 - 1 / 450 : ℝ) +
        proved.est)) + xb caps (atSign v M)) ^ 2) := by
  have b1 := through_core b
  have y := h.ending (freshBlocks F T N C A) _ p.under.under (through_inner b1) (hinted F T N C A)
  simp only [Gains.under, max_self, mul_zero, add_zero] at y
  have c := core_le h _ p.under b1 (y.trans (le_of_le_of_eq (add_le_add_left (LastMessage.unseen_fold ENNReal.toReal_nonneg
    (p _ _ _ _ (by unfold eCell; positivity)).2.1) _) (add_assoc ..)))
  have e : xb caps ((atSign v M).under (max · 1) 0) = xb caps (atSign v M) ∧
      eb caps ((atSign v M).under (max · 1) 0) = eb caps (atSign v M) := by
    simp only [xb, eb, Gains.under, max_self, mul_zero, add_zero, and_self]
  rw [e.1, e.2] at c
  have l : lower F T N C A = _ :=
    congrArg₂ (· + ·) (sum_congr rfl fun m _ => lock_eq (lock_asks _ m _)) (generator_eq (blocks_asks _))
  rw [l]
  exact (h.rows _).trans (mul_le_mul_of_nonneg_left ((add_le_add_left c _).trans_eq (add_comm ..)) (sq_nonneg _))
set_option exponentiation.threshold 600 in
theorem le_gained {ε x e M} (tn : T ≤ N) (most : N ≤ 128) (few : #C < T) (pos : 0 ≤ ε) (right : Correct E ε)
    (gains : v.Bounds (isOracle F T N) A) (parts : Commit.Parts (isOracle F T N) A x e) (sends : Sends (isOracle F T N) A M)
    (signs : Positive v) (signs' : ∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n) : forge F T N C Opens A ≤ OneMore.gained N
      (outer F T N C A) ε (upper F T N C A) (lower F T N C A) (core F T N C A + LastMessage.beside v M) v x e M := by
  have μ (S : Commit.Setup) : 0 ≤ Commit.eSeed S := by unfold Commit.eSeed; positivity
  have e0 : 0 ≤ ε + 2 ^ (-194 : ℝ) := add_nonneg pos (by positivity)
  have e1 : 0 ≤ (2 : ℝ) ^ (-1248 : ℝ) := by positivity
  have fits : (rosters E T N C).Fits := ⟨fun _ => Actual.fits _ _ _ E.host _ _ _ tn most few, fun _ => le_rfl, most⟩
  have pass {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o o' c w m B K n x e}
      (k : Up.Counts L o o' c w m) (s : Sends o B K) (l : w * (K + 2) ≤ n) (u : Commit.Parts o B x e) :=
    (parted _ _ _ _ _).2.2 _ _ _ _ _ _ _ B _ x e k.some k.profile (k.own s l) u
  have k₁ := counts_toWide F T N C; have k₂ := counts_control F T N C; have k₃ := counts_toHanded F T N C
  have k₄ := counts_toHeld E T N C; have k₅ := counts_shares F T N C; have k₆ := counts_listing F T N C
  have s₁ : Sends _ ((toWide F T N C).run A) (sentWide M) := fun i => Law.calls_mono (k₁.sent sends i) (by unfold sentWide; omega)
  have g₁ := k₁.gains (n := ownWide M) sends (by unfold ownWide; omega) gains
  have s₂ := k₂.sent s₁; have g₂ := k₂.gains s₁ le_rfl g₁
  have s₃ : Sends _ ((toHanded F T N C).run _) (tests (sentWide M)) := fun i => Law.calls_mono (k₃.sent s₂ i) (one_mul _).le
  have s₄ : Sends _ ((toHeld E T N C).run _) (tests (sentWide M) + 2) := fun i => Law.calls_mono (k₄.sent s₃ i) (one_mul _).le
  have sign := sign_le h F T N C A (v := v) (M := M) (fun _ _ _ _ u => signs _ _ _ _ u)
    ((counts_toSign E T N C).gains s₄ le_rfl (k₄.gains s₃ le_rfl (k₃.gains s₂ le_rfl g₂)))
  have six := Up.Held.hop6 _ _ (Sign.Top.dist engine.toEngine) N 0 (2 ^ caps.bits) 4096 ((asks E T N C).run ((offsets E T N C).run
    ((guard E T N C).run ((toHanded F T N C).run ((control F T N C).run ((toWide F T N C).run A)))))) most
    (Nat.pow_le_pow_right two_pos (by decide)) (by norm_num) le_rfl
  have stored := (h.relayed E F T N C fits _ (h.avoids E F T N C fits _ (Tamper.avoids E F T N C A tn most few))).trans
    ((h.hop5 E F T N C fits _ e0 (ranged E T N C ε pos right) _).trans ((add_comm _ _).trans_le (add_le_add_right (six.trans
      (rpow_le_rpow (mul_nonneg (exp_pos _).le (Sign.chance_nonneg ..))
        (mul_le_mul_of_nonneg_left ((h.known E F T N C fits _).trans sign) (exp_pos _).le) (by norm_num))) _)))
  have below := (h.waits E F T N C fits _).trans <| (Up.Pad.uniform (Wide.pads _ (links F T N C))
    (fun x y e => Wide.names engine _ _ x y (congrArg Prod.snd e)) _).trans <| (h.agrees E F T N C fits _).trans <|
      (Moment.renames.2 _ _ Up.Draws.dist _).le.trans <| (h.fresh E F T N C fits _).trans stored
  have room : 6 * (128 * (sentWide M + 2) + 2) ≤ Up.own (sentWide M) - 32 * (sentWide M + 2) := by unfold Up.own; omega
  have k : tests (sentWide M) + 1 * (Up.own (sentWide M) - 32 * (sentWide M + 2)) + 1 * (32 * (sentWide M + 2)) =
    tests (sentWide M) + Up.own (sentWide M) := by unfold Up.own; omega
  have near := Commit.bound (Up.seals caps engine.toEngine) _ (tests (sentWide M)) _ _ _ (Up.calls_narrow (fun y hy => by
      cases y <;> first | rfl | cases hy) (Law.calls_mono (k₅.sent (k₆.sent s₁) ()) (one_mul _).le))
    (k₅.gains (k₆.sent s₁) room (k₆.gains s₁ le_rfl g₁)) (pass k₅ (k₆.sent s₁) room (pass k₆ s₁ le_rfl (pass k₁ (n := ownWide M) sends (by unfold ownWide; omega) parts)))
    (signs _ _ 0 _ (μ _)).2.2.2 (signs' _ _).1 (signs' _ _).2
  simp only [Gains.under, id_eq, k] at near
  have fold {a l b x e : ℝ} (near : Common.Near a l x e) (below : l ≤ b) (a0 : 0 ≤ a) : a ≤ (√(b + e) + x) ^ 2 :=
    chains.2.2.2 _ _ _ _ a0 (chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left below _) le_rfl near)
  have wide := fold near below (Sign.chance_nonneg ..)
  have a₁ := h.outer E F T N C A tn most few
  have a₂ := h.mus E F T N C A tn most few _ M gains sends
  have a₃ := h.mirrors E F T N C A tn most few
  refine le_trans ?_ (add_le_add_right wide _)
  linarith
omit h in
theorem signs : 0 ≤ outer F T N C A ∧ 0 ≤ upper F T N C A ∧ 0 ≤ lower F T N C A ∧
    machinery F T N C A = upper F T N C A + lower F T N C A ∧ 0 ≤ core F T N C A ∧ forge F T N C Opens A ≤ 1 :=
  ⟨add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg, add_nonneg (abs_nonneg _) (abs_nonneg _),
    add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _), by unfold machinery upper lower; ring,
    mul_nonneg (rpow_nonneg zero_le_two _) ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one ..)⟩
omit F T N C A in
set_option exponentiation.threshold 600 in
theorem classical_of : UnforgeableBy Opens 1 := fun E F T N C ε A qH M tn most few pos right b => by
  have gains : (Gains.counted qH).Bounds (isOracle F T N) A := (Hop.Pass.meets _ _ _ _ _).1 A qH fun x => (b x).1
  have main := le_gained h F T N C A tn most few pos right gains ((Commit.parted _ _ _ _ _).1 A _ gains)
    (fun x => (b x).2) (fun _ _ _ _ _ => by simp only [Gains.counted]; refine ⟨le_rfl, ?_, le_rfl, ?_⟩ <;> positivity)
    fun k n => ⟨le_rfl, by
      have := pairs_nonneg (k * qH + n); push_cast at this; simp only [Gains.counted]; positivity⟩
  obtain ⟨o, r, l, s, c, one⟩ := signs F T N C A
  rw [Nat.cast_one, one_mul]
  exact OneMore.classical_fold one o most pos r l s c (LastMessage.counted_beside _ M) main
omit F T N C A in
set_option exponentiation.threshold 600 in
theorem quantum_of : QuantumUnforgeableBy Opens 1 := fun E F T N C ε B q d k M tn most few pos right cap b => by
  intro A
  have main := le_gained h F T N C A tn most few pos right (Mixed.meets _ _ _ _ _ B q d k cap).1
    (Mixed.meets _ _ _ _ _ B q d k cap).2 b
    (fun _ _ _ _ _ => by simp only [Mixed.mixed, Gains.quantum]; refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity)
    fun _ _ => ⟨by unfold Mixed.part Mixed.factor; positivity, le_rfl⟩
  obtain ⟨o, r, l, s, c, one⟩ := signs F T N C A
  rw [Nat.cast_one, one_mul]
  exact OneMore.quantum_fold one o most pos r l s c (LastMessage.mixed_beside q d _ M) main
omit F T N C A in
theorem clear_of : UnforgeableInClear := ⟨fun E F T N C ε A qH M tn most few pos right b => by
    have a := classical_of h E F T N C ε A qH M tn most few pos right b
    have c := (abs_le.1 (inClear E F T N C A ε pos right)).2
    unfold bound at a ⊢
    push_cast at a ⊢
    linarith, fun E F T N C ε B q d k M tn most few pos right cap b => by
    intro A
    have a := quantum_of h E F T N C ε B q d k M tn most few pos right cap b
    have c := (abs_le.1 (inClear E F T N C A ε pos right)).2
    rw [Nat.cast_one, one_mul] at a
    exact (sub_le_iff_le_add'.1 c).trans ((add_le_add a le_rfl).trans
      (Graupel.Release.quantum_step _ _ _ _ _ (by unfold calls; positivity) pos))⟩
end Graupel.Tamper.Release
