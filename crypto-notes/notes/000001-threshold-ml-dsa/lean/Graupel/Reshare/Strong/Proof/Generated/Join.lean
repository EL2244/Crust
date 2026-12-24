import Graupel.Proof.IdealKeygen.Resharing.Middle
import Graupel.Proof.IdealKeygen.Resharing.Solvers
import Graupel.Proof.IdealKeygen.Strong.Main
import Graupel.Reshare.Strong.Proof.Front
import Graupel.Reshare.Strong.Proof.Num
open Common Common.Hop Graupel.Proof Graupel.Proof.Commit Graupel.Proof.Hops
/-! # Graupel across resharing after the ideal key generation, the strong form by points: the hops joined -/
noncomputable section
namespace Graupel.Reshare.Strong.Generated
open Classical Finset Function Common.Threshold Real
open Common (Game Gains Sends Layer)
open Graupel.Proof.Actual (proved)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Sign (phi eb xb Positive)
open Graupel.Proof.Sign.Low (Gives Sound trueAsk)
open Graupel.Release.Marks (beside counted_beside mixed_beside)
open Graupel.Tamper (ora counts_passing)
open Graupel.Tamper.Release (Opens)
open Graupel.Tamper.Strong (okBelow lowTerms)
open Graupel.IdealKeygen (Correct counts_relayed)
open Graupel.IdealKeygen.Strong (drawing Drift.real)
open Graupel.Reshare.AfterKeygen (isOracle)
variable {v : Gains} {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) (B : Adversary F)
attribute [local irreducible] rings

/-! ## The terms for a packed list -/
def upper : ℝ := advantage IdealKeygen.openingLwe (IdealKeygen.Strong.toOpening.run (AfterKeygen.central F C B) ()) +
  advantage IdealKeygen.circular (IdealKeygen.Strong.toCircular.run (AfterKeygen.central F C B) ())
def lower : ℝ := lowTerms drawing (AfterKeygen.tableless F C B)
def core : ℝ := 2 ^ (1.21 : ℝ) * World.rom.nma65 true ((Tamper.Strong.toForger Drift.real).run (AfterKeygen.freshBlocks F C B))
/-- The chance under ideal links. -/
def ideal : ℝ := (prfs F false).chance ((toPrf F C 6).run (caller F C B))
theorem signs : 0 ≤ outer F C B ∧ 0 ≤ upper F C B ∧ 0 ≤ lower F C B ∧ 0 ≤ core F C B :=
  ⟨add_nonneg (add_nonneg ENNReal.toReal_nonneg (le_max_left ..)) (sum_nonneg fun _ _ => abs_nonneg _), add_nonneg (abs_nonneg _) (abs_nonneg _),
    add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _), mul_nonneg (rpow_nonneg zero_le_two _) ENNReal.toReal_nonneg⟩
theorem counts_listing : Up.Counts (listing F C) (onBelow (onBelow Wide.Call.isOra)) (onBelow (onBelow Wide.Op.isOra)) id 32 128 :=
  counts_relayed (counts_passing (Graupel.Release.Marks.counts_control ..) (by decide) (fun _ _ => trivial) fun _ _ => trivial) (by decide)
theorem counts_sharing : Up.Counts (sharing F C) (onBelow (onBelow Wide.Op.isOra)) Commit.Call.isOra id 6 1 := by
  unfold sharing
  refine IdealKeygen.counts_twice ?_
  exact Graupel.Release.Marks.counts_shares ..
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 600 in
theorem sign_le {M : ℕ} (p : Positive (atSign v M)) (b : (atSign v M).Bounds (onBelow ora) (AfterKeygen.central F C B)) :
    Game.chance IdealKeygen.Strong.sign (AfterKeygen.central F C B) ≤ splitFactor * (upper F C B + proved.eK + (√(eb caps (atSign v M) +
      lower F C B + phi ^ caps.tries * (proved.CG * (proved.eγ + proved.Fρ * keyTestRate⁻¹ *
        (core F C B + beside v M)) ^ (1 - 1 / 450 : ℝ) + proved.est)) + xb caps (atSign v M)) ^ 2) := by
  have h := IdealKeygen.Strong.hops
  have c := Tamper.Strong.free_le h.low h.turn (AfterKeygen.tableless F C B) p (IdealKeygen.through_core b) (Tamper.Strong.blocks_asks _ _)
  have k := (Actual.premised caps _ _ _ _ ready).signs.2.2.2.2
  have one : 1 ≤ splitFactor := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  refine ((h.rows _).trans ((add_le_add_left c _).trans_eq (add_comm ..))).trans (le_trans ?_ (le_mul_of_one_le_left ?_ one))
  · exact add_le_add_left (le_add_of_nonneg_right k) _
  · exact add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) k) (sq_nonneg _)
/-- The hops down to ideal links. -/
theorem linked_le (h : Hops) (fits : Fits C) : beyond F C B ≤ outer F C B + (1 / 2 ^ 321 + ideal F C B) := by
  have join {s₀ s₁ s₂ o₁ o₂ o₃ t : ℝ} (a : s₀ ≤ o₁ + t + s₁) (k : s₁ ≤ o₂ + o₃ + s₂) : s₀ ≤ o₁ + o₂ + o₃ + (t + s₂) := by linarith
  exact join (h.layered E L kem F C B fits) (stores_le C (caller F C B))
set_option exponentiation.threshold 600 in
/-- The hops from ideal links down to the simulation. -/
theorem ideal_le (h : Hops) {M} (fits : Fits C) (gains : v.Bounds (isOracle F) B) (sends : Sends (isOracle F) B M) :
    1 / 2 ^ 321 + ideal F C B ≤ chances M + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512) + sorted F C B := by
  have join {s₂ s₃ s₄ s₄' s₅ s₆ s₇ s₈ s₉ t₁ t₂ t₃ t₄ y : ℝ} (c : s₂ ≤ s₃) (d : s₃ ≤ s₄ + t₂) (d' : s₄ ≤ s₄') (f : s₄' ≤ s₅ + t₃)
      (f' : s₅ ≤ s₆ + t₄) (p : s₆ ≤ s₇) (m : s₇ ≤ s₈ + y) (z : s₈ ≤ s₉) : t₁ + s₂ ≤ t₁ + t₂ + t₃ + t₄ + y + s₉ := by linarith
  exact join (Keys.derived E L kem F C (caller F C B)).2.2 (Keys.tagged E L kem F C (caller F C B) _ (h.tests E L kem F C B fits M sends))
    (h.flat E L kem F C B fits) (h.coins E L kem F C B fits) (h.new E L kem F C B fits) (h.placed E L kem F C B fits)
    (h.mus E L kem F C B fits v M gains sends) (h.sorted E L kem F C B fits)
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 600 in
theorem le_gained (h : Hops) {ε x e M : _} {p o : ℝ} (above : p ≤ o + (1 / 2 ^ 321 + ideal F C B)) (fit : Fits C) (pos : 0 ≤ ε)
    (right : Correct E ε) (gains : v.Bounds (isOracle F) B) (parts : Commit.Parts (isOracle F) B x e) (sends : Sends (isOracle F) B M)
    (signs : Positive v) (signs' : ∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n)
    (sound : ∀ v M i, Gives (okBelow (okBelow (trueAsk v i.1.rho M))) (Sound v ⟨i.1.rho, M, high i.1.T⟩)
      ((AfterKeygen.toHanded F C).run ((AfterKeygen.control F C).run ((AfterKeygen.toWide F C).run B)) i)) :
    p ≤ gained o ε (upper F C B) (lower F C B) (core F C B + beside v M) v x e M := by
  have μ (S : Commit.Setup) : 0 ≤ Commit.eSeed S := by unfold Commit.eSeed; positivity
  have e0 : 0 ≤ ε + 2 ^ (-194 : ℝ) := add_nonneg pos (by positivity)
  have e1 : 0 ≤ (2 : ℝ) ^ (-1248 : ℝ) := by positivity
  have room : 6 * (128 * (sentWide M + 2) + 2) ≤ Up.own (sentWide M) - 32 * (sentWide M + 2) := by unfold Up.own; omega
  have k : Up.tests (sentWide M) + 1 * (Up.own (sentWide M) - 32 * (sentWide M + 2)) + 1 * (32 * (sentWide M + 2)) =
    Up.tests (sentWide M) + Up.own (sentWide M) := by unfold Up.own; omega
  have fits := AfterKeygen.fits_rosters (E := E) fit
  have pass {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o o' c w m B K n x e}
      (k : Up.Counts L o o' c w m) (s : Sends o B K) (l : w * (K + 2) ≤ n) (u : Commit.Parts o B x e) :=
    (parted _ _ _ _ _).2.2 _ _ _ _ _ _ _ B _ x e k.some k.profile (k.own s l) u
  have k₁ := AfterKeygen.counts_toWide F C; have k₂ := AfterKeygen.counts_control F C; have k₃ := AfterKeygen.counts_toHanded F C
  have k₄ := AfterKeygen.counts_toHeld E C; have k₅ := counts_sharing F C; have k₆ := counts_listing F C
  have k₇ := AfterKeygen.counts_toSign E C
  have s₁ : Sends (onBelow (onBelow Wide.Call.isOra)) ((AfterKeygen.toWide F C).run B) (sentWide M) :=
    fun i => Law.calls_mono (k₁.sent sends i) (by unfold sentWide; omega)
  have r₁ : 8960 * (M + 2) ≤ ownWide M := Nat.mul_le_mul_right _ (by norm_num)
  have g₁ := k₁.gains sends r₁ gains
  have s₂ := k₂.sent s₁; have g₂ := k₂.gains s₁ le_rfl g₁
  have s₃ : Sends (onBelow (onBelow Up.Held.Ask.isOra)) ((AfterKeygen.toHanded F C).run ((AfterKeygen.control F C).run
    ((AfterKeygen.toWide F C).run B))) (Up.tests (sentWide M)) := fun i => Law.calls_mono (k₃.sent s₂ i) (one_mul _).le
  have s₄ : Sends (onBelow (onBelow Up.Held.Call.isOra)) ((AfterKeygen.toHeld E C).run ((AfterKeygen.toHanded F C).run
    ((AfterKeygen.control F C).run ((AfterKeygen.toWide F C).run B)))) (Up.tests (sentWide M) + 2) :=
    fun i => Law.calls_mono (k₄.sent s₃ i) (one_mul _).le
  have sign := sign_le F C B (v := v) (M := M) (fun _ _ _ _ u => signs _ _ _ _ u)
    (k₇.gains s₄ le_rfl (k₄.gains s₃ le_rfl (k₃.gains s₂ le_rfl g₂)))
  have six := Up.Held.hop6 _ _ (Sign.Top.dist engine.toEngine) 128 (2 ^ 32) (2 ^ caps.bits) 4096 ((asks E C).run ((offsets E C).run
    ((guard E C).run ((AfterKeygen.toHanded F C).run ((AfterKeygen.control F C).run ((AfterKeygen.toWide F C).run B)))))) le_rfl
    (Nat.pow_le_pow_right two_pos (by decide)) (by norm_num) le_rfl
  have stored := (h.relayed E L kem F C fits _).trans
    ((h.hop5 E L kem F C fits _ e0 (AfterKeygen.ranged E L C ε pos right) _).trans ((add_comm _ _).trans_le (add_le_add_right (six.trans
      (rpow_le_rpow (mul_nonneg (exp_pos _).le (Sign.chance_nonneg ..))
        (mul_le_mul_of_nonneg_left ((h.known E L kem F C fits _ sound).trans sign) (exp_pos _).le) (by norm_num))) _)))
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
  have join {p o i c y s w u : ℝ} (a : p ≤ o + i) (b : i ≤ c + y + s) (d : s ≤ w) (e : 0 ≤ u) : p ≤ o + c + y + u + w := by linarith
  exact join above (ideal_le F C B h fit gains sends) ((h.mirrors E L kem F C B fit).trans (fold near below (Sign.chance_nonneg ..))) e1

/-! ## The solvers -/
variable (G : Course F (Reply F)) (n : ℕ) (A : Lister F (Reply F))
theorem run_generator : (solvers F C G n).generator.run A =
    (Tamper.Strong.toBlocks drawing).run (AfterKeygen.tableless F C ((front F n).run A)) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (AfterKeygen.Solver.run_tableless F C _)))
set_option exponentiation.threshold 600 in
theorem terms_eq (u f) : (solvers F C G n).terms A (advantage generator) (World.rom.nma65 true) u f = let B := (front F n).run A
    World.rom.msis65 ((solvers F C G n).msis.run A) + f u (upper F C B + lower F C B) (core F C B) := by
  have a : ((front F n).comp (AfterKeygen.Solver.central F C)).run A = _ := (composes ..).trans (AfterKeygen.Solver.run_central F C _)
  have b : ((front F n).comp (AfterKeygen.Solver.freshBlocks F C)).run A = _ := (composes ..).trans (AfterKeygen.Solver.run_fresh F C _)
  have o : (solvers F C G n).opening.run A = _ := (composes ..).trans (congrArg _ a)
  have c : (solvers F C G n).circular.run A = _ := (composes ..).trans (congrArg _ a)
  have l (m) : ((solvers F C G n).lock m).run A = _ := (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ b)))
  have k : (solvers F C G n).forger.run A = _ := (composes ..).trans (congrArg _ b)
  simp only [Solvers.terms, o, c, l, k, run_generator]
  exact congrArg (_ + f u · _) ((add_assoc ..).trans (congrArg _ (add_comm ..)))
theorem outer_eq : (solvers F C G n).outer C A = outer F C ((front F n).run A) := by
  have s : (solvers F C G n).stores.run A = caller F C ((front F n).run A) := composes ..
  have a : ((solvers F C G n).capsules C).run A = _ := (composes ..).trans (congrArg _ s)
  have b (level) : ((solvers F C G n).prf C level).run A = _ := (composes ..).trans (congrArg _ s)
  have c : (solvers F C G n).collision.run A = _ := composes ..
  simp only [Solvers.outer, Solvers.links, a, b, c]
  rfl
theorem generator_asks : Asks ((solvers F C G n).generator.run A ()) (2 ^ 64) := by
  rw [run_generator]; exact Tamper.Strong.blocks_asks _ _

omit A in
theorem success_le_one {α : Type} (win : Win E L kem α) (A) : G.success win A ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one ..)

/-! ## Both bounds, for a run that splits and that lies below ideal links up to o -/
section
variable {F C G n} (h : Hops) {ε : ℝ} {M : ℕ} {o : Lister F (Reply F) → ℝ} (fits : Fits C) (pos : 0 ≤ ε) (right : Correct E ε)
  (split : ∀ A : Lister F (Reply F), (∀ x, Leaves (·.2.2.length ≤ n) (A x)) →
    G.success pointGoal A ≤ World.rom.msis65 ((solvers F C G n).msis.run A) + G.success Strong.beyond ((front F n).run A))
  (above : ∀ A, 0 ≤ o A ∧ G.success Strong.beyond ((front F n).run A) ≤ o A + (1 / 2 ^ 321 + ideal F C ((front F n).run A)))
  {x : Generator.Blocks.Teller → ℝ} {y : Ladder.KeyOnly .rom → ℝ} (u : x ∈ generatorTerms) (f : ∀ B, World.rom.nma65 true B ≤ y B)
include h fits pos right split above u f
attribute [local irreducible] Law.Calls Layer.run solvers in
set_option exponentiation.threshold 600 in
theorem classical_le {A : Lister F (Reply F)} {qH} (b : Bounded (isOracle F) A qH M n) :
    G.success pointGoal A ≤ (solvers F C G n).terms A x y (o A) (bound (calls (qH + 11 * n) M) ε) := by
  have one := Front.single_generated F
  have sends : Sends (isOracle F) A M := fun x => (b x).2.1
  have gains : (Gains.counted (qH + 11 * n)).Bounds (isOracle F) ((front F n).run A) := Front.counted_front n one sends fun x => (b x).1
  have main := le_gained F C _ h (above A).2 fits pos right gains ((parted _ _ _ _ _).1 _ _ gains) (Front.sends_front n one sends)
    (counted_signs _).1 (counted_signs _).2 (h.sounds E L kem F C n A)
  obtain ⟨-, r, l, c⟩ := signs F C ((front F n).run A)
  have low := classical_fold (success_le_one ..) (above A).1 pos r l rfl c (counted_beside _ M) main
  refine le_trans ?_ ((solvers F C G n).rises A u f (generator_asks F C G n A) (Top.calls_nonneg _ M) pos _).1
  rw [terms_eq]
  exact (split A fun x => (b x).2.2).trans (add_le_add_right low _)
attribute [local irreducible] Law.Calls Layer.run solvers in
set_option exponentiation.threshold 600 in
theorem quantum_le {B : QuantumLister F (Reply F)} {q d k} (b : QuantumBounded (isOracle F) B q d k M n) : G.success pointGoal B.shadow ≤
    (solvers F C G n).terms B.shadow x y (o B.shadow) (quantumBound (d * q + calls (q + (k + 11 * n)) M) ε) := by
  have one := Front.single_generated F
  have sends : Sends (isOracle F) B.shadow M := fun x => (b.2 x).1
  obtain ⟨gains, parts⟩ := Front.mixed_front n one sends (Mixed.meets _ _ _ _ _ B q d k b.1).1 (Mixed.meets _ _ _ _ _ B q d k b.1).2
  have main := le_gained F C _ h (above B.shadow).2 fits pos right gains parts (Front.sends_front n one sends) (mixed_signs ..).1
    (mixed_signs ..).2 (h.sounds E L kem F C n _)
  obtain ⟨-, r, l, c⟩ := signs F C ((front F n).run B.shadow)
  have low := quantum_fold (success_le_one ..) (above _).1 pos r l rfl c (mixed_beside q d _ M) main
  refine le_trans ?_ ((solvers F C G n).rises _ u f (generator_asks F C G n _)
    (add_nonneg (by positivity) (Top.calls_nonneg _ M)) pos _).2
  rw [terms_eq]
  exact (split _ fun x => (b.2 x).2).trans (add_le_add_right low _)
end

/-! ## The claims -/
section
omit G A
variable {F C}
theorem real_above (h : Hops) (fits : Fits C) (A) : 0 ≤ (onReal F C n).outer C A ∧ (course F C Opens).success Strong.beyond ((front F n).run A) ≤
    (onReal F C n).outer C A + (1 / 2 ^ 321 + ideal F C ((front F n).run A)) := by
  rw [outer_eq]; exact ⟨(signs F C _).1, linked_le F C _ h fits⟩
end
variable (h : Hops) {x : Generator.Blocks.Teller → ℝ} {y : Ladder.KeyOnly .rom → ℝ}
include h
theorem both_with (u : x ∈ generatorTerms) (f : ∀ B, World.rom.nma65 true B ≤ y B) : UnforgeableWith x y ∧ QuantumUnforgeableWith x y :=
  ⟨fun E L kem F C _ _ _ _ n fits pos right b =>
    classical_le h fits pos right (h.split E L kem F C n) (real_above n h fits) u f b,
  fun E L kem F C _ _ _ _ _ _ n fits pos right b => quantum_le h fits pos right (h.split E L kem F C n) (real_above n h fits) u f b⟩
theorem unforgeable_of : Unforgeable := (both_with h (.inl rfl) fun _ => le_rfl).1
theorem quantumUnforgeable_of : QuantumUnforgeable := (both_with h (.inl rfl) fun _ => le_rfl).2
theorem fromStandard_of : FromStandard := fun _ u => ⟨fun _ v => both_with h u (Top.key_term v),
  fun passes pre S low high => (both_with h u fun B => Graupel.Ending.toStock B passes pre S low high).1⟩
theorem ideal_of : Ideal := fun kem E L F C _ _ n fits pos right _ u => by
  have above (A : Lister F (Reply F)) : (0 : ℝ) ≤ 0 ∧ (linked F C Opens).success Strong.beyond ((front F n).run A) ≤
      0 + (1 / 2 ^ 321 + ideal F C ((front F n).run A)) :=
    ⟨le_rfl, (h.linked E L kem F C _).trans_le ((le_add_of_nonneg_left (by positivity)).trans_eq (zero_add _).symm)⟩
  refine ⟨fun y v A _ b => classical_le (o := fun _ => 0) h fits pos right (h.idealSplit E L kem F C n) above u ?_ b,
    fun y v B _ _ _ b => quantum_le (o := fun _ => 0) h fits pos right (h.idealSplit E L kem F C n) above u (Top.key_term v) b⟩
  obtain v | ⟨passes, pre, S, low, high, rfl⟩ := v
  exacts [Top.key_term v, fun B => Graupel.Ending.toStock B passes pre S low high]
theorem shown_of : Shown := fun _ => ideal_of h _
theorem linked_of : Linked := fun E L kem F C n A fits short => (h.split E L kem F C n A short).trans
  (add_le_add_right (((real_above n h fits A).2).trans_eq (by rw [h.linked]; rfl)) _)
end Graupel.Reshare.Strong.Generated
