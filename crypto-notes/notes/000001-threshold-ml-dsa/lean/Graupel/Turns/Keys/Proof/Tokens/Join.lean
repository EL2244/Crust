import Graupel.Proof.StrongCorollaries
import Graupel.Turns.Keys.Proof.Counts
import Graupel.Turns.Keys.Proof.Tokens.LowerCounts
import Graupel.Turns.Whole.Proof.Corollaries
import Graupel.Turns.Whole.Proof.Pass.Join
/-! # After key generation, Graupel with tokens: the hops joined -/
noncomputable section
namespace Graupel.Turns.Keys.WithTokens
open Classical Finset Function Common Common.Threshold Common.Hop Real
open Graupel.Proof Graupel.Proof.Hops Graupel.Proof.Two Graupel.Proof.Two.Whole.Wide
open Graupel.Proof.Up (tests xa ea)
open Graupel.Proof.Actual (proved)
open Graupel.Proof.Mixed (mixed part)
open Graupel.Proof.Sign (phi eCell eTau eName eSeed eSmooth eApart gap six phi_nonneg Positive)
open Graupel.Proof.Sign.Tokens (eToken eMask flag)
open Graupel.Tamper (ora)
open Graupel.Tamper.Release (Opens)
open Graupel.Turns.Whole (tokensBound quantumTokensBound)
variable (h : Hops) {o : Origin} {v : Gains}
include h
set_option exponentiation.threshold 600 in
/-- The game with no table, bounded by the lock's module-LWE, the generator and key-only forgery. -/
theorem core_le (B) (p : Positive v) (b : ∀ r, v.Bounds ora ((toCore o).run ((toTokens o r).run ((ownMasks o).run B))))
    (few : ∀ i, Leaves Key.Hinted (fresh o none ((ownMasks o).run B) i)) :
    let X := (toCore o).run ((toTokens o flag).run ((ownMasks o).run B))
    Game.chance (tableFree o) X ≤ (√(Sign.Tokens.eb caps v + (Lock.advantages (Sign.setup caps engine) ((toLock o).run ((toInner o).run X)) +
      gap (Sign.blocks engine.toEngine) ((toBlocks o).run X ())) + caps.tries * eToken + phi ^ caps.tries * (proved.CG *
      (proved.eγ + proved.Fρ * keyTestRate⁻¹ * (2 ^ (1.21 : ℝ) * World.rom.nma65 true ((toForger o).run (fresh o none ((ownMasks o).run B))) +
        (3 * v.freshE 1 (Sign.own caps) caps.tries eCell + 2 ^ 14 * v.freshX 1 (Sign.own caps) caps.tries eCell ^ 2 +
          (max 0 (v.search 1 (Sign.own caps) (1 / 2 ^ 512)) + 1 / 2 ^ 198)))) ^ (1 - 1 / 450 : ℝ) + proved.est)) +
      Sign.Tokens.xb caps v) ^ 2 := by
  intro X
  obtain ⟨cg, es, -⟩ := (Actual.premised caps _ _ _ _ ready).signs
  have a12 := h.hop12 o X v p (b flag)
  have a7 := chains.1 _ _ _ (h.hop7 o ((toInner o).run X))
  have a8 := h.hop8 o _ _ (through_inner o (b flag))
  have a9 := h.hop9 o _ _ p.under (through_inner o (b flag))
  have a16 := chains.1 _ _ _ (h.raised o ((ownMasks o).run B))
  have a10 := chains.1 _ _ _ (h.hidden o B)
  obtain ⟨y0, u⟩ := h.ending o _ _ p.under (through_inner o (b none)) few
  simp only [Gains.under, max_self, mul_zero, add_zero] at a8 a9 y0 u
  have a13 := chains.1 _ _ _ u
  have s (μ : ℝ) (m : ℕ) (h : 0 ≤ μ) := p 1 (Sign.own caps) m μ h
  have ⟨_, e1, _⟩ := s eTau caps.blocks (by unfold eTau; positivity)
  have ⟨_, e2, _⟩ := s eName caps.blocks (by unfold eName; positivity)
  have ⟨x3, e3, _⟩ := s eCell caps.tries (by unfold eCell; positivity)
  have ⟨x4, e4, _⟩ := s Lock.mass caps.tries (by unfold Lock.mass; positivity)
  have e5 : 0 ≤ (caps.tries + caps.tries) * eSeed := by unfold eSeed; positivity
  have g3 : 0 ≤ gap (Sign.blocks engine.toEngine) ((toBlocks o).run X ()) := abs_nonneg _
  have g4 : 0 ≤ Lock.advantages (Sign.setup caps engine) ((toLock o).run ((toInner o).run X)) := sum_nonneg fun _ _ => abs_nonneg _
  have m1 : 0 ≤ eSmooth := by unfold eSmooth; positivity
  have m2 : 0 ≤ eApart := by unfold eApart; positivity
  have m3 : 0 ≤ caps.tries * eToken := by unfold eToken; positivity
  have tail := mul_nonneg (pow_nonneg phi_nonneg caps.tries) (add_nonneg (mul_nonneg cg (rpow_nonneg y0 (1 - 1 / 450))) es)
  have two {x : ℝ} (h : 0 ≤ x) : 0 ≤ 2 * x := mul_nonneg zero_le_two h
  have a11 := Sign.join a16 a10 (Sign.chance_nonneg _ _) (Sign.chance_nonneg _ _) m3 e5 le_rfl
  have j := six a12 a7 a8 a9 a11 a13 (Sign.chance_nonneg _ _) (Sign.chance_nonneg _ _) (Sign.chance_nonneg _ _)
    (Sign.chance_nonneg _ _) (Sign.chance_nonneg _ _) tail (add_nonneg (add_nonneg (two e1) e2) g3) (add_nonneg m1 m2) e3
    (add_nonneg (two e4) g4) (add_nonneg m3 e5) m1 x3 (two x4) (add_nonneg le_rfl le_rfl)
  refine le_of_le_of_eq (chains.2.2.2 _ _ _ _ (Sign.chance_nonneg _ _) (chains.2.2.1 _ _ _ _ (Sign.Tokens.xb caps v) _ 0 ?_ ?_ j))
    (by rw [add_zero])
  · unfold Sign.Tokens.eb fresh; linarith
  · unfold Sign.Tokens.xb; linarith
variable {E : Evaluator} {F : Whole.Primitives E} {Z : Whole.Sizes} {C : Finset Party} {A : Forger F Z o}
omit h in
variable (F Z o C A) in
/-- The terms on the table. -/
def onTable : ℝ := advantage (openingLwe o) ((opening F Z o C).run A ()) + advantage (circular o) ((circling F Z o C).run A ())
omit h in
variable (F Z o C A) in
set_option exponentiation.threshold 600 in
/-- The terms on the lock and the generator. -/
def offTable : ℝ := ∑ m, advantage lockLwe ((locking F Z o C m).run A ()) + advantage generator ((generating F Z o C).run A ())
omit h in
theorem run_opening : (opening F Z o C).run A = (toOpening o).run (signing F Z o C A flag) :=
  (composes ..).trans (congrArg _ (run_carried ..))
omit h in
theorem run_circling : (circling F Z o C).run A = (toCircular o).run (signing F Z o C A flag) :=
  (composes ..).trans (congrArg _ (run_carried ..))
omit h in
theorem run_forging : (forging F Z o C).run A = (toForger o).run (fresh o none ((ownMasks o).run (central F Z o C A))) :=
  (composes ..).trans (congrArg _ (run_fresh ..))
omit h in
theorem run_generating : (generating F Z o C).run A = (toBlocks o).run ((toCore o).run (signing F Z o C A flag)) :=
  (composes ..).trans (congrArg _ (run_tableless ..))
omit h in
theorem run_locking (m) : (locking F Z o C m).run A = (Lock.reduction (Sign.setup caps engine) m).run
    ((toLock o).run ((toInner o).run ((toCore o).run (signing F Z o C A flag)))) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (run_fresh ..))))
omit h in
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 600 in
theorem off_eq : offTable o F Z C A =
    Lock.advantages (Sign.setup caps engine) ((toLock o).run ((toInner o).run ((toCore o).run (signing F Z o C A flag)))) +
      gap (Sign.blocks engine.toEngine) ((toBlocks o).run ((toCore o).run (signing F Z o C A flag)) ()) := by
  simp only [offTable, run_locking, run_generating]
  exact congrArg₂ (· + ·) (sum_congr rfl fun m _ => lock_eq (lock_asks _ m _)) (generator_eq (blocks_asks o _))
omit h in
theorem on_eq : onTable o F Z C A = advantage (openingLwe o) ((toOpening o).run (signing F Z o C A flag) ()) +
    advantage (circular o) ((toCircular o).run (signing F Z o C A flag) ()) := by
  simp only [onTable, run_opening, run_circling]
omit h in
theorem core_eq (y) : core F Z o C y A = 2 ^ (1.21 : ℝ) * y ((toForger o).run (fresh o none ((ownMasks o).run (central F Z o C A)))) := by
  rw [core, run_forging]
attribute [local irreducible] Law.Calls Leaves in
set_option exponentiation.threshold 600 in
theorem tokens_le {M} (p : Positive (Whole.atSign v M)) (b : ∀ r, (Whole.atSign v M).Bounds (onBelow ora) (signing F Z o C A r)) :
    Game.chance (tokens o) (central F Z o C A) ≤ splitFactor * (eMask + (onTable o F Z C A + proved.eK +
      (√(Sign.Tokens.eb caps (Whole.atSign v M) + offTable o F Z C A + caps.tries * eToken + phi ^ caps.tries *
        (proved.CG * (proved.eγ + proved.Fρ * keyTestRate⁻¹ * (core F Z o C (World.rom.nma65 true) A + Whole.beside v M)) ^
          (1 - 1 / 450 : ℝ) + proved.est)) + Sign.Tokens.xb caps (Whole.atSign v M)) ^ 2)) := by
  unfold Whole.beside Whole.looping
  generalize Whole.atSign v M = u at p b ⊢
  have low := core_le h (central F Z o C A) p.under (fun r => through_core o (b r))
    (hinted_inner o (core_hinted o (hinted_signing F Z o C A)))
  have e : Sign.Tokens.xb caps (u.under (max · 1) 0) = Sign.Tokens.xb caps u ∧
      Sign.Tokens.eb caps (u.under (max · 1) 0) = Sign.Tokens.eb caps u := by
    simp only [Sign.Tokens.xb, Sign.Tokens.eb, Gains.under, max_self, mul_zero, add_zero, and_self]
  dsimp only at low
  rw [e.1, e.2] at low
  simp only [Gains.under, max_self, mul_zero, add_zero] at low
  rw [off_eq, on_eq, core_eq (World.rom.nma65 true)]
  unfold signing
  generalize central F Z o C A = B at low ⊢
  exact ((h.masked o _).trans ((h.carried o _).trans (add_le_add_left ((h.rows o _).trans
    (mul_le_mul_of_nonneg_left ((add_le_add_left low _).trans_eq (add_comm ..)) (sq_nonneg _))) _))).trans Whole.under_split
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 600 in
theorem ideal_le {ε x e M} {a b : ℝ} (top : a ≤ b + 1 / 2 ^ 257 + (ideal F Z o C false).chance A) (fit : Z.Fit) (few : #C ≤ Z.f) (pos : 0 ≤ ε) (right : o.Correct E ε)
    (gains : v.Bounds (isOracle o) A) (parts : Commit.Parts (isOracle o) A x e) (sends : Sends (isOracle o) A M)
    (signs : Positive v) (signs' : ∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n) : a ≤
      Whole.Pass.gained Z.N b ε (onTable o F Z C A) (offTable o F Z C A) (core F Z o C (World.rom.nma65 true) A) v x e M := by
  have μ (S : Commit.Setup) : 0 ≤ Commit.eSeed S := by unfold Commit.eSeed; positivity
  have e0 : 0 ≤ ε + 2 ^ (-194 : ℝ) := add_nonneg pos (by positivity)
  have e1 : 0 ≤ (2 : ℝ) ^ (-1248 : ℝ) := by positivity
  have fits := fits (E := E) Z C fit few
  have pass {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o o' c w m B K n x e}
      (k : Up.Counts L o o' c w m) (s : Sends o B K) (l : w * (K + 2) ≤ n) (u : Commit.Parts o B x e) :=
    (Commit.parted _ _ _ _ _).2.2 _ _ _ _ _ _ _ B _ x e k.some k.profile (k.own s l) u
  have k₁ := counts_toWide F Z o C; have k₂ := counts_control F Z o C; have k₃ := counts_toHanded F Z o C
  have k₄ := counts_toHeld E Z o C; have k₅ := counts_shares F Z o C; have k₆ := counts_listing F Z o C; have k₇ := counts_toSign E Z o C
  have s₁ : Sends (below₂ Tokens.Call.isOra) ((toWide F Z o C).run A) (sentWide M) :=
    fun i => Law.calls_mono (k₁.sent sends i) (by unfold sentWide; omega)
  have g₁ := k₁.gains (n := ownWide M) sends (by unfold ownWide; omega) gains
  have s₂ := k₂.sent s₁; have g₂ := k₂.gains s₁ le_rfl g₁
  have s₃ : Sends _ _ (tests (sentWide M)) := fun i => Law.calls_mono (light F Z o C s₁ i) (by unfold tests; omega)
  have s₄ : Sends _ _ (tests (sentWide M) + 2) := fun i => Law.calls_mono (k₄.sent s₃ i) (one_mul _).le
  have s₅ : Sends _ _ (tests (sentWide M) + 4) := fun i => Law.calls_mono (k₇.sent s₄ i) (one_mul _).le
  have s₆ : Sends _ _ (tests (sentWide M) + 4) := fun i => Law.calls_mono (sends_masks o s₅ i) (one_mul _).le
  have g₆ := (counts_ownMasks o).gains (n := 0) s₅ (zero_mul _).le (k₇.gains s₄ le_rfl (k₄.gains s₃ le_rfl (k₃.gains s₂ le_rfl g₂)))
  have sign := tokens_le h (A := A) (C := C) (v := v) (M := M) (fun _ _ _ _ u => signs _ _ _ _ u)
    fun r => (counts_toTokens o r).gains (n := tests (sentWide M) + 6) s₆ (by omega) g₆
  have six := Up.Held.hop6 _ _ (Sign.Top.dist engine.toEngine) Z.N 0 (2 ^ caps.bits) 4096 ((asks E Z o C).run ((offsets E Z o C).run
    ((guard E Z o C).run ((toHanded F Z o C).run ((control F Z o C).run ((toWide F Z o C).run A)))))) fit.2.2.2
    (Nat.pow_le_pow_right two_pos (by decide)) (by norm_num) le_rfl
  have stored := (h.relayed E F Z o C fits _ (h.avoids E F Z o C A fit few)).trans
    ((h.hop5 E F Z o C fits _ e0 (h.ranged E Z o C ε pos right) _).trans ((add_comm _ _).trans_le (add_le_add_right (six.trans
      (rpow_le_rpow (mul_nonneg (exp_pos _).le (Sign.chance_nonneg ..))
        (mul_le_mul_of_nonneg_left ((h.known E F Z o C fits _).trans sign) (exp_pos _).le) (by norm_num))) _)))
  have below := (h.waits E F Z o C fits _).trans <| (Up.Pad.uniform (Tokens.pads _ (links F Z C))
    (fun x y e => Tokens.names engine _ _ x y (congrArg Prod.snd e)) _).trans <| (h.agrees E F Z o C fits _).trans <|
      (Moment.renames.2 _ _ Up.Tokens.Draws.dist _).le.trans <| (h.fresh E F Z o C fits _).trans stored
  have room : 6 * (128 * (sentWide M + 2) + 2) ≤ Up.own (sentWide M) - 32 * (sentWide M + 2) := by unfold Up.own; omega
  have k : tests (sentWide M) + 1 * (Up.own (sentWide M) - 32 * (sentWide M + 2)) + 1 * (32 * (sentWide M + 2)) =
    tests (sentWide M) + Up.own (sentWide M) := by unfold Up.own; omega
  have near := Commit.bound (Up.seals caps engine.toEngine) _ (tests (sentWide M)) _ _ _ (Up.calls_narrow (fun y hy => by
      cases y <;> first | rfl | cases hy) (Law.calls_mono (k₅.sent (k₆.sent s₁) ()) (one_mul _).le))
    (k₅.gains (k₆.sent s₁) room (k₆.gains s₁ le_rfl g₁)) (pass k₅ (k₆.sent s₁) room (pass k₆ s₁ le_rfl
      (pass k₁ (n := ownWide M) sends (by unfold ownWide; omega) parts)))
    (signs _ _ 0 _ (μ _)).2.2.2 (signs' _ _).1 (signs' _ _).2
  simp only [Gains.under, id_eq, k] at near
  have fold {a l b x e : ℝ} (near : Common.Near a l x e) (below : l ≤ b) (a0 : 0 ≤ a) : a ≤ (√(b + e) + x) ^ 2 :=
    chains.2.2.2 _ _ _ _ a0 (chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left below _) le_rfl near)
  have wide := fold near below (Sign.chance_nonneg ..)
  have a₂ := h.mus E F Z o C A fit few _ M gains sends
  have a₃ := h.mirrors E F Z o C A fit few
  refine le_trans ?_ (add_le_add_right wide _)
  linarith
omit h in
theorem signs : 0 ≤ outer F Z o C A ∧ 0 ≤ onTable o F Z C A ∧ 0 ≤ offTable o F Z C A ∧ 0 ≤ core F Z o C (World.rom.nma65 true) A ∧
    machinery F Z o C (advantage generator) A = onTable o F Z C A + offTable o F Z C A + 2 ^ (-131.9 : ℝ) ∧
    chance F Z o C Opens (Whole.Pass.clean F Z) A ≤ 1 :=
  ⟨add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg, add_nonneg (abs_nonneg _) (abs_nonneg _),
    add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _), mul_nonneg (rpow_nonneg zero_le_two _) ENNReal.toReal_nonneg,
    by unfold machinery onTable offTable; ring, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one ..)⟩
omit h in
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 600 in
/-- The bounds rise to the other terms, and by ε at least from ε to the error of the count. -/
theorem rises {x y} (u : x ∈ generatorTerms) (f : ∀ B, World.rom.nma65 true B ≤ y B) {n ε a : ℝ} (n0 : 0 ≤ n) (e : 0 ≤ ε) (c : Count) :
    let m := machinery F Z o C (advantage generator) A; let k := core F Z o C (World.rom.nma65 true) A
    tokensBound n ε a m k + (c.error ε - ε) ≤ tokensBound n (c.error ε) a (machinery F Z o C x A) (core F Z o C y A) ∧
    quantumTokensBound n ε a m k + (c.error ε - ε) ≤ quantumTokensBound n (c.error ε) a (machinery F Z o C x A) (core F Z o C y A) := by
  intro m k
  obtain ⟨-, r, l, c0, s, -⟩ := signs (A := A) (C := C)
  have more : ε ≤ c.error ε := by cases c <;> simp only [Count.error] <;> linarith
  have g := Top.generator_term u ((generating F Z o C).run A ()) (run_generating (A := A) ▸ blocks_asks o _)
  have up := Whole.rises (o := a) (b := m) (b' := machinery F Z o C x A) n0 (e.trans more)
    ((add_nonneg (add_nonneg r l) (by positivity)).trans_eq s.symm) c0 (by unfold m machinery; linarith)
    (mul_le_mul_of_nonneg_left (f _) (by positivity) : k ≤ core F Z o C y A)
  refine ⟨le_trans (by unfold tokensBound; linarith) up.1, le_trans ?_ up.2⟩
  unfold quantumTokensBound
  dsimp only
  have w : 0 ≤ (2 : ℝ) ^ (-193 : ℝ) + (1.048 * (√(m + rejection k) + √(n / 2 ^ 315)) ^ 2) ^ (4095 / 4096 : ℝ) := by positivity
  have z : 0 ≤ √(n / 2 ^ 316) + n / 2 ^ 250 := by positivity
  rw [add_assoc ε, add_assoc (c.error ε), add_assoc (√_), add_assoc (√_)]
  generalize (2 : ℝ) ^ (-193 : ℝ) + _ = t at w ⊢
  generalize √(n / 2 ^ 316) + n / 2 ^ 250 = z' at z ⊢
  have le := sqrt_le_sqrt (add_le_add_left more t)
  nlinarith [sq_sqrt (add_nonneg e w), sq_sqrt (add_nonneg (e.trans more) w), mul_le_mul_of_nonneg_right le z]
set_option exponentiation.threshold 600 in
theorem unforgeable_of (counts : WithTokens.Counts) (approvals : Approvals) : Unforgeable :=
  fun o c x u y v E F Z C ε A qH M fit few pos right b => by
  have f : ∀ B, World.rom.nma65 true B ≤ y B := v.elim Top.key_term fun ⟨L, pre, S, low, high, e⟩ B =>
    e ▸ Graupel.Ending.toStock B L pre S low high
  have gains : (Gains.counted qH).Bounds (isOracle o) A := (Hop.Pass.meets _ _ _ _ _).1 A qH fun x => (b x).1
  have main := ideal_le h (h.outer E F Z o C A fit few) fit few pos right gains ((Commit.parted _ _ _ _ _).1 A _ gains)
    (fun x => (b x).2) (fun _ _ _ _ _ => by simp only [Gains.counted]; refine ⟨le_rfl, ?_, le_rfl, ?_⟩ <;> positivity)
    fun k n => ⟨le_rfl, by
      have := pairs_nonneg (k * qH + n); push_cast at this; simp only [Gains.counted]; positivity⟩
  obtain ⟨o0, r, l, c0, s, one⟩ := signs (A := A) (C := C)
  have clean := s ▸ Whole.Pass.classical_fold one o0 fit.2.2.2 pos r l c0 main
  have split := h.split E F Z o C A fit few
  have count := counts E F Z o C c ε A pos right
  have up := (rises (A := A) (C := C) (a := outer F Z o C A) u f (Whole.calls_pos qH M) pos c).1
  obtain ⟨some, none⟩ := approvals E F Z o C _ A Opens
  have some := some qH M b
  intro bound
  refine ⟨?_, fun no => ?_⟩
  · dsimp only [bound, tokensBound] at clean split up ⊢; linarith
  · have := none no; dsimp only [bound] at split up ⊢; linarith
set_option exponentiation.threshold 600 in
theorem quantum_of (counts : WithTokens.Counts) : QuantumUnlessBarred := fun o c x u y v E F Z C ε B q d k M fit few pos right cap b => by
  intro A
  have main := ideal_le (A := A) h (h.outer E F Z o C A fit few) fit few pos right (Mixed.meets _ _ _ _ _ B q d k cap).1 (Mixed.meets _ _ _ _ _ B q d k cap).2 b
    (fun _ _ _ _ _ => by simp only [mixed, Gains.quantum]; refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity)
    fun _ _ => ⟨by unfold Mixed.part Mixed.factor; positivity, le_rfl⟩
  obtain ⟨o0, r, l, c0, s, one⟩ := signs (A := A) (C := C)
  have clean := s ▸ Whole.Pass.quantum_fold one o0 fit.2.2.2 pos r l c0 main
  have split := h.split E F Z o C A fit few
  have count := counts E F Z o C c ε A pos right
  have up := (rises (A := A) (C := C) (a := outer F Z o C A) (n := d * q + Whole.calls (q + k) M) u (Top.key_term v)
    (add_nonneg (by positivity) (Whole.calls_pos ..)) pos c).2
  dsimp only at split up
  linarith
end Graupel.Turns.Keys.WithTokens
