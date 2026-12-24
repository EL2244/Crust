import Graupel.Turns.Keys.Proof.Tokens.Five
import Graupel.Turns.Keys.Proof.Tokens.Join
import Graupel.Turns.Keys.Strong.Proof.Front
import Graupel.Turns.Keys.Strong.Proof.Tokens.Fold
import Graupel.Turns.Keys.Strong.Proof.Tokens.Plan
/-! # After key generation, the strong forms with tokens: the hops joined -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Tokens
open Classical Finset Function Common Common.Threshold Common.Hop Real
open Graupel.Proof Graupel.Proof.Hops Graupel.Proof.Hops.Tool Graupel.Proof.Two
open Graupel.Proof.Up (tests xa ea)
open Graupel.Proof.Actual (proved)
open Graupel.Proof.Mixed (mixed part)
open Graupel.Proof.Sign (phi eCell eTau eName eSeed eSmooth eApart gap six phi_nonneg Positive)
open Graupel.Proof.Sign.Tokens (eToken eMask flag)
open Graupel.Tamper.Release (Opens)
open Graupel.Turns.Whole (tokensBound quantumTokensBound)
open WithTokens (toCore toInner signing below₂ through_core through_inner)
/-- The counts that other files prove. -/
structure Tallies : Prop where
  listing : ∀ (E : Evaluator) (F : Whole.Primitives E) Z o C, Up.Counts (listing F Z o C) (below₂ Whole.Wide.Tokens.Call.isOra)
    (below₂ Whole.Wide.Tokens.Op.isOra) id 32 128
  shares : ∀ (E : Evaluator) (F : Whole.Primitives E) Z o C,
    Up.Counts (shares F Z o C) (below₂ Whole.Wide.Tokens.Op.isOra) Commit.Call.isOra id 6 1
  blocks : ∀ o up B, Asks ((toBlocks o up).run B ()) (2 ^ 64)
variable (h : Hops) (g : LowHops) (t : Tallies) {o : Origin} {v : Gains}
include h g in
set_option exponentiation.threshold 600 in
/-- The game with no table, bounded by the lock's module-LWE, the generator and key-only forgery. -/
theorem core_le (B) (p : Positive v) (b : ∀ r, v.Bounds Tamper.ora ((toCore o).run ((toTokens o r).run ((ownMasks o).run B)))) :
    let X := (toCore o).run ((toTokens o flag).run ((ownMasks o).run B))
    Game.chance (tableFree o (· = flag)) X ≤ (√(Sign.Tokens.eb caps v +
      (Lock.advantages (Sign.setup caps engine) ((toLock o (· = flag)).run ((toInner o).run X)) +
      gap (Sign.blocks engine.toEngine) ((toBlocks o (· = flag)).run X ())) + caps.tries * eToken + phi ^ caps.tries * (proved.CG *
      (proved.eγ + proved.Fρ * keyTestRate⁻¹ * (2 ^ (1.21 : ℝ) * World.rom.nma65 true ((toForger o).run (fresh o none ((ownMasks o).run B))) +
        (3 * v.freshE 1 (OneMore.own caps + 2) caps.tries eCell + 2 ^ 14 * v.freshX 1 (OneMore.own caps + 2) caps.tries eCell ^ 2 +
          (max 0 (v.search 1 (Sign.own caps) (1 / 2 ^ 512)) + (1 / 2 ^ 198 + 1 / 2 ^ 300))))) ^ (1 - 1 / 450 : ℝ) + proved.est)) +
      Sign.Tokens.xb caps v) ^ 2 := by
  intro X
  obtain ⟨cg, es, -, fρ, -⟩ := (Actual.premised caps _ _ _ _ ready).signs
  have a12 := g.hop12 o (· = flag) X v p (b flag)
  have a7 := chains.1 _ _ _ (g.hop7 o (· = flag) ((toInner o).run X))
  have a8 := g.hop8 o (· = flag) _ _ (through_inner o (b flag))
  have a9 := g.hop9 o (· = flag) _ _ p.under (through_inner o (b flag))
  have a16 := chains.1 _ _ _ (h.raised o ((ownMasks o).run B))
  have a10 := chains.1 _ _ _ (h.hidden o B)
  have y := g.ending o _ _ p.under (through_inner o (b none))
  simp only [Gains.under, max_self, mul_zero, add_zero] at a8 a9 y
  have n0 : 0 ≤ World.rom.nma65 true ((toForger o).run ((toInner o).run ((toCore o).run ((toTokens o none).run ((ownMasks o).run B))))) :=
    ENNReal.toReal_nonneg
  have r0 : 0 ≤ keyTestRate⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  have y' := y.trans (le_of_le_of_eq (add_le_add_left (LastMessage.unseen_fold n0
    (p _ _ _ _ (by unfold eCell; positivity)).2.1) _) (add_assoc ..))
  have u := (g.hop15 o _).trans (add_le_add_right (mul_le_mul_of_nonneg_left y' (mul_nonneg fρ r0)) _)
  have y0 := (Sign.chance_nonneg ..).trans u
  have a13 := chains.1 _ _ _ ((g.hop13 o _).trans (add_le_add_left (mul_le_mul_of_nonneg_left
    ((g.hop14 o _).trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (Sign.chance_nonneg ..) u (by norm_num)) cg) _)) (pow_nonneg phi_nonneg _)) _))
  have s (μ : ℝ) (m : ℕ) (h : 0 ≤ μ) := p 1 (Sign.own caps) m μ h
  have ⟨_, e1, _⟩ := s eTau caps.blocks (by unfold eTau; positivity)
  have ⟨_, e2, _⟩ := s eName caps.blocks (by unfold eName; positivity)
  have ⟨x3, e3, _⟩ := s eCell caps.tries (by unfold eCell; positivity)
  have ⟨x4, e4, _⟩ := s Lock.mass caps.tries (by unfold Lock.mass; positivity)
  have e5 : 0 ≤ (caps.tries + caps.tries) * eSeed := by unfold eSeed; positivity
  have g3 : 0 ≤ gap (Sign.blocks engine.toEngine) ((toBlocks o (· = flag)).run X ()) := abs_nonneg _
  have g4 : 0 ≤ Lock.advantages (Sign.setup caps engine) ((toLock o (· = flag)).run ((toInner o).run X)) :=
    sum_nonneg fun _ _ => abs_nonneg _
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
  · unfold Sign.Tokens.eb WithTokens.fresh; linarith
  · unfold Sign.Tokens.xb; linarith
variable {E : Evaluator} {F : Whole.Primitives E} {Z : Whole.Sizes} {C : Finset Party} {α : Type}
  {P : Layer (Whole.Given E) (Reply o (Whole.Moves F Z) Shift) α (Whole.Given E) (Reply o (Whole.Moves F Z) Shift) (Forgery Crew.types)}
  {A : Caller F Z o α}
theorem run_carried (r) : (carried F Z o C P r).run A = signing F Z o C (P.run A) r :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ ((composes ..).trans
    (congrArg _ ((composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (composes ..))))))))))))
theorem run_tableless (r) : (tableless F Z o C P r).run A = (toCore o).run (signing F Z o C (P.run A) r) :=
  (composes ..).trans (congrArg _ (run_carried r))
theorem run_fresh (r) : (freshBlocks F Z o C P r).run A = (toInner o).run ((toCore o).run (signing F Z o C (P.run A) r)) :=
  (composes ..).trans (congrArg _ (run_tableless r))
theorem run_keyed : (keyed F Z o C P).run A = (WithTokens.toPairPrf F Z o C (beyond F Z)).run (P.run A) := composes ..
theorem run_colliding : (colliding F Z o C P).run A = (WithTokens.toCollision F Z o C).run (P.run A) := composes ..
theorem run_opening : (opening F Z o C P).run A = (toOpening (· = flag) o).run (signing F Z o C (P.run A) flag) :=
  (composes ..).trans (congrArg _ (run_carried _))
theorem run_circling : (circling F Z o C P).run A = (toCircular (· = flag) o).run (signing F Z o C (P.run A) flag) :=
  (composes ..).trans (congrArg _ (run_carried _))
theorem run_generating : (generating F Z o C P).run A = (toBlocks o (· = flag)).run ((toCore o).run (signing F Z o C (P.run A) flag)) :=
  (composes ..).trans (congrArg _ (run_tableless _))
theorem run_locking (m) : (locking F Z o C P m).run A = (Lock.reduction (Sign.setup caps engine) m).run
    ((toLock o (· = flag)).run ((toInner o).run ((toCore o).run (signing F Z o C (P.run A) flag)))) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (run_fresh _))))
theorem run_forging : (forging F Z o C P).run A = (toForger o).run (fresh o none ((ownMasks o).run (WithTokens.central F Z o C (P.run A)))) :=
  (composes ..).trans (congrArg _ (run_fresh _))
section
variable (F Z o C P A)
/-- The terms on the PRF and the hash, on the table, on the lock and the generator, and on the key. -/
def above : ℝ := advantage (Whole.pairPrf F) ((keyed F Z o C P).run A ()) + Whole.collision F ((colliding F Z o C P).run A ())
def onTable : ℝ := advantage (WithTokens.openingLwe o) ((opening F Z o C P).run A ()) +
  advantage (WithTokens.circular o) ((circling F Z o C P).run A ())
set_option exponentiation.threshold 600 in
def offTable : ℝ := ∑ m, advantage lockLwe ((locking F Z o C P m).run A ()) + advantage generator ((generating F Z o C P).run A ())
def onKey : ℝ := 2 ^ (1.21 : ℝ) * World.rom.nma65 true ((forging F Z o C P).run A)
end
include t in
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 600 in
theorem off_eq : offTable o F Z C P A = Lock.advantages (Sign.setup caps engine)
      ((toLock o (· = flag)).run ((toInner o).run ((toCore o).run (signing F Z o C (P.run A) flag)))) +
    gap (Sign.blocks engine.toEngine) ((toBlocks o (· = flag)).run ((toCore o).run (signing F Z o C (P.run A) flag)) ()) := by
  simp only [offTable, run_locking, run_generating]
  exact congrArg₂ (· + ·) (sum_congr rfl fun m _ => lock_eq (lock_asks _ m _)) (generator_eq (t.blocks o _ _))
include h g t
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 600 in
theorem tokens_le {M} (p : Positive (Whole.atSign v M))
    (b : ∀ r, (Whole.atSign v M).Bounds (onBelow Tamper.ora) (signing F Z o C (P.run A) r)) :
    Game.chance (tokens o) (WithTokens.central F Z o C (P.run A)) ≤ splitFactor * (eMask + (onTable o F Z C P A + proved.eK +
      (√(Sign.Tokens.eb caps (Whole.atSign v M) + offTable o F Z C P A + caps.tries * eToken + phi ^ caps.tries *
        (proved.CG * (proved.eγ + proved.Fρ * keyTestRate⁻¹ * (onKey o F Z C P A + beside v M)) ^
          (1 - 1 / 450 : ℝ) + proved.est)) + Sign.Tokens.xb caps (Whole.atSign v M)) ^ 2)) := by
  unfold beside
  generalize Whole.atSign v M = u at p b ⊢
  have low := core_le h g (WithTokens.central F Z o C (P.run A)) p.under fun r => through_core o (b r)
  have e : Sign.Tokens.xb caps (u.under (max · 1) 0) = Sign.Tokens.xb caps u ∧
      Sign.Tokens.eb caps (u.under (max · 1) 0) = Sign.Tokens.eb caps u := by
    simp only [Sign.Tokens.xb, Sign.Tokens.eb, Gains.under, max_self, mul_zero, add_zero, and_self]
  dsimp only at low
  rw [e.1, e.2] at low
  simp only [Gains.under, max_self, mul_zero, add_zero] at low
  rw [off_eq t, onTable, run_opening, run_circling, onKey, run_forging]
  unfold signing
  generalize WithTokens.central F Z o C (P.run A) = B at low ⊢
  exact ((h.masked o _).trans ((h.carried o _).trans (add_le_add_left ((g.rows o _ _).trans
    (mul_le_mul_of_nonneg_left ((add_le_add_left low _).trans_eq (add_comm ..)) (sq_nonneg _))) _))).trans Whole.under_split
omit g in
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 600 in
theorem beyond_le {ε x e M} {s : ℝ} {A' : Forger F Z o} (light : ∀ i, Leaves (fun f : Forgery Crew.types => weight f.sig.h ≤ 55) (A' i))
    (sound : Sound ((toHanded F Z o C).run ((control F Z o C).run ((toWide F Z o C).run A')))) (fit : Z.Fit) (few : #C ≤ Z.f)
    (pos : 0 ≤ ε) (right : o.Correct E ε) (gains : v.Bounds (isOracle o) A') (parts : Commit.Parts (isOracle o) A' x e)
    (sends : Sends (isOracle o) A' M) (signs : Positive v) (signs' : ∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n)
    (low : (∀ r, (Whole.atSign v M).Bounds (onBelow Tamper.ora) (signing F Z o C A' r)) →
      Game.chance (tokens o) (WithTokens.central F Z o C A') ≤ s) :
    WithTokens.chance F Z o C Opens (beyond F Z) A' ≤ advantage (Whole.pairPrf F) ((WithTokens.toPairPrf F Z o C (beyond F Z)).run A' ()) +
      Whole.collision F ((WithTokens.toCollision F Z o C).run A' ()) + 1 / 2 ^ 257 + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512) +
      2 ^ (-1248 : ℝ) + (√(ε + 2 ^ (-194 : ℝ) + (exp (Flood.lnR Z.N 0) * s) ^ (1 - 1 / 4096 : ℝ) +
        ea caps engine.toEngine (atWide v M) (shifted e M) (sentWide M)) +
        xa caps engine.toEngine (atWide v M) (shifted x M) (sentWide M)) ^ 2 := by
  have μ (S : Commit.Setup) : 0 ≤ Commit.eSeed S := by unfold Commit.eSeed; positivity
  have e0 : 0 ≤ ε + 2 ^ (-194 : ℝ) := add_nonneg pos (by positivity)
  have e1 : 0 ≤ (2 : ℝ) ^ (-1248 : ℝ) := by positivity
  have fits := WithTokens.fits (E := E) Z C fit few
  have pass {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o o' c w m B K n x e}
      (k : Up.Counts L o o' c w m) (s : Sends o B K) (l : w * (K + 2) ≤ n) (u : Commit.Parts o B x e) :=
    (Commit.parted _ _ _ _ _).2.2 _ _ _ _ _ _ _ B _ x e k.some k.profile (k.own s l) u
  have k₁ := WithTokens.counts_toWide F Z o C; have k₂ := WithTokens.counts_control F Z o C
  have k₃ := WithTokens.counts_toHanded F Z o C; have k₄ := WithTokens.counts_toHeld E Z o C
  have k₅ := t.shares E F Z o C; have k₆ := t.listing E F Z o C; have k₇ := WithTokens.counts_toSign E Z o C
  have s₁ : Sends (below₂ Whole.Wide.Tokens.Call.isOra) ((toWide F Z o C).run A') (sentWide M) :=
    fun i => Law.calls_mono (k₁.sent sends i) (by unfold sentWide; omega)
  have g₁ := k₁.gains (n := ownWide M) sends (by unfold ownWide; omega) gains
  have s₂ := k₂.sent s₁; have g₂ := k₂.gains s₁ le_rfl g₁
  have s₃ : Sends _ _ (tests (sentWide M)) := fun i => Law.calls_mono (WithTokens.light F Z o C s₁ i) (by unfold tests; omega)
  have s₄ : Sends _ _ (tests (sentWide M) + 2) := fun i => Law.calls_mono (k₄.sent s₃ i) (one_mul _).le
  have s₅ : Sends _ _ (tests (sentWide M) + 4) := fun i => Law.calls_mono (k₇.sent s₄ i) (one_mul _).le
  have s₆ : Sends _ _ (tests (sentWide M) + 4) := fun i => Law.calls_mono (WithTokens.sends_masks o s₅ i) (one_mul _).le
  have g₆ := (WithTokens.counts_ownMasks o).gains (n := 0) s₅ (zero_mul _).le
    (k₇.gains s₄ le_rfl (k₄.gains s₃ le_rfl (k₃.gains s₂ le_rfl g₂)))
  have sign := low fun r => (WithTokens.counts_toTokens o r).gains (n := tests (sentWide M) + 6) s₆ (by omega) g₆
  have six := Up.Held.hop6 _ _ (Sign.Top.dist engine.toEngine) Z.N 0 (2 ^ caps.bits) 4096 ((asks E Z o C).run ((offsets E Z o C).run
    ((guard E Z o C).run ((toHanded F Z o C).run ((control F Z o C).run ((toWide F Z o C).run A')))))) fit.2.2.2
    (Nat.pow_le_pow_right two_pos (by decide)) (by norm_num) le_rfl
  have stored := (h.relayed E F Z o C fits _ (h.avoids E F Z o C A' fit few)).trans
    ((h.hop5 E F Z o C fits _ e0 (WithTokens.ranged E Z o C ε pos right) _).trans ((add_comm _ _).trans_le (add_le_add_right (six.trans
      (rpow_le_rpow (mul_nonneg (exp_pos _).le (Sign.chance_nonneg ..))
        (mul_le_mul_of_nonneg_left ((h.known E F Z o C fits _ sound).trans sign) (exp_pos _).le) (by norm_num))) _)))
  have below := (h.waits E F Z o C fits _).trans <| (Up.Pad.uniform (Whole.Wide.Tokens.pads _ (links F Z C))
    (fun x y e => Whole.Wide.Tokens.names engine _ _ x y (congrArg Prod.snd e)) _).trans <| (h.agrees E F Z o C fits _).trans <|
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
  have a₁ := h.outer E F Z o C A' fit few
  have a₂ := h.mus E F Z o C A' fit few _ M gains sends
  have a₃ := h.mirrors E F Z o C A' fit few light
  refine le_trans ?_ (add_le_add_right wide _)
  linarith
theorem le_gained {ε x e M n} {B : Caller F Z o Listed} (run : P.run A = (packs F Z o n).run B) (fit : Z.Fit) (few : #C ≤ Z.f)
    (pos : 0 ≤ ε) (right : o.Correct E ε) (gains : v.Bounds (isOracle o) (P.run A)) (parts : Commit.Parts (isOracle o) (P.run A) x e)
    (sends : Sends (isOracle o) (P.run A) M) (signs : Positive v) (signs' : ∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n) :
    WithTokens.chance F Z o C Opens (beyond F Z) (P.run A) ≤
      gained Z.N (above o F Z C P A) ε (onTable o F Z C P A) (offTable o F Z C P A) (onKey o F Z C P A) v x e M := by
  obtain ⟨light, sound⟩ := h.packed E F Z o C n B
  rw [← run] at light sound
  rw [gained, above, run_keyed, run_colliding]
  exact beyond_le h t light sound fit few pos right gains parts sends signs signs'
    (tokens_le h g t fun _ _ _ _ u => signs _ _ _ _ u)
omit h g t in
theorem signs : 0 ≤ above o F Z C P A ∧ 0 ≤ onTable o F Z C P A ∧ 0 ≤ offTable o F Z C P A ∧ 0 ≤ onKey o F Z C P A ∧
    WithTokens.chance F Z o C Opens (beyond F Z) (P.run A) ≤ 1 :=
  ⟨add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg, add_nonneg (abs_nonneg _) (abs_nonneg _),
    add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _), mul_nonneg (rpow_nonneg zero_le_two _) ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one ..)⟩
omit h g in
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 600 in
/-- The bounds rise to the other terms, and by ε at least from ε to the error of the count. -/
theorem rises {x y} (u : x ∈ generatorTerms) (f : ∀ B, World.rom.nma65 true B ≤ y B) {n ε : ℝ} (n0 : 0 ≤ n) (e : 0 ≤ ε) (c : Count)
    (more : ℝ) : let m := onTable o F Z C P A + offTable o F Z C P A + 2 ^ (-131.9 : ℝ); let a := above o F Z C P A
    tokensBound n ε a m (onKey o F Z C P A) + (c.error ε - ε) + more ≤ limit F Z o C P x y A (tokensBound n (c.error ε)) more ∧
    quantumTokensBound n ε a m (onKey o F Z C P A) + (c.error ε - ε) + more ≤
      limit F Z o C P x y A (quantumTokensBound n (c.error ε)) more := by
  intro m a
  obtain ⟨-, r, l, c0, -⟩ := signs (P := P) (A := A) (C := C)
  have big : ε ≤ c.error ε := by cases c <;> simp only [Count.error] <;> linarith
  have k := Top.generator_term u ((generating F Z o C P).run A ()) (run_generating (A := A) ▸ t.blocks o _ _)
  unfold limit
  generalize hm : advantage (WithTokens.openingLwe o) _ + _ + _ + _ + (2 : ℝ) ^ (-131.9 : ℝ) = m'
  have up := Whole.rises (o := a + more) (b := m) (b' := m') n0 (e.trans big)
    (add_nonneg (add_nonneg r l) (by positivity)) c0 (by rw [← hm]; unfold m onTable offTable; linarith)
    (mul_le_mul_of_nonneg_left (f ((forging F Z o C P).run A)) (by positivity))
  refine ⟨le_trans (by unfold tokensBound; linarith) up.1, le_trans ?_ up.2⟩
  unfold quantumTokensBound
  dsimp only
  generalize onKey o F Z C P A = k'
  have w : 0 ≤ (2 : ℝ) ^ (-193 : ℝ) + (1.048 * (√(m + rejection k') + √(n / 2 ^ 315)) ^ 2) ^ (4095 / 4096 : ℝ) := by positivity
  have z : 0 ≤ √(n / 2 ^ 316) + n / 2 ^ 250 := by positivity
  rw [add_assoc ε, add_assoc (c.error ε), add_assoc (√_), add_assoc (√_)]
  generalize (2 : ℝ) ^ (-193 : ℝ) + _ = s at w ⊢
  generalize √(n / 2 ^ 316) + n / 2 ^ 250 = z' at z ⊢
  have le := sqrt_le_sqrt (add_le_add_left big s)
  nlinarith [sq_sqrt (add_nonneg e w), sq_sqrt (add_nonneg (e.trans big) w), mul_le_mul_of_nonneg_right le z]
omit h g t in
theorem front (form : Form) (n : ℕ) : Front (S := Whole.scheme F Z) (form.first F Z o n) (form.calls * n) := by
  cases form
  · exact (show 4 * n + 7 * n = 11 * n by omega) ▸ (front_sifting (ora := ora) (fun _ => calls_one _) n).comp
      (front_packing (ora := ora) (fun _ => calls_one _) n)
  · exact front_packing (ora := ora) (fun _ => calls_one _) n
omit h g t in
theorem run_first (form : Form) (n : ℕ) (A : Caller F Z o Listed) : ∃ B, (form.first F Z o n).run A = (packs F Z o n).run B := by
  cases form; exacts [⟨_, composes ..⟩, ⟨A, rfl⟩]
set_option exponentiation.threshold 600 in
theorem unforgeable_of (approvals : WithTokens.Approvals) : Unforgeable :=
  fun form o c x u y v E F Z C ε A qH M n fit few pos right b _short => by
  have f : ∀ B, World.rom.nma65 true B ≤ y B := v.elim Top.key_term fun ⟨L, pre, S, low, high, e⟩ B =>
    e ▸ Graupel.Ending.toStock B L pre S low high
  have P := front (F := F) (Z := Z) (o := o) form n
  have sends : Sends (isOracle o) A M := fun x => (b x).2
  have gains : (Gains.counted (qH + form.calls * n)).Bounds (isOracle o) ((form.first F Z o n).run A) :=
    OneMore.counted_under .. ▸ P.gains sends ((Hop.Pass.meets _ _ _ _ _).1 A qH fun x => (b x).1)
  obtain ⟨B, run⟩ := run_first form n A
  have main := le_gained h g t run fit few pos right gains ((Commit.parted _ _ _ _ _).1 _ _ gains) (P.sent sends)
    (fun _ _ _ _ _ => by simp only [Gains.counted]; refine ⟨le_rfl, ?_, le_rfl, ?_⟩ <;> positivity)
    fun k m => ⟨le_rfl, by
      have := pairs_nonneg (k * (qH + form.calls * n) + m); push_cast at this; simp only [Gains.counted]; push_cast; positivity⟩
  obtain ⟨o0, r, l, c0, one⟩ := signs (P := form.first F Z o n) (A := A) (C := C)
  have clean := classical_fold one o0 fit.2.2.2 pos r l c0 main
  have split := h.split form E F Z o C n A _short
  have count := h.counts form E F Z o C c ε A pos right
  have up (more) := (rises t (P := form.first F Z o n) (A := A) (C := C) u f (Whole.calls_pos (qH + form.calls * n) M) pos c more).1
  obtain ⟨some, none⟩ := approvals E F Z o C _ A Opens
  have some := some qH M b
  intro bound
  refine ⟨?_, fun no => ?_⟩
  · have := up (WithTokens.approving F Z o C A qH M); dsimp only [bound] at this ⊢; linarith
  · have := up 0; have := none no; dsimp only [bound] at *; linarith
set_option exponentiation.threshold 600 in
theorem quantum_of : QuantumUnlessBarred := fun form o c x u y v E F Z C ε B q d k M n fit few pos right cap b => by
  intro A
  have P := front (F := F) (Z := Z) (o := o) form n
  have sends : Sends (isOracle o) A M := fun x => (b x).1
  obtain ⟨gains, parts⟩ := Mixed.meets _ _ _ _ _ B q d k cap
  have gains' := OneMore.mixed_under .. ▸ P.gains sends gains
  have parts' := P.parts sends parts
  have e : (fun j m => Mixed.part q d k j (m + j * (form.calls * n))) = Mixed.part q d (k + form.calls * n) := by
    funext j m; unfold Mixed.part; congr 1; push_cast; ring
  rw [e] at parts'
  obtain ⟨B', run⟩ := run_first form n A
  have main := le_gained h g t run fit few pos right gains' parts' (P.sent sends)
    (fun _ _ _ _ _ => by simp only [mixed, Gains.quantum]; refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity)
    fun _ _ => ⟨by unfold Mixed.part Mixed.factor; positivity, le_rfl⟩
  obtain ⟨o0, r, l, c0, one⟩ := signs (P := form.first F Z o n) (A := A) (C := C)
  have clean := quantum_fold one o0 fit.2.2.2 pos r l c0 main
  have split := h.split form E F Z o C n A fun x => (b x).2
  have count := h.counts form E F Z o C c ε A pos right
  have up := (rises t (P := form.first F Z o n) (A := A) (C := C) (n := d * q + Whole.calls (q + (k + form.calls * n)) M) u
    (Top.key_term v) (add_nonneg (by positivity) (Whole.calls_pos ..)) pos c 0).2
  linarith
end Graupel.Turns.Keys.Strong.Tokens
