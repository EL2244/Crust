import Graupel.Proof.Strong.Release.Join
import Graupel.Turns.Keys.Proof.OnRequest
import Graupel.Turns.Keys.Proof.Tokens.LowerCounts
import Graupel.Turns.Keys.Strong.Proof.Front
import Graupel.Turns.Keys.Strong.Proof.LowCounts
import Graupel.Turns.Keys.Strong.Proof.Plain.Through
/-! # After key generation, the strong forms of Graupel: the hops joined -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Plain
open Classical Finset Function Common Common.Threshold Common.Hop Real
open Graupel.Proof Graupel.Proof.Hops Graupel.Proof.Hops.Tool Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Up (tests xa ea)
open Graupel.Proof.Actual (proved)
open Graupel.Proof.Mixed (mixed part)
open Graupel.Proof.Sign (phi eCell eTau eName eSeed eSmooth eApart gap six phi_nonneg Positive)
open Graupel.Tamper (Change)
open Graupel.Tamper.Release (Opens)
open Graupel.Release.Marks (beyondGoal)
open WithTokens (toCore toInner below₂ through_core through_inner)
theorem leaves_inside {I J Q G β : Type} {R : Q → Type} {RG : G → Type} {m m'} {c : Quantum.Code I R β J RG β} (h : Passes m m' c)
    {B : Quantum.Attacker I Q R β} {P : β → Prop} (u : ∀ x, Leaves P (B.shadow x)) (y) : Leaves P ((B.inside c).shadow y) := by
  obtain ⟨v, e⟩ := h.first y
  simp only [Quantum.Attacker.shadow, Quantum.Attacker.inside, e, h.last]
  exact Graupel.OnRequest.leaves_tree _ (u _) _
variable (h : Hops) (g : LowHops) {o : Origin} {v : Gains}
/-- No output is a win by itself. -/
abbrev never : Sign.Output → Prop := fun _ => False
include h g in
set_option exponentiation.threshold 600 in
/-- The game with no table, bounded by the lock's module-LWE, the generator and key-only forgery. -/
theorem core_le (B) (p : Positive v) (b : v.Bounds Tamper.ora B) : Game.chance (tableFree o never) B ≤ (√(Sign.eb caps v +
      (Lock.advantages (Sign.setup caps engine) ((toLock o never).run ((toInner o).run B)) +
      gap (Sign.blocks engine.toEngine) ((toBlocks o never).run B ())) + phi ^ caps.tries * (proved.CG *
      (proved.eγ + proved.Fρ * keyTestRate⁻¹ * (2 ^ (1.21 : ℝ) * World.rom.nma65 true ((toForger o).run ((toInner o).run B)) +
        (3 * v.freshE 1 (OneMore.own caps + 2) caps.tries eCell + 2 ^ 14 * v.freshX 1 (OneMore.own caps + 2) caps.tries eCell ^ 2 +
          (max 0 (v.search 1 (Sign.own caps) (1 / 2 ^ 512)) + (1 / 2 ^ 198 + 1 / 2 ^ 300))))) ^ (1 - 1 / 450 : ℝ) + proved.est)) +
      Sign.xb caps v) ^ 2 := by
  obtain ⟨cg, es, -, fρ, -⟩ := (Actual.premised caps _ _ _ _ ready).signs
  have b2 := through_inner o b
  have a12 := g.hop12 o never B v p b
  have a7 := chains.1 _ _ _ (g.hop7 o never ((toInner o).run B))
  have a8 := g.hop8 o never _ _ b2
  have a9 := g.hop9 o never _ _ p.under b2
  have a10 := h.hop10 o _ _ p.under b2
  have y := g.ending o _ _ p.under b2
  simp only [Gains.under, max_self, mul_zero, add_zero] at a8 a9 a10 y
  have n0 : 0 ≤ World.rom.nma65 true ((toForger o).run ((toInner o).run B)) := ENNReal.toReal_nonneg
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
  have ⟨_, _, x5, e5⟩ := s eSeed 0 (by unfold eSeed; positivity)
  have g3 : 0 ≤ gap (Sign.blocks engine.toEngine) ((toBlocks o never).run B ()) := abs_nonneg _
  have g4 : 0 ≤ Lock.advantages (Sign.setup caps engine) ((toLock o never).run ((toInner o).run B)) := sum_nonneg fun _ _ => abs_nonneg _
  have m1 : 0 ≤ eSmooth := by unfold eSmooth; positivity
  have m2 : 0 ≤ eApart := by unfold eApart; positivity
  have tail := mul_nonneg (pow_nonneg phi_nonneg caps.tries) (add_nonneg (mul_nonneg cg (rpow_nonneg y0 (1 - 1 / 450))) es)
  have two {x : ℝ} (h : 0 ≤ x) : 0 ≤ 2 * x := mul_nonneg zero_le_two h
  have j := six a12 a7 a8 a9 a10 a13 (Sign.chance_nonneg _ _) (Sign.chance_nonneg _ _) (Sign.chance_nonneg _ _)
    (Sign.chance_nonneg _ _) (Sign.chance_nonneg _ _) tail (add_nonneg (add_nonneg (two e1) e2) g3) (add_nonneg m1 m2) e3
    (add_nonneg (two e4) g4) e5 m1 x3 (two x4) x5
  refine le_of_le_of_eq (chains.2.2.2 _ _ _ _ (Sign.chance_nonneg _ _) (chains.2.2.1 _ _ _ _ (Sign.xb caps v) _ 0 ?_ ?_ j))
    (by rw [add_zero])
  · unfold Sign.eb; linarith
  · unfold Sign.xb; linarith
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {α : Type}
  {P : Above F T N o α (Given E) (Reply o (Moves F T N) Change) (Forgery types)} {A : Caller F T N o α}
variable (F T N o C) in
/-- The caller of the ideal signer. -/
def signing (A' : Forger F T N o) :=
  (toSign E T N o C).run ((toHeld E T N o C).run ((toHanded F T N o C).run ((control F T N o C).run ((toWide F T N o C).run A'))))
theorem run_central : (central F T N o C P).run A = signing o F T N C (P.run A) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ ((composes ..).trans
    (congrArg _ (composes ..))))))))
theorem run_tableless : (tableless F T N o C P).run A = (toCore o).run (signing o F T N C (P.run A)) :=
  (composes ..).trans (congrArg _ run_central)
theorem run_fresh : (freshBlocks F T N o C P).run A = (toInner o).run ((toCore o).run (signing o F T N C (P.run A))) :=
  (composes ..).trans (congrArg _ run_tableless)
theorem run_keyed : (keyed F T N o C P).run A = (toPrf F T N o C (beyondGoal F T N)).run (P.run A) := composes ..
theorem run_colliding : (colliding F T N o C P).run A = (toCollision F T N o C).run (P.run A) := composes ..
theorem run_opening : (opening F T N o C P).run A = (toOpening never o).run (signing o F T N C (P.run A)) :=
  (composes ..).trans (congrArg _ run_central)
theorem run_circling : (circling F T N o C P).run A = (toCircular never o).run (signing o F T N C (P.run A)) :=
  (composes ..).trans (congrArg _ run_central)
theorem run_generating : (generating F T N o C P).run A = (toBlocks o never).run ((toCore o).run (signing o F T N C (P.run A))) :=
  (composes ..).trans (congrArg _ run_tableless)
theorem run_locking (m) : (locking F T N o C P m).run A = (Lock.reduction (Sign.setup caps engine) m).run
    ((toLock o never).run ((toInner o).run ((toCore o).run (signing o F T N C (P.run A))))) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ run_fresh)))
theorem run_forging : (forging F T N o C P).run A = (toForger o).run ((toInner o).run ((toCore o).run (signing o F T N C (P.run A)))) :=
  (composes ..).trans (congrArg _ run_fresh)
section
variable (F T N o C P A)
/-- The terms on the PRF and the hash, on the table, on the lock and the generator, and on the key. -/
def above : ℝ := advantage (prf F) ((keyed F T N o C P).run A ()) + collision F ((colliding F T N o C P).run A ())
def onTable : ℝ := advantage (WithTokens.openingLwe o) ((opening F T N o C P).run A ()) +
  advantage (WithTokens.circular o) ((circling F T N o C P).run A ())
set_option exponentiation.threshold 600 in
def offTable : ℝ := ∑ m, advantage lockLwe ((locking F T N o C P m).run A ()) + advantage generator ((generating F T N o C P).run A ())
def onKey : ℝ := 2 ^ (1.21 : ℝ) * World.rom.nma65 true ((forging F T N o C P).run A)
end
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 600 in
theorem off_eq : offTable o F T N C P A = Lock.advantages (Sign.setup caps engine)
      ((toLock o never).run ((toInner o).run ((toCore o).run (signing o F T N C (P.run A))))) +
    gap (Sign.blocks engine.toEngine) ((toBlocks o never).run ((toCore o).run (signing o F T N C (P.run A))) ()) := by
  simp only [offTable, run_locking, run_generating]
  exact congrArg₂ (· + ·) (sum_congr rfl fun m _ => lock_eq (lock_asks _ m _)) (generator_eq (blocks_asks o _ _))
include h g in
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 600 in
theorem sign_le {M} (p : Positive (atSign v M)) (b : (atSign v M).Bounds (onBelow Tamper.ora) (signing o F T N C (P.run A))) :
    Game.chance (sign o never) (signing o F T N C (P.run A)) ≤ splitFactor * (onTable o F T N C P A + proved.eK +
      (√(Sign.eb caps (atSign v M) + offTable o F T N C P A + phi ^ caps.tries *
        (proved.CG * (proved.eγ + proved.Fρ * keyTestRate⁻¹ * (onKey o F T N C P A + Release.Marks.beside v M)) ^
          (1 - 1 / 450 : ℝ) + proved.est)) + Sign.xb caps (atSign v M)) ^ 2) := by
  unfold Release.Marks.beside
  generalize atSign v M = u at p b ⊢
  have low := core_le h g _ p.under (through_core o b)
  have e : Sign.xb caps (u.under (max · 1) 0) = Sign.xb caps u ∧ Sign.eb caps (u.under (max · 1) 0) = Sign.eb caps u := by
    simp only [Sign.xb, Sign.eb, Gains.under, max_self, mul_zero, add_zero, and_self]
  rw [e.1, e.2] at low
  simp only [Gains.under, max_self, mul_zero, add_zero] at low
  rw [off_eq, onTable, run_opening, run_circling, onKey, run_forging]
  generalize signing o F T N C (P.run A) = B at low ⊢
  exact (g.rows o _ _).trans (mul_le_mul_of_nonneg_left ((add_le_add_left low _).trans_eq (add_comm ..)) (sq_nonneg _))
include h in
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 600 in
theorem beyond_le {ε x e M} {s : ℝ} {A' : Forger F T N o} (light' : ∀ i, Leaves (fun f : Forgery types => weight f.sig.h ≤ 55) (A' i))
    (sound : Sound ((toHanded F T N o C).run ((control F T N o C).run ((toWide F T N o C).run A')))) (tn : T ≤ N) (most : N ≤ 128)
    (few : #C < T) (pos : 0 ≤ ε) (right : o.Correct E ε) (gains : v.Bounds (isOracle o) A') (parts : Commit.Parts (isOracle o) A' x e)
    (sends : Sends (isOracle o) A' M) (signs : Positive v) (signs' : ∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n)
    (low : (atSign v M).Bounds (onBelow Tamper.ora) (signing o F T N C A') → Game.chance (sign o never) (signing o F T N C A') ≤ s) :
    chance F T N o C Opens (beyondGoal F T N) A' ≤ advantage (prf F) ((toPrf F T N o C (beyondGoal F T N)).run A' ()) +
      collision F ((toCollision F T N o C).run A' ()) + 1 / 2 ^ 257 + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512) + 2 ^ (-1248 : ℝ) +
      (√(Up.Held.Z1 N 0 (ε + 2 ^ (-194 : ℝ)) 4096 s + ea caps engine.toEngine (atWide v M) (shifted e M) (sentWide M)) +
        xa caps engine.toEngine (atWide v M) (shifted x M) (sentWide M)) ^ 2 := by
  have μ (S : Commit.Setup) : 0 ≤ Commit.eSeed S := by unfold Commit.eSeed; positivity
  have e0 : 0 ≤ ε + 2 ^ (-194 : ℝ) := add_nonneg pos (by positivity)
  have e1 : 0 ≤ (2 : ℝ) ^ (-1248 : ℝ) := by positivity
  have fits := fits E T N C tn most few
  have pass {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o o' c w m B K n x e}
      (k : Up.Counts L o o' c w m) (s : Sends o B K) (l : w * (K + 2) ≤ n) (u : Commit.Parts o B x e) :=
    (Commit.parted _ _ _ _ _).2.2 _ _ _ _ _ _ _ B _ x e k.some k.profile (k.own s l) u
  have k₁ := counts_toWide F T N o C; have k₂ := counts_control F T N o C; have k₃ := counts_toHanded F T N o C
  have k₄ := counts_toHeld E T N o C; have k₅ := counts_shares F T N o C; have k₆ := counts_listing F T N o C
  have k₇ := counts_toSign E T N o C
  have s₁ : Sends (below₂ Wide.Call.isOra) ((toWide F T N o C).run A') (sentWide M) :=
    fun i => Law.calls_mono (k₁.sent sends i) (by unfold sentWide; omega)
  have g₁ := k₁.gains (n := ownWide M) sends (by unfold ownWide; omega) gains
  have s₂ := k₂.sent s₁; have g₂ := k₂.gains s₁ le_rfl g₁
  have s₃ := light F T N o C s₁
  have s₄ : Sends _ _ (tests (sentWide M) + 2) := fun i => Law.calls_mono (k₄.sent s₃ i) (one_mul _).le
  have sign := low (k₇.gains s₄ le_rfl (k₄.gains s₃ le_rfl (k₃.gains s₂ le_rfl g₂)))
  have six := Up.Held.hop6 _ _ (Sign.Top.dist engine.toEngine) N 0 (2 ^ caps.bits) 4096 ((asks E T N o C).run ((offsets E T N o C).run
    ((guard E T N o C).run ((toHanded F T N o C).run ((control F T N o C).run ((toWide F T N o C).run A')))))) most
    (Nat.pow_le_pow_right two_pos (by decide)) (by norm_num) le_rfl
  have stored := (h.relayed E F T N o C fits _ (h.avoids E F T N o C A' tn most few)).trans
    ((h.hop5 E F T N o C fits _ e0 (h.ranged E T N o C ε pos right) _).trans ((add_comm _ _).trans_le (add_le_add_right (six.trans
      (rpow_le_rpow (mul_nonneg (exp_pos _).le (Sign.chance_nonneg ..))
        (mul_le_mul_of_nonneg_left ((h.known E F T N o C fits _ sound).trans sign) (exp_pos _).le) (by norm_num))) _)))
  have below := (h.waits E F T N o C fits _).trans <| (Up.Pad.uniform (Wide.pads _ (links F T N C))
    (fun x y e => Wide.names engine _ _ x y (congrArg Prod.snd e)) _).trans <| (h.agrees E F T N o C fits _).trans <|
      (Moment.renames.2 _ _ Up.Draws.dist _).le.trans <| (h.fresh E F T N o C fits _).trans stored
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
  have a₁ := h.outer E F T N o C A' tn most few
  have a₂ := h.mus E F T N o C A' tn most few _ M gains sends
  have a₃ := h.mirrors E F T N o C A' tn most few light'
  refine le_trans ?_ (add_le_add_right wide _)
  linarith
include h g in
theorem le_gained {ε x e M n} {B : Caller F T N o Graupel.Many} (run : P.run A = (packs F T N o n).run B) (tn : T ≤ N) (most : N ≤ 128)
    (few : #C < T) (pos : 0 ≤ ε) (right : o.Correct E ε) (gains : v.Bounds (isOracle o) (P.run A))
    (parts : Commit.Parts (isOracle o) (P.run A) x e) (sends : Sends (isOracle o) (P.run A) M) (signs : Positive v)
    (signs' : ∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n) : chance F T N o C Opens (beyondGoal F T N) (P.run A) ≤ OneMore.gained N (above o F T N C P A) ε
      (onTable o F T N C P A) (offTable o F T N C P A) (onKey o F T N C P A + Release.Marks.beside v M) v x e M := by
  obtain ⟨light', sound⟩ := h.packed E F T N o C n B
  rw [← run] at light' sound
  rw [OneMore.gained, above, run_keyed, run_colliding]
  exact beyond_le h light' sound tn most few pos right gains parts sends signs signs' (sign_le h g fun _ _ _ _ u => signs _ _ _ _ u)
theorem signs : 0 ≤ above o F T N C P A ∧ 0 ≤ onTable o F T N C P A ∧ 0 ≤ offTable o F T N C P A ∧ 0 ≤ onKey o F T N C P A ∧
    chance F T N o C Opens (beyondGoal F T N) (P.run A) ≤ 1 :=
  ⟨add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg, add_nonneg (abs_nonneg _) (abs_nonneg _),
    add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _), mul_nonneg (rpow_nonneg zero_le_two _) ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one ..)⟩
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 600 in
/-- The bounds rise to the other terms. -/
theorem rises {x y} (u : x ∈ generatorTerms) (f : ∀ B, World.rom.nma65 true B ≤ y B) {n ε : ℝ} (n0 : 0 ≤ n) (e : 0 ≤ ε) :
    let m := onTable o F T N C P A + offTable o F T N C P A; let a := above o F T N C P A
    Graupel.bound n ε a m (onKey o F T N C P A) ≤ terms' F T N o C P x y A (Graupel.bound n ε) ∧
    quantumBound n ε a m (onKey o F T N C P A) ≤ terms' F T N o C P x y A (quantumBound n ε) := by
  intro m a
  have k := Top.generator_term u ((generating F T N o C P).run A ()) (run_generating (A := A) ▸ blocks_asks o _ _)
  have e' : m = advantage (WithTokens.openingLwe o) ((opening F T N o C P).run A ()) +
      advantage (WithTokens.circular o) ((circling F T N o C P).run A ()) + advantage generator ((generating F T N o C P).run A ()) +
      ∑ m, advantage lockLwe ((locking F T N o C P m).run A ()) := by unfold m onTable offTable; ring
  rw [e']
  exact Top.rises n0 e (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
    (sum_nonneg fun _ _ => abs_nonneg _)) ENNReal.toReal_nonneg k (f _)
theorem front (form : Form) (n : ℕ) : Front (S := scheme F T N) (first F T N o n form) (form.calls * n) := by
  cases form
  · exact (show 4 * n + 7 * n = 11 * n by omega) ▸ (front_sifting (ora := call) (fun _ => calls_one _) n).comp
      (front_packing (ora := call) (fun _ => calls_one _) n)
  · exact front_packing (ora := call) (fun _ => calls_one _) n
theorem run_first (form : Form) (n : ℕ) (A : Caller F T N o Graupel.Many) : ∃ B, (first F T N o n form).run A = (packs F T N o n).run B := by
  cases form; exacts [⟨_, composes ..⟩, ⟨A, rfl⟩]
variable {form : Form} {c : Count} {x : Generator.Blocks.Teller → ℝ} {y : Ladder.KeyOnly .rom → ℝ} {ε : ℝ} {M n : ℕ}
  (u : x ∈ generatorTerms) (tn : T ≤ N) (most : N ≤ 128) (few : #C < T) (pos : 0 ≤ ε) (right : o.Correct E ε)
include h g u tn most few pos right
set_option exponentiation.threshold 600 in
theorem classical_le {qH} (v : y ∈ classicalTerms) {A : Caller F T N o Graupel.Many} (b : Bounded o A qH M)
    (short : ∀ i, Leaves (·.2.2.length ≤ n) (A i)) : chance F T N o C c.test (goal F T N form) A ≤
      limit F T N o C form n x y (Graupel.bound (calls (qH + form.calls * n) M) (c.error ε)) A := by
  have f : ∀ B, World.rom.nma65 true B ≤ y B := v.elim Top.key_term fun ⟨L, pre, S, low, high, e⟩ B =>
    e ▸ Graupel.Ending.toStock B L pre S low high
  have P := front (F := F) (T := T) (N := N) (o := o) form n
  have sends : Sends (isOracle o) A M := fun x => (b x).2
  have gains : (Gains.counted (qH + form.calls * n)).Bounds (isOracle o) ((first F T N o n form).run A) :=
    OneMore.counted_under .. ▸ P.gains sends ((Hop.Pass.meets _ _ _ _ _).1 A qH fun x => (b x).1)
  obtain ⟨B, run⟩ := run_first form n A
  have main := le_gained h g run tn most few pos right gains ((Commit.parted _ _ _ _ _).1 _ _ gains) (P.sent sends)
    (fun _ _ _ _ _ => by simp only [Gains.counted]; refine ⟨le_rfl, ?_, le_rfl, ?_⟩ <;> positivity)
    fun k m => ⟨le_rfl, by
      have := pairs_nonneg (k * (qH + form.calls * n) + m); push_cast at this; simp only [Gains.counted]; push_cast; positivity⟩
  obtain ⟨o0, r, l, c0, one⟩ := signs (P := first F T N o n form) (A := A) (C := C)
  have clean := OneMore.classical_fold one o0 most pos r l rfl c0 (Release.Marks.counted_beside _ M) main
  have split := h.split form E F T N o C n A short
  have count := h.counts form E F T N o C c ε A pos right
  have big : 0 ≤ c.error ε := by cases c <;> simp only [Count.error] <;> linarith
  have up := (rises (P := first F T N o n form) (A := A) (C := C) u f (Top.calls_nonneg (qH + form.calls * n) M) big).1
  rw [← bound_count c] at up
  unfold limit
  linarith
set_option exponentiation.threshold 600 in
theorem quantum_le {q d k} (v : y ∈ keyTerms) {B : Attacker F T N o} (cap : B.Caps (isOracle o) 1 q d k)
    (b : ∀ i, Law.Calls (!isOracle o ·) (B.shadow i) M ∧ Leaves (·.2.2.length ≤ n) (B.shadow i)) :
    chance F T N o C c.test (goal F T N form) B.shadow ≤
      limit F T N o C form n x y (quantumBound (d * q + calls (q + (k + form.calls * n)) M) (c.error ε)) B.shadow := by
  have P := front (F := F) (T := T) (N := N) (o := o) form n
  have sends : Sends (isOracle o) B.shadow M := fun x => (b x).1
  obtain ⟨gains, parts⟩ := Mixed.meets _ _ _ _ _ B q d k cap
  have gains' := OneMore.mixed_under .. ▸ P.gains sends gains
  have parts' := P.parts sends parts
  have e : (fun j m => Mixed.part q d k j (m + j * (form.calls * n))) = Mixed.part q d (k + form.calls * n) := by
    funext j m; unfold Mixed.part; congr 1; push_cast; ring
  rw [e] at parts'
  obtain ⟨B', run⟩ := run_first form n B.shadow
  have main := le_gained h g run tn most few pos right gains' parts' (P.sent sends)
    (fun _ _ _ _ _ => by simp only [mixed, Gains.quantum]; refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity)
    fun _ _ => ⟨by unfold Mixed.part Mixed.factor; positivity, le_rfl⟩
  obtain ⟨o0, r, l, c0, one⟩ := signs (P := first F T N o n form) (A := B.shadow) (C := C)
  have clean := OneMore.quantum_fold one o0 most pos r l rfl c0 (Release.Marks.mixed_beside q d _ M) main
  have split := h.split form E F T N o C n B.shadow fun x => (b x).2
  have count := h.counts form E F T N o C c ε B.shadow pos right
  have big : 0 ≤ c.error ε := by cases c <;> simp only [Count.error] <;> linarith
  have up := (quantum_count (q := q) (d := d) (h := k + form.calls * n) (M := M) c _ _ _ pos).trans
    (rises (P := first F T N o n form) (A := B.shadow) (C := C) u (Top.key_term v)
      (add_nonneg (by positivity) (Top.calls_nonneg (q + (k + form.calls * n)) M)) big).2
  unfold limit
  linarith
omit u tn most few pos right
theorem unforgeable_of (relays : Relays) : Unforgeable := fun _ o _ _ u _ v E F T N C _ _ _ n tn most few pos right =>
  ⟨fun _ b short => classical_le h g u tn most few pos right v b short, fun A b short =>
    let ⟨same, counts, length⟩ := relays E F T N o C A
    (same _ _).trans_le (classical_le h g u tn most few pos right v (counts _ _ b) (length n short))⟩
theorem quantum_of (relays : Relays) : QuantumUnforgeable := fun form o c _ u _ v E F T N C _ q d k M n tn most few pos right => by
  refine ⟨fun _ cap b => quantum_le h g u tn most few pos right v cap b, fun B cap b => ?_⟩
  intro B'
  have pass := relay_passes (K := graupel F T N C) (o := o) (W := Graupel.OnRequest.rule F T N) (α := Graupel.Many)
  have same := pass.alike cap
  obtain ⟨equal, -⟩ := relays E F T N o C B.shadow
  have sent (i) := ((same i).calls_iff M).1 (relay_sends (fun i => (b i).2) i)
  exact ⟨⟨pass.caps cap, sent⟩, ((equal form _).trans (Dealt.chance_alike _ _ _ _ _ _ same)).trans_le
    (quantum_le h g u tn most few pos right v (pass.caps cap) fun i => ⟨sent i, leaves_inside pass (fun i => (b i).1) i⟩)⟩
end Graupel.Turns.Keys.Strong.Plain
