import Graupel.Proof.LastMessage.NumJoin
import Graupel.Proof.OneMore.Num
import Graupel.Proof.Release.Counts
open Common Common.Hop Graupel.Proof Graupel.Proof.Commit Graupel.Proof.Hops Graupel.Reductions
/-! # Graupel: the hops joined for the count at a true release -/
noncomputable section
namespace Graupel.Release
open Classical Finset Function Common Common.Threshold Real
open Common (Gains Sends)
open Graupel.Proof.Up (tests xa ea)
open Graupel.Proof.Actual (proved)

/-- All hops of the plan. -/
structure Hops : Prop where
  (outer : Outer) (mus : Mus) (mirrors : Mirrors) (upward : Upward) (waits : Waits) (agrees : Agrees) (fresh : Fresh)
  (relayed : Relayed) (hop5 : Hop5) (known : Known) (rows : Rows) (hop12 : Hop12) (hop7 : Hop7) (hop8 : Hop8) (hop9 : Hop9)
  (hop10 : Hop10) (hop13 : Hop13) (hop14 : Hop14) (hop15 : Hop15) (ending : Ending)
variable (h : Hops)
include h
section
open Graupel.Proof.Two Graupel.Proof.Two.Whole Graupel.Proof.Two.Up Graupel.Proof.Two.Up.Held
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} {R : Rosters S} {N : Wide.Links S} {C : Sign.Caps} {H : ℕ}
/-- The game on single attempts, from the game on stored shares. -/
theorem wide_le (fits : R.Fits) (A : Wide.Caller C S Sign.Output) {g x e M} (l : Wide.Limits C A g x e M) {b : ℝ}
    (hb : (handed R C H given).chance ((guard R).run ((toHanded R N C _).run ((Reductions.control R N C _).run A))) ≤ b) :
    (wide R N C H).chance A ≤ (√(b + ea C E g e M) + xa C E g x M) ^ 2 := by
  obtain ⟨u1, u2, u3⟩ := h.upward C H E S R N A g x e M l
  have k : tests M + 1 * (Up.own M - 32 * (M + 2)) + 1 * (32 * (M + 2)) = tests M + Up.own M := by unfold Up.own; omega
  have μ : 0 ≤ Commit.eSeed (Up.seals C E) := by unfold Commit.eSeed; positivity
  have near := Commit.bound (Up.seals C E) _ _ _ _ _ u1 u2 u3 (l.pos _ _ 0 _ μ).2.2.2 (l.signs ..).1 (l.signs ..).2
  simp only [Gains.under, id, k] at near
  have below := (h.waits C H E S R N A).trans <|
    (Up.Pad.uniform (Wide.pads R N) (fun x y e => Wide.names E S N x y (congrArg Prod.snd e)) _).trans <|
      (h.agrees C H E S R N A fits).trans <| (Moment.renames.2 _ _ Up.Draws.dist _).le.trans <| (h.fresh C H E S R _ _ _).trans hb
  rw [wide, chance_comp, composes]
  exact chains.2.2.2 _ _ _ _ (Sign.chance_nonneg ..) (chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left below _) le_rfl near)
/-- The game on stored shares, from the game with one ideal signer. -/
theorem handed_le {eK a} (r : Ranges C R eK a) (B) {b : ℝ} (hb : (sign C E).chance ((toSign R C H _).run ((toHeld R _).run B)) ≤ b) :
    (handed R C H given).chance ((guard R).run B) ≤ Z1 R.most H eK a b := by
  have six := hop6 _ _ (Sign.Top.dist E) R.most H (2 ^ C.bits) a
    ((asks R C H given).run ((passing (toHeld R _) _).run ((guard R).run B))) r.fits.most.2
    (Nat.pow_le_pow_right two_pos r.grid) r.order.1 r.order.2
  have e : 0 ≤ 1 - 1 / a := sub_nonneg.2 (div_le_one_of_le₀ r.order.1.le (by linarith [r.order.1]))
  refine (h.relayed C H E S R _ _ r.fits _).trans ((h.hop5 C H E S R eK a r _ _ _).trans
    ((add_comm _ _).trans_le (add_le_add_right (six.trans ?_) _)))
  exact rpow_le_rpow (mul_nonneg (exp_pos _).le (Sign.chance_nonneg ..))
    (mul_le_mul_of_nonneg_left ((h.known C H E S R eK a r B).trans hb) (exp_pos _).le) e
end
section
open Graupel.Proof.Sign Graupel.Proof.Two.Sign
variable {C : Caps} {E : Two.Sign.Engine} {L : Constants} {v : Gains}
/-- The game with no table, from a bound y on the simulated game. -/
theorem core_le (P : Premises C E L) (B) (p : Positive v) (b : v.Bounds Sign.Call.isOra B) {y : ℝ}
    (hy : (plain C E fun A => Stock.key.map (Common.image A)).chance (toInner.run B) ≤ y) :
    (core C E).chance B ≤ (√(eb C v + (Lock.advantages (Sign.setup C E) ((toLock C E).run (toInner.run B)) +
      gap (Sign.blocks E) ((toBlocks C E).run B ())) +
      phi ^ C.tries * (L.CG * (L.eγ + L.Fρ * keyTestRate⁻¹ * y) ^ (1 - 1 / 450 : ℝ) + L.est)) + xb C v) ^ 2 := by
  obtain ⟨cg, es, -, fρ, -⟩ := P.signs
  have b2 := (Sign.through v).2 B b
  have a12 := h.hop12 C E B v p b
  have a7 := chains.1 _ _ _ (h.hop7 C E (toInner.run B))
  have a8 := h.hop8 C E _ _ b2
  have a9 := h.hop9 C E _ _ P.grid p.under b2
  have a10 := h.hop10 C E _ _ p.under b2
  have u : (tried C E .sim).chance (toInner.run B) ≤ L.eγ + L.Fρ * keyTestRate⁻¹ * y := (h.hop15 C E L P _).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hy (mul_nonneg fρ (inv_nonneg.2 ENNReal.toReal_nonneg))) _)
  have a13 := chains.1 _ _ _ ((h.hop13 C E (toInner.run B)).trans (add_le_add_left (mul_le_mul_of_nonneg_left
    ((h.hop14 C E L P _).trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Sign.chance_nonneg ..) u (by norm_num)) cg) _)) (pow_nonneg phi_nonneg _)) _))
  simp only [Gains.under, max_self, mul_zero, add_zero] at a8 a9 a10
  have s (μ : ℝ) (m : ℕ) (h : 0 ≤ μ) := p 1 (Sign.own C) m μ h
  have ⟨_, e1, _⟩ := s eTau C.blocks (by unfold eTau; positivity)
  have ⟨_, e2, _⟩ := s eName C.blocks (by unfold eName; positivity)
  have ⟨x3, e3, _⟩ := s eCell C.tries (by unfold eCell; positivity)
  have ⟨x4, e4, _⟩ := s Lock.mass C.tries (by unfold Lock.mass; positivity)
  have ⟨_, _, x5, e5⟩ := s Sign.eSeed 0 (by unfold Sign.eSeed; positivity)
  have g3 : 0 ≤ gap (Sign.blocks E) ((toBlocks C E).run B ()) := abs_nonneg _
  have g4 : 0 ≤ Lock.advantages (Sign.setup C E) ((toLock C E).run (toInner.run B)) := sum_nonneg fun _ _ => abs_nonneg _
  have m1 : 0 ≤ eSmooth := by unfold eSmooth; positivity
  have m2 : 0 ≤ eApart := by unfold eApart; positivity
  have y0 : 0 ≤ L.eγ + L.Fρ * keyTestRate⁻¹ * y := (Sign.chance_nonneg ..).trans u
  have tail : 0 ≤ phi ^ C.tries * (L.CG * (L.eγ + L.Fρ * keyTestRate⁻¹ * y) ^ (1 - 1 / 450 : ℝ) + L.est) :=
    mul_nonneg (pow_nonneg phi_nonneg _) (add_nonneg (mul_nonneg cg (Real.rpow_nonneg y0 _)) es)
  have two {x : ℝ} (h : 0 ≤ x) : 0 ≤ 2 * x := mul_nonneg zero_le_two h
  have j := six a12 a7 a8 a9 a10 a13 (Sign.chance_nonneg _ _) (Sign.chance_nonneg _ _) (Sign.chance_nonneg _ _)
    (Sign.chance_nonneg _ _) (Sign.chance_nonneg _ _) tail (add_nonneg (add_nonneg (two e1) e2) g3) (add_nonneg m1 m2) e3
    (add_nonneg (two e4) g4) e5 m1 x3 (two x4) x5
  have := chains.2.2.1 _ _ (eb C v + (Lock.advantages (Sign.setup C E) ((toLock C E).run (toInner.run B)) +
      gap (Sign.blocks E) ((toBlocks C E).run B ())) +
      phi ^ C.tries * (L.CG * (L.eγ + L.Fρ * keyTestRate⁻¹ * y) ^ (1 - 1 / 450 : ℝ) + L.est)) _ (xb C v) _ 0
    (by unfold eb; linarith) (by unfold xb; linarith) j
  simpa only [add_zero] using chains.2.2.2 _ _ _ _ (Sign.chance_nonneg _ _) this
end
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Sign (phi eCell)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N)
omit h F T N C A in
theorem hinted_sign {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Two.Up.Held.Rosters S) (C : Sign.Caps) (H : ℕ) {X}
    (few : ∀ i, Leaves Key.Hinted (X i)) (i) : Leaves Key.Hinted ((toSign R C H _).run ((toHeld R _).run X) i) :=
  Key.leaves_run (P := Key.Hinted) (toSign R C H _) (Key.leaves_run (toHeld R _) few fun _ _ h => h) (fun _ _ h => h) i
omit h in
attribute [local irreducible] Leaves in
/-- No layer lets a signature with more than 55 hints through. -/
theorem hinted (i) : Leaves Key.Hinted (freshBlocks F T N C A i) :=
  LastMessage.hinted_inner (E := engine) (hinted_sign (rosters E T N C) caps 0 (Graupel.hinted F T N C A)) i
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 600 in
theorem sign_le {v : Gains} {M : ℕ} (p : Sign.Positive (atSign v M)) (b : (atSign v M).Bounds Sign.Call.isOra (central F T N C A)) :
    (sign caps engine).chance (central F T N C A) ≤ splitFactor * (advOpening F T N C A + advCircular F T N C A + proved.eK +
      (√(Sign.eb caps (atSign v M) + (advLock F T N C A + advGenerator F T N C A) + phi ^ caps.tries *
        (proved.CG * (proved.eγ + proved.Fρ * keyTestRate⁻¹ * (2 ^ (1.21 : ℝ) * advForgery F T N C A +
          LastMessage.beside v M)) ^ (1 - 1 / 450 : ℝ) + proved.est)) + Sign.xb caps (atSign v M)) ^ 2) := by
  have P := Actual.premised caps _ _ _ _ ready
  have b1 := (Sign.through _).1 engine _ b
  have y := h.ending caps engine.toEngine (freshBlocks F T N C A) _ rfl LastMessage.capped p.under.under
    ((Sign.through _).2 _ b1) (hinted F T N C A)
  simp only [Gains.under, max_self, mul_zero, add_zero] at y
  have y' := y.trans (le_of_le_of_eq (add_le_add_left (LastMessage.unseen_fold ENNReal.toReal_nonneg
    (p _ _ _ _ (by unfold eCell; positivity)).2.1) _) (add_assoc ..))
  have core := core_le h P _ p.under b1 y'
  have e : Sign.xb caps ((atSign v M).under (max · 1) 0) = Sign.xb caps (atSign v M) ∧
      Sign.eb caps ((atSign v M).under (max · 1) 0) = Sign.eb caps (atSign v M) := by
    simp only [Sign.xb, Sign.eb, Gains.under, max_self, mul_zero, add_zero, and_self]
  rw [e.1, e.2] at core
  have c : advGenerator F T N C A = _ := generator_eq (asks_blocks F T N C A)
  have d : advLock F T N C A = _ := sum_congr rfl fun m _ => lock_eq (lock_asks _ m _)
  rw [c, d]
  exact (h.rows _ (central F T N C A) P).trans (mul_le_mul_of_nonneg_left ((add_le_add_left core _).trans_eq (add_comm ..))
    (sq_nonneg _))
set_option exponentiation.threshold 600 in
theorem le_gained {ε v x e M} (tn : T ≤ N) (most : N ≤ 128) (few : #C < T) (pos : 0 ≤ ε) (right : E.Correct ε)
    (gains : v.Bounds Move.isOracle A) (parts : Commit.Parts Move.isOracle A x e) (sends : Sends Move.isOracle A M)
    (signs : Sign.Positive v) (signs' : ∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n) :
    forge F T N C A ≤ OneMore.gained N (advPrf F T N C A + advCollision F T N C A) ε (advOpening F T N C A + advCircular F T N C A)
      (advLock F T N C A + advGenerator F T N C A) (2 ^ (1.21 : ℝ) * advForgery F T N C A + LastMessage.beside v M) v x e M := by
  have r := ranged E T N C ε tn most few pos right
  have lim := Graupel.through E F T N C A tn most few v x e M gains parts sends signs signs'
  obtain ⟨g, s⟩ := Wide.through caps engine _ (rosters E T N C) (links F T N C) _ _ _ _ lim.gains lim.sends
  have w := (Up.Held.through caps 0 engine _ (rosters E T N C) Sign.Output _ _).2 _ (fun a _ _ => a) _ g s
  have sign := sign_le h F T N C A (v := v) (M := M) (fun _ _ _ _ u => signs _ _ _ _ u)
    ((counts_toSign (rosters E T N C) caps 0 _).gains w.2 le_rfl w.1)
  have wide := wide_le h (N := links F T N C) r.fits _ lim (handed_le h r _ sign)
  have a₁ := h.outer E F T N C A tn most few
  have a₂ := h.mus E F T N C A tn most few _ M gains sends
  have a₃ := h.mirrors E F T N C A tn most few
  refine le_trans ?_ (add_le_add_right wide _)
  linarith
omit h in
theorem signs : 0 ≤ advPrf F T N C A + advCollision F T N C A ∧ 0 ≤ advOpening F T N C A + advCircular F T N C A ∧
    0 ≤ advLock F T N C A + advGenerator F T N C A ∧ machinery F T N C A = advOpening F T N C A + advCircular F T N C A +
      (advLock F T N C A + advGenerator F T N C A) ∧ 0 ≤ 2 ^ (1.21 : ℝ) * advForgery F T N C A :=
  ⟨add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg, add_nonneg (abs_nonneg _) (abs_nonneg _),
    add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _), by unfold machinery; ring,
    mul_nonneg (rpow_nonneg zero_le_two _) ENNReal.toReal_nonneg⟩
omit h in
theorem forge_le_one : forge F T N C A ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one ..)
omit F T N C A in
theorem classical_of : UnforgeableAtRelease := fun E F T N C ε A qH M tn most few pos right b => by
  have gains : (Gains.counted qH).Bounds Move.isOracle A := (Hop.Pass.meets _ _ _ _ _).1 A qH fun x => (b x).1
  have main := le_gained h F T N C A tn most few pos right gains ((Commit.parted _ _ _ _ _).1 A _ gains)
    (fun x => (b x).2) (fun _ _ _ _ _ => by simp only [Gains.counted]; refine ⟨le_rfl, ?_, le_rfl, ?_⟩ <;> positivity)
    fun k n => ⟨le_rfl, by
      have := pairs_nonneg (k * qH + n); push_cast at this; simp only [Gains.counted]; positivity⟩
  obtain ⟨o, r, l, s, c⟩ := signs F T N C A
  exact OneMore.classical_fold (forge_le_one F T N C A) o most pos r l s c (LastMessage.counted_beside _ M) main
omit F T N C A in
theorem quantum_of : QuantumUnforgeableAtRelease := fun E F T N C ε B q d k M tn most few pos right cap b => by
  intro A
  have main := le_gained h F T N C A tn most few pos right (Mixed.meets _ _ _ _ _ B q d k cap).1
    (Mixed.meets _ _ _ _ _ B q d k cap).2 b
    (fun _ _ _ _ _ => by simp only [Mixed.mixed, Gains.quantum]; refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity)
    fun _ _ => ⟨by unfold Mixed.part Mixed.factor; positivity, le_rfl⟩
  obtain ⟨o, r, l, s, c⟩ := signs F T N C A
  exact OneMore.quantum_fold (forge_le_one F T N C A) o most pos r l s c (LastMessage.mixed_beside q d _ M) main
end Graupel.Release
