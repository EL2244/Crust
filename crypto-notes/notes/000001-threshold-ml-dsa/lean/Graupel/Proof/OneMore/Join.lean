import Graupel.Proof.OneMore.EndAll
import Graupel.Proof.OneMore.Num
import Graupel.Proof.OneMore.UpMirror
import Graupel.Proof.OneMore.UpMu
import Graupel.Proof.OneMore.UpOuter
import Graupel.Proof.OneMore.UpSplit
import Graupel.Proof.OneMore.UpThrough
import Graupel.Statement.OneMore.Claim
import Graupel.Filter.Main
open Common Common.Hop Common.Stock Graupel.LastMessage Graupel.Lock Graupel.Proof Graupel.Proof.Commit Graupel.Proof.Mixed Graupel.Proof.Two.Up.Held Graupel.Reductions
/-! # Graupel: the hops joined for one-more unforgeability -/
noncomputable section
namespace Graupel.Proof.Two.Sign.Blind
open Classical Finset Function Graupel.Proof.Games Common Graupel.Proof.Hops.Tool
open Common (Layer Gains)
variable {C : Caps} {E : Sign.Engine} {L : Constants} {v w : Gains}
/-- The bound on the game with no table, where the caller B' takes the place of B once the blocks are fresh. -/
theorem core_le' (P : Premises C E L) (B B') (p : Positive v) (p' : Positive w) (b : v.Bounds Sign.Call.isOra B)
    (b2 : w.Bounds Sign.Call.isOra B') (x1 : w.freshX 1 (Sign.own C) = v.freshX 1 (Sign.own C))
    (x2 : w.freshE 1 (Sign.own C) = v.freshE 1 (Sign.own C)) (x3' : w.hideX 1 (Sign.own C) = v.hideX 1 (Sign.own C))
    (x4' : w.hideE 1 (Sign.own C) = v.hideE 1 (Sign.own C))
    (step : (tried C E .real).chance (toInner.run B) ≤ (tried C E .real).chance B') {y : ℝ}
    (hy : (plain C E fun A => Stock.key.map (_root_.Common.image A)).chance B' ≤ y) :
    (core C E).chance B ≤ (√(eb C v + (advantages (setup C E) ((toLock C E).run B') + gap (blocks E) ((toBlocks C E).run B ())) +
      phi ^ C.tries * (L.CG * (L.eγ + L.Fρ * keyTestRate⁻¹ * y) ^ (1 - 1 / 450 : ℝ) + L.est)) + xb C v) ^ 2 := by
  obtain ⟨cg, es, -, fρ, -⟩ := P.signs
  have a12 := hop12 C E B v p b
  have a7 := chains.1 _ _ _ (step.trans (hop7 C E B'))
  have a8 := hop8 C E _ _ b2
  have a9 := hop9 C E _ _ P.grid p' b2
  have a10 := hop10 C E _ _ p' b2
  have u : (tried C E .sim).chance B' ≤ L.eγ + L.Fρ * keyTestRate⁻¹ * y := (hop15 C E L P _).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left hy (mul_nonneg fρ (inv_nonneg.2 ENNReal.toReal_nonneg))) _)
  have a13 := chains.1 _ _ _ ((hop13 C E B').trans (add_le_add_left (mul_le_mul_of_nonneg_left
    ((hop14 C E L P _).trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Sign.chance_nonneg ..) u (by norm_num)) cg) _)) (pow_nonneg phi_nonneg _)) _))
  rw [x1, x2] at a8 a9
  rw [x3', x4'] at a10
  have s (μ : ℝ) (m : ℕ) (h : 0 ≤ μ) := p 1 (Sign.own C) m μ h
  have ⟨_, e1, _⟩ := s eTau C.blocks (by unfold eTau; positivity)
  have ⟨_, e2, _⟩ := s eName C.blocks (by unfold eName; positivity)
  have ⟨x3, e3, _⟩ := s eCell C.tries (by unfold eCell; positivity)
  have ⟨x4, e4, _⟩ := s Lock.mass C.tries (by unfold Lock.mass; positivity)
  have ⟨_, _, x5, e5⟩ := s eSeed 0 (by unfold eSeed; positivity)
  have g3 : 0 ≤ gap (blocks E) ((toBlocks C E).run B ()) := abs_nonneg _
  have g4 : 0 ≤ advantages (setup C E) ((toLock C E).run B') := sum_nonneg fun _ _ => abs_nonneg _
  have m1 : 0 ≤ eSmooth := by unfold eSmooth; positivity
  have m2 : 0 ≤ eApart := by unfold eApart; positivity
  have y0 : 0 ≤ L.eγ + L.Fρ * keyTestRate⁻¹ * y := (Sign.chance_nonneg ..).trans u
  have tail : 0 ≤ phi ^ C.tries * (L.CG * (L.eγ + L.Fρ * keyTestRate⁻¹ * y) ^ (1 - 1 / 450 : ℝ) + L.est) :=
    mul_nonneg (pow_nonneg phi_nonneg _) (add_nonneg (mul_nonneg cg (Real.rpow_nonneg y0 _)) es)
  have two {x : ℝ} (h : 0 ≤ x) : 0 ≤ 2 * x := mul_nonneg zero_le_two h
  have j := six a12 a7 a8 a9 a10 a13 (Sign.chance_nonneg _ _) (Sign.chance_nonneg _ _) (Sign.chance_nonneg _ _)
    (Sign.chance_nonneg _ _) (Sign.chance_nonneg _ _) tail (add_nonneg (add_nonneg (two e1) e2) g3) (add_nonneg m1 m2) e3
    (add_nonneg (two e4) g4) e5 m1 x3 (two x4) x5
  have := chains.2.2.1 _ _ (eb C v + (advantages (setup C E) ((toLock C E).run B') + gap (blocks E) ((toBlocks C E).run B ())) +
      phi ^ C.tries * (L.CG * (L.eγ + L.Fρ * keyTestRate⁻¹ * y) ^ (1 - 1 / 450 : ℝ) + L.est)) _ (xb C v) _ 0
    (by unfold eb; linarith) (by unfold xb; linarith) j
  simpa only [add_zero] using chains.2.2.2 _ _ _ _ (Sign.chance_nonneg _ _) this
open Graupel.Proof.Two.Up Graupel.Proof.Two.Up.Held in
/-- The game with shares and added noise, from the game with one ideal party, for any last step. -/
theorem handed_le' {H} {S : Up.Setup E} {R : Rosters S} {eK a} (r : Ranges C R eK a) (u : Up.Held.Ends E Sign.Output) (B) (M)
    (b : v.Bounds Ask.isOra B) (m : Sends Ask.isOra B M) {y : ℝ}
    (hy : (Up.Held.passed v M).Bounds Sign.Call.isOra (caller R C H B) → (Held.signed C E u).chance (caller R C H B) ≤ y) :
    (handed R C H u).chance B ≤ Z1 R.most H eK a y := by
  have t := Held.through C H E S R Sign.Output
  have w := (t v M).2 _ (fun a _ _ => a) B b m
  exact (Held.relayed C H E S R _ _ _ u r.fits B).trans (Held.simulated C H E S R eK a r _ u _ _ (hy ((t _ (M + 2)).1 _ w.1 w.2)))
end Graupel.Proof.Two.Sign.Blind
namespace Graupel.OneMore
open Classical Finset Function Common Common.Threshold Real
open Common (Gains Sends)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Up (tests)
open Graupel.Proof.Actual (proved)
open Graupel.Proof.Mixed (mixed part)
open Graupel.Proof.Sign (phi eCell)

/-- Gains pass through the layers sift and drop. -/
def Tallied : Prop := ∀ (C : Sign.Caps) (v : Gains) (n : ℕ), 34 * C.tries + 3 ≤ n →
  (∀ (E : Proof.Sign.Engine) B, v.Bounds Sign.Call.isOra B → (v.under id n).Bounds Sign.Call.isOra ((sift C E).run B)) ∧
  ∀ B, v.Bounds Sign.Call.isOra B → (v.under id n).Bounds Sign.Call.isOra ((drop C).run B)
/-- The calls that each of the two layers makes, with room. -/
abbrev noting : ℕ := 2 ^ 66
def nearOnce (M : ℕ) : ℕ := own caps + (nearSign M - Sign.own caps)
theorem nearOnce_le (M : ℕ) : (nearOnce M : ℝ) ≤ 2 ^ 21 * M + 2 ^ 67 := by
  have a := (counts M).2.2.2
  have b : own caps ≤ Sign.own caps + 2 ^ 66 := by decide
  have c : Sign.own caps ≤ nearSign M := by unfold nearSign; omega
  exact_mod_cast (show nearOnce M ≤ 2 ^ 21 * M + 2 ^ 67 by unfold nearOnce; omega)
/-- The small terms beside the key-only forger's advantage. -/
def beside (v : Gains) (M : ℕ) : ℝ := 3 * v.freshE 2 (nearOnce M) (2 ^ 60) eCell +
  2 ^ 14 * v.freshX 2 (nearOnce M) (2 ^ 60) eCell ^ 2 + (looping v M + (1 / 2 ^ 198 + 1 / 2 ^ 300))
set_option exponentiation.threshold 6000 in
theorem counted_beside (qH M : ℕ) (top : calls qH M ≤ 2 ^ 256) :
    0 ≤ beside (Gains.counted qH) M ∧ beside (Gains.counted qH) M ≤ 1 / 2 ^ 197 := by
  have d := nearOnce_le M
  have a := looping_nonneg (Gains.counted qH) M; have b := counted_looping qH M top
  unfold beside
  generalize looping _ _ = l at a b
  simp only [Gains.counted, calls, eCell, Nat.cast_pow, Nat.cast_ofNat] at top ⊢
  exact ⟨by positivity, by linarith⟩
set_option exponentiation.threshold 6000 in
theorem mixed_beside (q d h M : ℕ) (top : d * q + calls (q + h) M ≤ 2 ^ 250) :
    0 ≤ beside (mixed q d h) M ∧ beside (mixed q d h) M ≤ 1 / 2 ^ 197 := by
  have k := nearOnce_le M
  have a := looping_nonneg (mixed q d h) M; have b := mixed_looping q d h M top
  have a0 : (0 : ℝ) ≤ d * q := by positivity
  unfold beside
  generalize looping _ _ = l at a b
  simp only [Mixed.mixed, Gains.quantum, calls, eCell, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add] at top ⊢
  rw [sq_sqrt (by positivity)]
  exact ⟨by positivity, by linarith⟩
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
theorem asks_blocks (A : Adversary F T N) : Asks ((Sign.Blind.toBlocks caps engine).run (tableless F T N C A) ()) (2 ^ 64) :=
  (Sign.Blind.labelled_shaped caps engine _ fun _ => calls_one _).2 (tableless F T N C A) ()
theorem asks_lock (A : Adversary F T N) (m : Fin 5) : Asks ((reduction (Sign.setup caps engine) m).run
    ((Sign.Blind.toLock caps engine).run (freshBlocks F T N C A)) ()) (2 ^ 60 * 768 * 64) :=
  lock_asks _ m _
/-- A field of the gains at the game with one ideal party, for one call. -/
theorem at_one (f : ℕ → ℕ → ℝ) (M n m : ℕ) (e : m = n + (nearSign M - Sign.own caps)) :
    f (max (max 1 2) 1) (n + 1 * (133 * (tests (sentWide M) + 4)) + 1 * (3 * (tests (sentWide M) + 2)) + 1 * (3 * tests (sentWide M)) +
      max 1 2 * (32 * (sentWide M + 2)) + max 1 2 * ownWide M) = f 2 m := by
  refine congrArg (f 2) (e.trans ?_).symm
  simp only [nearSign, show max 1 2 = 2 from rfl]; omega
/-- The gains below the layer sift, with room for the calls of both layers, and below the layer drop. -/
def atCore (v : Gains) (M : ℕ) : Gains := ((atSign v M).under id (noting + noting)).under (max · 1) 0
def atEnd (v : Gains) (M : ℕ) : Gains := ((((atSign v M).under id noting).under (max · 1) 0).under (max · 1) 0).under id noting
theorem own_le (M : ℕ) : Sign.own caps ≤ nearSign M := by unfold nearSign; omega
theorem end_eq (v : Gains) (M : ℕ) : 3 * (atEnd v M).freshE 1 (own caps) caps.tries eCell +
    2 ^ 14 * (atEnd v M).freshX 1 (own caps) caps.tries eCell ^ 2 + (max 0 ((atEnd v M).search 1 (Sign.own caps) (1 / 2 ^ 512)) +
      (1 / 2 ^ 198 + 1 / 2 ^ 300)) = beside (v.under id noting) M := by
  have := own_le M
  simp only [atEnd, beside, looping_eq, atSign, Up.Held.passed, atWide, Gains.under, id, max_self, mul_zero, add_zero, one_mul noting]
  rw [at_one (v.freshE · · caps.tries eCell) M _ (nearOnce M + 2 * noting) (by unfold nearOnce; omega),
    at_one (v.freshX · · caps.tries eCell) M _ (nearOnce M + 2 * noting) (by unfold nearOnce; omega),
    at_one (v.search · · (1 / 2 ^ 512)) M _ (nearSign M + 2 * noting) (by omega)]
  rfl
theorem core_eq (v : Gains) (M : ℕ) : Sign.eb caps (atCore v M) = Sign.eb caps (atSign (v.under id noting) M) ∧
    Sign.xb caps (atCore v M) = Sign.xb caps (atSign (v.under id noting) M) := by
  have := own_le M
  have at' (f : ℕ → ℕ → ℝ) := at_one f M (Sign.own caps + (noting + noting)) (nearSign M + 2 * noting) (by omega)
  rw [eb_eq, xb_eq]
  simp only [atCore, Sign.eb, Sign.xb, atSign, Up.Held.passed, atWide, Gains.under, id, max_self, mul_zero, add_zero,
    one_mul (noting + noting)]
  rw [at' (v.freshE · · caps.tries eCell), at' (v.freshE · · caps.tries Lock.mass), at' (v.hideE · · Sign.eSeed),
    at' (v.freshE · · caps.blocks Sign.eTau), at' (v.freshE · · caps.blocks Sign.eName),
    at' (v.freshX · · caps.tries eCell), at' (v.freshX · · caps.tries Lock.mass), at' (v.hideX · · Sign.eSeed),
    at' (v.freshX · · caps.blocks Sign.eTau), at' (v.freshX · · caps.blocks Sign.eName)]
  exact ⟨rfl, rfl⟩
theorem positive_under {v : Gains} (p : Sign.Positive v) (c k) : Sign.Positive (v.under c k) := fun _ _ _ _ h => p _ _ _ _ h
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 600 in
/-- The game with one ideal party, after the choice of one signature. -/
theorem sign_le (A : Adversary F T N) (ta : Tallied) (fair : 0.035 ≤ filterRate) {v : Gains} {M : ℕ}
    (dr : (Sign.Blind.tried caps engine .real).chance (toInner.run (tableless F T N C A)) ≤
      (Sign.Blind.tried caps engine .real).chance (freshBlocks F T N C A))
    (p : Sign.Positive (atSign v M)) (w : (atSign v M).Bounds Sign.Call.isOra (handed F T N C A)) :
    (Sign.Blind.sign caps engine).chance (central F T N C A) ≤ splitFactor * (advOpening F T N C A + advCircular F T N C A + proved.eK +
      (√(Sign.eb caps (atSign (v.under id noting) M) + (advLock F T N C A + advGenerator F T N C A) + phi ^ caps.tries *
        (proved.CG * (proved.eγ + proved.Fρ * keyTestRate⁻¹ * (2 ^ (1.21 : ℝ) * advForgery F T N C A +
          beside (v.under id noting) M)) ^ (1 - 1 / 450 : ℝ) + proved.est)) + Sign.xb caps (atSign (v.under id noting) M)) ^ 2) := by
  have P := Actual.premised caps _ _ _ _ ready
  have room : 34 * caps.tries + 3 ≤ noting := by decide
  have b : (atCore v M).Bounds Sign.Call.isOra (tableless F T N C A) :=
    (Sign.through _).1 engine _ ((ta caps _ (noting + noting) (by omega)).1 engine.toEngine _ w)
  have b' : (atEnd v M).Bounds Sign.Call.isOra (freshBlocks F T N C A) := (ta caps _ noting room).2 _
    ((Sign.through _).2 _ ((Sign.through _).1 engine _ ((ta caps _ noting room).1 engine.toEngine _ w)))
  have p' : Sign.Positive (atEnd v M) := positive_under (positive_under (positive_under (positive_under p _ _) _ _) _ _) _ _
  have y : (Sign.Blind.plain caps engine.toEngine fun A => Stock.key.map (_root_.Common.image A)).chance (freshBlocks F T N C A) ≤
      unseen * (√(advForgery F T N C A + _) + _) ^ 2 + _ :=
    ending fair caps engine.toEngine (toInner.run (tableless F T N C A)) _ rfl capped b'
  have fold := unseen_fold (x := (atEnd v M).freshX 1 (own caps) caps.tries eCell)
    (show 0 ≤ advForgery F T N C A from ENNReal.toReal_nonneg) (p' 1 (own caps) caps.tries eCell (by unfold eCell; positivity)).2.1
  have y' := (y.trans (add_le_add_left fold _)).trans_eq ((add_assoc ..).trans (congrArg _ (end_eq v M)))
  have core := Sign.Blind.core_le' P _ _ (positive_under (positive_under p id (noting + noting)) (max · 1) 0) p' b b'
    (by funext m μ; simp only [atEnd, Gains.under, id, max_self, mul_zero, add_zero, one_mul, add_assoc])
    (by funext m μ; simp only [atEnd, Gains.under, id, max_self, mul_zero, add_zero, one_mul, add_assoc])
    (by funext μ; simp only [atEnd, Gains.under, id, max_self, mul_zero, add_zero, one_mul, add_assoc])
    (by funext μ; simp only [atEnd, Gains.under, id, max_self, mul_zero, add_zero, one_mul, add_assoc]) dr y'
  have c : advGenerator F T N C A = _ := generator_eq (asks_blocks F T N C A)
  have d : advLock F T N C A = _ := sum_congr rfl fun m _ => lock_eq (asks_lock F T N C A m)
  rw [← (core_eq v M).1, ← (core_eq v M).2, c, d]
  exact (LastMessage.rows_hop (central F T N C A) P).trans (mul_le_mul_of_nonneg_left ((add_le_add_left core _).trans_eq (add_comm ..))
    (sq_nonneg _))
variable (n : ℕ) (A : ManyAdversary F T N)
theorem le_gained (si : Sifted) (dr : (Sign.Blind.tried caps engine .real).chance (toInner.run
      (tableless F T N C (packed F T N n A))) ≤ (Sign.Blind.tried caps engine .real).chance (freshBlocks F T N C (packed F T N n A)))
    (ta : Tallied) (fair : 0.035 ≤ filterRate) {ε v x e M} (tn : T ≤ N) (most : N ≤ 128)
    (few : #C < T) (pos : 0 ≤ ε) (right : E.Correct ε) (gains : v.Bounds Move.isOracle (packed F T N n A))
    (gains' : (v.under id noting).Bounds Move.isOracle (packed F T N n A))
    (parts : Commit.Parts Move.isOracle (packed F T N n A) x e) (sends : Sends Move.isOracle (packed F T N n A) M)
    (signs : Sign.Positive v) (signs' : ∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n) :
    let A' := packed F T N n A
    longer F T N C A' ≤ gained N (advPrf F T N C A' + advCollision F T N C A') ε (advOpening F T N C A' + advCircular F T N C A')
      (advLock F T N C A' + advGenerator F T N C A') (2 ^ (1.21 : ℝ) * advForgery F T N C A' + beside (v.under id noting) M)
      (v.under id noting) x e M := by
  intro A'
  have r := ranged E T N C ε tn most few pos right
  have lim := through E F T N C A' tn most few v x e M gains parts sends signs signs'
  have lim' := through E F T N C A' tn most few _ x e M gains' parts sends (positive_under signs _ _) signs'
  obtain ⟨g, s⟩ := Wide.through caps engine _ (rosters E T N C) (links F T N C) _ _ _ _ lim.gains lim.sends
  have low := Sign.Blind.handed_le' (H := 0) r present _ _ g s fun b => (si unpacks E F T N C n A).trans
    (sign_le F T N C A' ta fair (v := v) (M := M) dr (fun _ _ _ _ h => signs _ _ _ _ h) b)
  have wide := simulated caps 0 engine _ (rosters E T N C) (links F T N C) _ _ (fun a _ _ => a) present _ r.fits
    (fun _ _ _ _ _ _ => le_rfl) (fun _ _ _ => ⟨trivial, show True from trivial⟩) _ _ _ _ lim' _ low
  have a₁ := outer E F T N C A' tn most few
  have a₂ := mus E F T N C A' tn most few _ M gains' sends
  have a₃ := mirrors E F T N C A' tn most few (packed_light F T N n A)
  refine le_trans ?_ (add_le_add_right wide _)
  linarith

/-! ## The closed bounds -/
theorem counted_under (q k : ℕ) : (Gains.counted q).under id k = Gains.counted (q + k) := by
  simp only [Gains.counted, Gains.under, id, Gains.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (repeat funext _) <;> push_cast <;> ring
theorem mixed_under (q d h k : ℕ) : (mixed q d h).under id k = mixed q d (h + k) := by
  have e (a n : ℕ) : ((n + a * k : ℕ) : ℝ) + a * h = n + a * ((h + k : ℕ) : ℝ) := by push_cast; ring
  simp only [Mixed.mixed, Gains.quantum, Gains.under, id, e]
theorem longer_le_one (A : Adversary F T N) : longer F T N C A ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one ..)
theorem signs (A : Adversary F T N) : 0 ≤ advPrf F T N C A + advCollision F T N C A ∧ 0 ≤ advOpening F T N C A + advCircular F T N C A ∧
    0 ≤ advLock F T N C A + advGenerator F T N C A ∧ machinery F T N C A = advOpening F T N C A + advCircular F T N C A +
      (advLock F T N C A + advGenerator F T N C A) ∧ 0 ≤ 2 ^ (1.21 : ℝ) * advForgery F T N C A :=
  ⟨add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg, add_nonneg (abs_nonneg _) (abs_nonneg _),
    add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _), by unfold machinery; ring,
    mul_nonneg (rpow_nonneg zero_le_two _) ENNReal.toReal_nonneg⟩
theorem strong_of (si : Sifted) (dr : ∀ E (F : Primitives E) T N C n (A : ManyAdversary F T N),
    (Sign.Blind.tried caps engine .real).chance (toInner.run (tableless F T N C (packed F T N n A))) ≤
      (Sign.Blind.tried caps engine .real).chance (freshBlocks F T N C (packed F T N n A))) (ta : Tallied) :
    OneMoreUnforgeable ∧ QuantumOneMoreUnforgeable := by
  have pass {E} (F : Primitives E) (T N n) (A : ManyAdversary F T N) (M) (sends : Sends Move.isOracle A M) (v : Gains)
      (b : v.Bounds Move.isOracle A) : (v.under id (7 * n)).Bounds Move.isOracle (packed F T N n A) :=
    (Hops.tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (packs E F T N n A M sends).2.1).1 ⟨⟨0, 0, 0⟩⟩ A v _ (packs E F T N n A M sends).2.2 b
  have fair : 0.035 ≤ filterRate := Filter.rate
  refine ⟨fun E F T N C ε A qH M n tn most few pos right b => ?_, fun E F T N C ε B q d h M n tn most few pos right cap b => ?_⟩
  · intro A'
    have sends : Sends Move.isOracle A M := fun x => (b x).2.1
    have meet (k) : (Gains.counted (qH + k + 7 * n)).Bounds Move.isOracle A' := counted_under .. ▸ pass F T N n A M sends _
      ((Pass.meets _ _ _ _ _).1 A (qH + k) fun x => Law.calls_mono (b x).1 (Nat.le_add_right ..))
    have big : (Gains.counted (qH + 7 * n + noting)).Bounds Move.isOracle A' := by
      rw [Nat.add_right_comm]; exact meet noting
    have small : (Gains.counted (qH + 7 * n)).Bounds Move.isOracle A' := by simpa only [Nat.add_zero] using meet 0
    have main := le_gained F T N C n A si (dr E F T N C n A) ta fair tn most few pos right small (by rw [counted_under]; exact big)
      ((parted _ _ _ _ _).1 A' _ big) (packs E F T N n A M sends).1
      (fun _ _ _ _ _ => by simp only [Gains.counted]; refine ⟨le_rfl, ?_, le_rfl, ?_⟩ <;> positivity)
      fun k m => ⟨le_rfl, by
        have := pairs_nonneg (k * (qH + 7 * n + noting) + m); push_cast at this; simp only [Gains.counted]; push_cast; positivity⟩
    rw [counted_under] at main
    obtain ⟨o, r, l, s, c⟩ := signs F T N C A'
    exact (split E F T N C n A fun x => (b x).2.2).trans (add_le_add_right (classical_fold (longer_le_one F T N C A') o most pos r l s c
      (counted_beside _ M) main) _)
  · intro A A'
    have sends : Sends Move.isOracle A M := fun x => (b x).1
    have more (k) : B.Caps Move.isOracle 1 q d (h + k) :=
      ⟨cap.1, fun i => (cap.2 i).mono (fun _ u => u) le_rfl le_rfl (Nat.le_add_right ..)⟩
    have meet (k) : (mixed q d (h + k + 7 * n)).Bounds Move.isOracle A' := mixed_under .. ▸ pass F T N n A M sends _
      (Mixed.meets _ _ _ _ _ B q d _ (more k)).1
    have big : (mixed q d (h + 7 * n + noting)).Bounds Move.isOracle A' := by
      rw [Nat.add_right_comm]; exact meet noting
    have small : (mixed q d (h + 7 * n)).Bounds Move.isOracle A' := by simpa only [Nat.add_zero] using meet 0
    have parts : Commit.Parts Move.isOracle A' (Mixed.part q d (h + 7 * n + noting)) fun _ _ => 0 := by
      have := (parted _ _ _ _ _).2.2 _ _ _ _ (packing F T N n) _ _ A _ _ _ ⟨⟨0, 0, 0⟩⟩ (packs E F T N n A M sends).2.1
        (packs E F T N n A M sends).2.2 (Mixed.meets _ _ _ _ _ B q d _ (more noting)).2
      have e : Mixed.part q d (h + 7 * n + noting) = fun k m => Mixed.part q d (h + noting) (id k) (m + k * (7 * n)) := by
        funext k m; unfold Mixed.part; congr 1; push_cast; simp only [id]; ring
      rw [e]; exact this
    have main := le_gained F T N C n A si (dr E F T N C n A) ta fair tn most few pos right small (by rw [mixed_under]; exact big)
      parts (packs E F T N n A M sends).1
      (fun _ _ _ _ _ => by simp only [Mixed.mixed, Gains.quantum]; refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity)
      fun _ _ => ⟨by unfold Mixed.part Mixed.factor; positivity, le_rfl⟩
    rw [mixed_under] at main
    obtain ⟨o, r, l, s, c⟩ := signs F T N C A'
    exact (split E F T N C n A fun x => (b x).2).trans (add_le_add_right (quantum_fold (longer_le_one F T N C A') o most pos r l s c
      (mixed_beside q d _ M) main) _)
end Graupel.OneMore
