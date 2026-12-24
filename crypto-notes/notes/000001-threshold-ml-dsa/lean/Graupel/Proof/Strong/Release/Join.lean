import Graupel.Proof.Release.Join
import Graupel.Proof.Release.Sums
import Graupel.Proof.Strong.Release.Counts
import Graupel.Proof.Strong.Release.Split
import Graupel.Proof.Strong.Solvers
open Common Common.Hop Graupel.Proof Graupel.Proof.Commit Graupel.Proof.Hops Graupel.Reductions
/-! # Graupel: the hops joined for the strong and one-more forms at a true release -/
noncomputable section
namespace Graupel.Release.Marks
open Classical Finset Function Common Common.Threshold Real
open Common (Gains Sends)
open Graupel.Proof.Up (tests xa ea)
open Graupel.Proof.Actual (proved)

/-- All hops of the plan. -/
structure Hops : Prop where
  (outer : Outer) (mus : Mus) (mirrors : Mirrors) (upward : Upward) (waits : Waits) (agrees : Agrees)
  (known : Known) (rows : Rows) (hop12 : Hop12) (hop7 : Hop7) (hop8 : Hop8) (hop9 : Hop9)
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
      (h.agrees C H E S R N A fits).trans <| (Moment.renames.2 _ _ Up.Draws.dist _).le.trans <| (fresh C H E S R _ _ _).trans hb
  rw [wide, chance_comp, composes]
  exact chains.2.2.2 _ _ _ _ (Sign.chance_nonneg ..) (chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left below _) le_rfl near)
/-- The game on stored shares, from the game with one ideal signer. -/
theorem handed_le {eK a} (r : Ranges C R eK a) (B)
    (sound : ∀ v A i, Sign.Low.Gives (Sign.Low.trueAsk v i.1.rho A) (Sign.Low.Sound v ⟨i.1.rho, A, high i.1.T⟩) (B i))
    {b : ℝ} (hb : (sign C E).chance ((toSign R C H _).run ((toHeld R _).run B)) ≤ b) :
    (handed R C H given).chance ((guard R).run B) ≤ Z1 R.most H eK a b := by
  have six := hop6 _ _ (Sign.Top.dist E) R.most H (2 ^ C.bits) a
    ((asks R C H given).run ((passing (toHeld R _) _).run ((guard R).run B))) r.fits.most.2
    (Nat.pow_le_pow_right two_pos r.grid) r.order.1 r.order.2
  have e : 0 ≤ 1 - 1 / a := sub_nonneg.2 (div_le_one_of_le₀ r.order.1.le (by linarith [r.order.1]))
  refine (relayed C H E S R _ _ r.fits _).trans ((hop5 C H E S R eK a r _ _ _).trans
    ((add_comm _ _).trans_le (add_le_add_right (six.trans ?_) _)))
  exact rpow_le_rpow (mul_nonneg (exp_pos _).le (Sign.chance_nonneg ..))
    (mul_le_mul_of_nonneg_left ((h.known C H E S R eK a r B sound).trans hb) (exp_pos _).le) e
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
/-- The small terms beside the key-only forger's advantage. -/
def beside (v : Gains) (M : ℕ) : ℝ := 3 * (atSign v M).freshE 1 (OneMore.own caps + 2) caps.tries eCell +
  2 ^ 14 * (atSign v M).freshX 1 (OneMore.own caps + 2) caps.tries eCell ^ 2 +
    (max 0 ((atSign v M).search 1 (Sign.own caps) (1 / 2 ^ 512)) + (1 / 2 ^ 198 + 1 / 2 ^ 300))
omit h in
theorem beside_eq (v : Gains) (M : ℕ) : beside v M = 3 * v.freshE 2 (OneMore.nearOnce M + 2) (2 ^ 60) eCell +
    2 ^ 14 * v.freshX 2 (OneMore.nearOnce M + 2) (2 ^ 60) eCell ^ 2 + (looping v M + (1 / 2 ^ 198 + 1 / 2 ^ 300)) := by
  have := OneMore.own_le M
  simp only [beside, looping_eq, atSign, Up.Held.passed, atWide, Gains.under, id]
  rw [OneMore.at_one (v.freshE · · caps.tries eCell) M _ (OneMore.nearOnce M + 2) (by unfold OneMore.nearOnce; omega),
    OneMore.at_one (v.freshX · · caps.tries eCell) M _ (OneMore.nearOnce M + 2) (by unfold OneMore.nearOnce; omega),
    OneMore.at_one (v.search · · (1 / 2 ^ 512)) M _ (nearSign M) (by omega)]
  rfl
omit h in
theorem near_le (M : ℕ) : ((OneMore.nearOnce M + 2 : ℕ) : ℝ) ≤ 2 ^ 21 * M + 2 ^ 67 := by
  have a := (counts M).2.2.2
  have b : OneMore.own caps + 2 ≤ Sign.own caps + 2 ^ 66 := by decide
  have c := OneMore.own_le M
  exact_mod_cast (show OneMore.nearOnce M + 2 ≤ 2 ^ 21 * M + 2 ^ 67 by unfold OneMore.nearOnce; omega)
omit h in
set_option exponentiation.threshold 6000 in
theorem counted_beside (qH M : ℕ) (top : calls qH M ≤ 2 ^ 256) :
    0 ≤ beside (Gains.counted qH) M ∧ beside (Gains.counted qH) M ≤ 1 / 2 ^ 197 := by
  have d := near_le M
  have a := looping_nonneg (Gains.counted qH) M; have b := counted_looping qH M top
  rw [beside_eq]
  generalize looping _ _ = l, OneMore.nearOnce M + 2 = n at a b d
  simp only [Gains.counted, calls, eCell, Nat.cast_pow, Nat.cast_ofNat] at top ⊢
  exact ⟨by positivity, by linarith⟩
omit h in
set_option exponentiation.threshold 6000 in
theorem mixed_beside (q d k M : ℕ) (top : d * q + calls (q + k) M ≤ 2 ^ 250) :
    0 ≤ beside (Mixed.mixed q d k) M ∧ beside (Mixed.mixed q d k) M ≤ 1 / 2 ^ 197 := by
  have u := near_le M
  have a := looping_nonneg (Mixed.mixed q d k) M; have b := mixed_looping q d k M top
  have a0 : (0 : ℝ) ≤ d * q := by positivity
  rw [beside_eq]
  generalize looping _ _ = l, OneMore.nearOnce M + 2 = n at a b u
  simp only [Mixed.mixed, Gains.quantum, calls, eCell, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add] at top ⊢
  rw [sq_sqrt (by positivity)]
  exact ⟨by positivity, by linarith⟩
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 600 in
theorem sign_le {v : Gains} {M : ℕ} (p : Sign.Positive (atSign v M)) (b : (atSign v M).Bounds Sign.Call.isOra (central F T N C A)) :
    (sign caps engine).chance (central F T N C A) ≤ splitFactor * (advOpening F T N C A + advCircular F T N C A + proved.eK +
      (√(Sign.eb caps (atSign v M) + (advLock F T N C A + advGenerator F T N C A) + phi ^ caps.tries *
        (proved.CG * (proved.eγ + proved.Fρ * keyTestRate⁻¹ * (2 ^ (1.21 : ℝ) * advForgery F T N C A +
          beside v M)) ^ (1 - 1 / 450 : ℝ) + proved.est)) + Sign.xb caps (atSign v M)) ^ 2) := by
  have P := Actual.premised caps _ _ _ _ ready
  have b1 := (Sign.through _).1 engine _ b
  have y := h.ending Filter.rate caps engine.toEngine (freshBlocks F T N C A) _ rfl LastMessage.capped ((Sign.through _).2 _ b1)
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
variable (n : ℕ) (B : ManyAdversary F T N)
open Graupel.OneMore (packed packing packs advMsis counted_under mixed_under)
set_option exponentiation.threshold 600 in
theorem le_gained {ε v x e M} (tn : T ≤ N) (most : N ≤ 128) (few : #C < T) (pos : 0 ≤ ε) (right : E.Correct ε)
    (gains : v.Bounds Move.isOracle (packed F T N n B)) (parts : Commit.Parts Move.isOracle (packed F T N n B) x e)
    (sends : Sends Move.isOracle (packed F T N n B) M) (signs : Sign.Positive v) (signs' : ∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n) :
    let A := packed F T N n B
    beyond F T N C A ≤ OneMore.gained N (advPrf F T N C A + advCollision F T N C A) ε (advOpening F T N C A + advCircular F T N C A)
      (advLock F T N C A + advGenerator F T N C A) (2 ^ (1.21 : ℝ) * advForgery F T N C A + beside v M) v x e M := by
  intro A
  have r := ranged E T N C ε tn most few pos right
  have lim := Graupel.through E F T N C A tn most few v x e M gains parts sends signs signs'
  obtain ⟨g, s⟩ := Wide.through caps engine _ (rosters E T N C) (links F T N C) _ _ _ _ lim.gains lim.sends
  have w := (Up.Held.through caps 0 engine _ (rosters E T N C) Sign.Output _ _).2 _ (fun a _ _ => a) _ g s
  have sign := sign_le h F T N C A (v := v) (M := M) (fun _ _ _ _ u => signs _ _ _ _ u)
    ((counts_toSign (rosters E T N C) caps 0 _).gains w.2 le_rfl w.1)
  have wide := wide_le h (N := links F T N C) r.fits _ lim (handed_le h r _ (fun v A' i => Sign.Low.gives_handed _ _ fun _ _ _ =>
    Sign.Low.gives_control _ _ (Sign.Low.sound_wide v A' F T N C n OneMore.unpacks B i)) sign)
  have a₁ := h.outer E F T N C A tn most few
  have a₂ := h.mus E F T N C A tn most few _ M gains sends
  have a₃ := h.mirrors E F T N C A tn most few (OneMore.packed_light F T N n B)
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
theorem beyond_le_one : beyond F T N C A ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one ..)
omit h in
theorem pass {M} (sends : Sends Move.isOracle B M) (v : Gains) (b : v.Bounds Move.isOracle B) :
    (v.under id (7 * n)).Bounds Move.isOracle (packed F T N n B) :=
  (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (packs E F T N n B M sends).2.1).1 ⟨⟨0, 0, 0⟩⟩ B v _ (packs E F T N n B M sends).2.2 b
set_option exponentiation.threshold 600 in
/-- The packed list of a classical adversary. -/
theorem classical_packed {ε qH M} (tn : T ≤ N) (most : N ≤ 128) (few : #C < T) (pos : 0 ≤ ε) (right : E.Correct ε)
    (calls' : ∀ x, Law.Calls Move.isOracle (B x) qH) (sends : Sends Move.isOracle B M) : let A := packed F T N n B
    beyond F T N C A ≤ bound (calls (qH + 7 * n) M) ε (advPrf F T N C A + advCollision F T N C A) (machinery F T N C A)
      (2 ^ (1.21 : ℝ) * advForgery F T N C A) := by
  intro A
  have gains : (Gains.counted (qH + 7 * n)).Bounds Move.isOracle A := counted_under .. ▸ pass F T N n B sends _
    ((Pass.meets _ _ _ _ _).1 B qH calls')
  have main := le_gained h F T N C n B tn most few pos right gains ((Commit.parted _ _ _ _ _).1 A _ gains)
    (packs E F T N n B M sends).1
    (fun _ _ _ _ _ => by simp only [Gains.counted]; refine ⟨le_rfl, ?_, le_rfl, ?_⟩ <;> positivity)
    fun k m => ⟨le_rfl, by
      have := pairs_nonneg (k * (qH + 7 * n) + m); push_cast at this; simp only [Gains.counted]; push_cast; positivity⟩
  obtain ⟨o, r, l, s, c⟩ := signs F T N C A
  exact OneMore.classical_fold (beyond_le_one F T N C A) o most pos r l s c (counted_beside _ M) main
set_option exponentiation.threshold 600 in
/-- The packed list of the shadow of a quantum adversary. -/
theorem quantum_packed {ε q d k M} (tn : T ≤ N) (most : N ≤ 128) (few : #C < T) (pos : 0 ≤ ε) (right : E.Correct ε)
    (gains : (Mixed.mixed q d k).Bounds Move.isOracle B) (parts : Commit.Parts Move.isOracle B (Mixed.part q d k) fun _ _ => 0)
    (sends : Sends Move.isOracle B M) : let A := packed F T N n B
    beyond F T N C A ≤ quantumBound (d * q + calls (q + (k + 7 * n)) M) ε (advPrf F T N C A + advCollision F T N C A)
      (machinery F T N C A) (2 ^ (1.21 : ℝ) * advForgery F T N C A) := by
  intro A
  have parts' : Commit.Parts Move.isOracle A (Mixed.part q d (k + 7 * n)) fun _ _ => 0 := by
    have := (Commit.parted _ _ _ _ _).2.2 _ _ _ _ (packing F T N n) _ _ B _ _ _ ⟨⟨0, 0, 0⟩⟩ (packs E F T N n B M sends).2.1
      (packs E F T N n B M sends).2.2 parts
    have e : Mixed.part q d (k + 7 * n) = fun j m => Mixed.part q d k (id j) (m + j * (7 * n)) := by
      funext j m; unfold Mixed.part; congr 1; push_cast; simp only [id]; ring
    rw [e]; exact this
  have main := le_gained h F T N C n B tn most few pos right (mixed_under .. ▸ pass F T N n B sends _ gains) parts'
    (packs E F T N n B M sends).1
    (fun _ _ _ _ _ => by simp only [Mixed.mixed, Gains.quantum]; refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity)
    fun _ _ => ⟨by unfold Mixed.part Mixed.factor; positivity, le_rfl⟩
  obtain ⟨o, r, l, s, c⟩ := signs F T N C A
  exact OneMore.quantum_fold (beyond_le_one F T N C A) o most pos r l s c (mixed_beside q d _ M) main

/-! ## The layer that keeps the first signature -/
omit h
abbrev alone := Marked.Solver.mapping F T N fun y : Forgery types × Sig => ((y.1.origin, y.1.msg, [y.1.sig]) : Many)
theorem run_alone (A : StrongAdversary F T N) : (alone F T N).run A = single F T N A := Marked.Solver.run_mapping ..
theorem own_alone (A : StrongAdversary F T N) {M} (sends : Sends Move.isOracle A M) :
    (alone F T N).Own Move.isOracle (onBelow Move.isOracle) A 0 :=
  (tools.owns _ _ _ _ _ _ _ _ (alone F T N) Move.isOracle _ A M sends).2.1 (fun _ _ => 0) _ ⟨fun _ => le_rfl,
    fun x _ _ h => ⟨by show x.isOracle.toNat ≤ 0; simp [h], fun _ => Nat.zero_le _⟩, fun _ _ _ => trivial⟩
set_option exponentiation.threshold 600 in
theorem counted_collide (q M : ℕ) :
    (Gains.counted q).collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 384) ≤ calls (q + 7) M ^ 2 / 2 ^ 387 := by
  simp only [Gains.counted, calls]
  push_cast
  have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have m0 : (0 : ℝ) ≤ M := M.cast_nonneg
  generalize hx : (1 * q + 2 ^ 14 * (M + 2) : ℝ) = x
  have x0 : 0 ≤ x := by rw [← hx]; positivity
  have up : 2 * x ≤ 2 * (q + 7) + 2 ^ 21 * M + 2 ^ 66 := by rw [← hx]; linarith
  have := pow_le_pow_left₀ (by positivity) up 2
  nlinarith
set_option exponentiation.threshold 600 in
theorem mixed_collide (q d h M : ℕ) : (Mixed.mixed q d h).collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 384) ≤
    (d * q + calls (q + (h + 7)) M) * calls (q + (h + 7)) M / 2 ^ 379 := by
  have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have h0 : (0 : ℝ) ≤ h := h.cast_nonneg
  have m0 : (0 : ℝ) ≤ M := M.cast_nonneg
  have a0 : (0 : ℝ) ≤ d * q := by positivity
  simp only [Mixed.mixed, Mixed.collide, calls, Nat.cast_one, one_mul, mul_one, show max (2 - 1 : ℝ) 0 = 1 by norm_num]
  push_cast
  generalize hn : (16384 * (M + 2) + h : ℝ) = n
  generalize hK : (2 * (q + (h + 7)) + 2 ^ 21 * M + 2 ^ 66 : ℝ) = K
  have n0 : 0 ≤ n := by rw [← hn]; positivity
  have up : 2 * (q + n) ≤ K := by rw [← hn, ← hK]; linarith
  have K0 : 0 ≤ K := by linarith
  have X0 : 0 ≤ (d * q + K) * K / 2 ^ 384 := by positivity
  have s1 : √(d * q * (q + n) * (1 / 2 ^ 384)) ≤ 0.71 * √((d * q + K) * K / 2 ^ 384) := root_le (by norm_num) (by
    have := mul_le_mul (show d * q ≤ d * q + K by linarith) (show q + n ≤ K / 2 by linarith) (by linarith) (by linarith)
    nlinarith)
  have s2 : √(n * (q + n) * (1 / 2 ^ 384)) ≤ 0.5 * √((d * q + K) * K / 2 ^ 384) := root_le (by norm_num) (by
    have := mul_le_mul (show n ≤ (d * q + K) / 2 by linarith) (show q + n ≤ K / 2 by linarith) (by linarith) (by linarith)
    nlinarith)
  refine (pow_le_pow_left₀ (by positivity) (show _ ≤ 5.5 * √((d * q + K) * K / 2 ^ 384) by
    linarith [sqrt_nonneg ((d * q + K) * K / 2 ^ 384)]) 2).trans ?_
  rw [mul_pow, sq_sqrt X0]; linarith

theorem sifts {M} (sends : Sends Move.isOracle B M) : Sends Move.isOracle (sifted F T N n B) M ∧
    (sifting F T N n).Own Move.isOracle (onBelow Move.isOracle) B (4 * n) :=
  ⟨Up.sends_sifted F T N n sends, (Up.pays_sifting F T N n (d := 1) (k := 0) (e := 0)).own sends (k := 0) (fun x hx => by simp [hx])
    (by rintro (y | y); exacts [by cases h : y.isOracle <;> simp [onBelow, h], le_rfl]) (by omega)⟩

/-! ## The claims -/
include h
omit F T N C A B in
theorem more_of : OneMoreUnforgeableAtRelease ∧ QuantumOneMoreUnforgeableAtRelease :=
  ⟨fun E F T N C _ A _ _ n tn most few pos right b => (Up.splitMore E F T N C n A fun x => (b x).2.2).trans (add_le_add_right
    (classical_packed h F T N C n A tn most few pos right (fun x => (b x).1) fun x => (b x).2.1) _),
  fun E F T N C _ B q d k _ n tn most few pos right cap b => (Up.splitMore E F T N C n B.shadow fun x => (b x).2).trans
    (add_le_add_right (quantum_packed h F T N C n B.shadow tn most few pos right (Mixed.meets _ _ _ _ _ B q d k cap).1
      (Mixed.meets _ _ _ _ _ B q d k cap).2 fun x => (b x).1) _)⟩
omit F T N C A B in
theorem strong_of : StronglyUnforgeableAtRelease ∧ QuantumStronglyUnforgeableAtRelease := by
  refine ⟨fun E F T N C ε A qH M tn most few pos right b => ?_, fun E F T N C ε B q d k M tn most few pos right cap b => ?_⟩
  · exact (Up.splitStrong E F T N C A _ M ((Pass.meets _ _ _ _ _).1 A qH fun x => (b x).1) fun x => (b x).2).trans (add_le_add
      (add_le_add_right (counted_collide qH M) _) (classical_packed h F T N C 1 _ tn most few pos right
        (fun x => Law.calls_map.2 (b x).1) fun x => Law.calls_map.2 (b x).2))
  · obtain ⟨gains, parts⟩ := Mixed.meets _ _ _ _ _ B q d k cap
    have gains' := (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (Marked.Solver.profile_mapping F T N _)).1 ⟨()⟩ B.shadow _ _ (own_alone F T N _ b) gains
    have parts' := (Commit.parted _ _ _ _ _).2.2 _ _ _ _ (alone F T N) _ _ B.shadow _ _ _ ⟨()⟩ (Marked.Solver.profile_mapping F T N _)
      (own_alone F T N _ b) parts
    erw [run_alone] at gains' parts'
    rw [mixed_under] at gains'
    simp only [id, mul_zero, add_zero] at parts'
    exact (Up.splitStrong E F T N C B.shadow _ M gains b).trans (add_le_add (add_le_add_right (mixed_collide q d k M) _)
      (quantum_packed h F T N C 1 _ tn most few pos right gains' parts' fun x => Law.calls_map.2 (b x)))
omit F T N C A B in
theorem list_of : ListUnforgeableAtRelease ∧ QuantumListUnforgeableAtRelease :=
  ⟨fun E F T N C _ A _ _ n tn most few pos right b => (Up.hash_le F T N C n A fun x => (b x).2.2).trans (add_le_add_right
    (classical_packed h F T N C n A tn most few pos right (fun x => (b x).1) fun x => (b x).2.1) _),
  fun E F T N C _ B q d k _ n tn most few pos right cap b => (Up.hash_le F T N C n B.shadow fun x => (b x).2).trans
    (add_le_add_right (quantum_packed h F T N C n B.shadow tn most few pos right (Mixed.meets _ _ _ _ _ B q d k cap).1
      (Mixed.meets _ _ _ _ _ B q d k cap).2 fun x => (b x).1) _)⟩
omit F T N C A B in
theorem points_of : UnforgeableByPoints ∧ QuantumUnforgeableByPoints := by
  have more (k n : ℕ) : k + 11 * n = k + 4 * n + 7 * n := by omega
  refine ⟨fun E F T N C ε A qH M n tn most few pos right b => ?_, fun E F T N C ε B q d k M n tn most few pos right cap b => ?_⟩
  · obtain ⟨sends, own⟩ := sifts F T N n A fun x => (b x).2.1
    exact (Up.point_le F T N C n A fun x => (b x).2.2).trans (add_le_add_right (more .. ▸ classical_packed h F T N C n _ tn most few
      pos right (calls_layer (k := 1) (Up.profile_sifting F T N n) (by decide) own fun x => (b x).1) sends) _)
  · obtain ⟨gains, parts⟩ := Mixed.meets _ _ _ _ _ B q d k cap
    obtain ⟨sends, own⟩ := sifts F T N n B.shadow fun x => (b x).1
    have gains' := (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (Up.profile_sifting F T N n)).1 ⟨⟨0, 0, 0⟩⟩ B.shadow _ _ own gains
    have parts' := (Commit.parted _ _ _ _ _).2.2 _ _ _ _ (sifting F T N n) _ _ B.shadow _ _ _ ⟨⟨0, 0, 0⟩⟩
      (Up.profile_sifting F T N n) own parts
    have e : (fun j m => Mixed.part q d k (id j) (m + j * (4 * n))) = Mixed.part q d (k + 4 * n) := by
      funext j m; unfold Mixed.part; congr 1; push_cast; simp only [id]; ring
    rw [mixed_under] at gains'
    rw [e] at parts'
    exact (Up.point_le F T N C n B.shadow fun x => (b x).2).trans (add_le_add_right
      (more .. ▸ quantum_packed h F T N C n _ tn most few pos right gains' parts' sends) _)
end Graupel.Release.Marks
