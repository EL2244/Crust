import Graupel.Proof.Release.EndAll
import Graupel.Proof.Release.SignCore
import Graupel.Turns.Whole.Proof.HeldCount
import Graupel.Turns.Whole.Proof.MoreCount
import Graupel.Turns.Whole.Proof.Name
import Graupel.Turns.Whole.Proof.Opening.NumGains
import Graupel.Turns.Whole.Proof.Pass.Plan
import Graupel.Turns.Whole.Proof.Through
/-! # Graupel with tokens: the hops joined for the count at a pass -/
noncomputable section
namespace Graupel.Turns.Whole.Pass
open Classical Finset Function Common Common.Threshold Common.Hop Real
open Graupel.Proof Graupel.Proof.Hops Graupel.Proof.Two Graupel.Proof.Two.Whole.Wide
open Graupel.Proof.Up (tests xa ea)
open Graupel.Proof.Actual (proved)
open Graupel.Proof.Mixed (mixed part)
open Graupel.Proof.Sign (phi eCell eTau eName eSeed eSmooth eApart)
open Graupel.Proof.Sign.Tokens (eToken eMask flag eb xb ownMasks toTokens fresh Paid)
open Graupel.Reductions (toCore toInner)
open Graupel.Release (given)

/-- The hops that other files prove. -/
structure Hops : Prop where
  (split : Split) (outer : Outer) (mus : Mus) (mirrors : Mirrors) (upward : Upward) (waits : Waits) (agrees : Agrees)
  (fresh : Fresh) (relayed : Relayed) (hop5 : Hop5) (known : Known) (masked : Masked) (carried : Carried) (rows : Rows)
  (hop12 : Hop12) (hop7 : Hop7) (hop8 : Hop8) (hop9 : Hop9) (raised : Raised) (hidden : Hidden) (capped : Capped)

/-! ## The closed bounds, from a bound over gains -/
/-- The bound over gains, for the terms o on the PRF and the hash, r on the rows, l on the lock and the generator, and c on
the key. -/
def gained (N : ℕ) (o ε r l c : ℝ) (v : Gains) (x e : ℕ → ℕ → ℝ) (M : ℕ) : ℝ :=
  o + 1 / 2 ^ 257 + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512) + 2 ^ (-1248 : ℝ) +
    (√(ε + 2 ^ (-194 : ℝ) + (exp (Flood.lnR N 0) * (splitFactor * (eMask + (r + proved.eK +
      (√(eb caps (atSign v M) + l + caps.tries * eToken + phi ^ caps.tries *
      (proved.CG * (proved.eγ + proved.Fρ * keyTestRate⁻¹ * (c + beside v M)) ^
        (1 - 1 / 450 : ℝ) + proved.est)) + xb caps (atSign v M)) ^ 2)))) ^ (1 - 1 / 4096 : ℝ) +
      ea caps engine.toEngine (atWide v M) (shifted e M) (sentWide M)) +
      xa caps engine.toEngine (atWide v M) (shifted x M) (sentWide M)) ^ 2
section
variable {N : ℕ} {a o ε r l c : ℝ} (one : a ≤ 1) (o0 : 0 ≤ o) (most : N ≤ 128) (pos : 0 ≤ ε) (r0 : 0 ≤ r) (l0 : 0 ≤ l) (c0 : 0 ≤ c)
include one o0 most pos r0 l0 c0
set_option exponentiation.threshold 600 in
theorem classical_fold {qH M : ℕ} (main : a ≤ gained N o ε r l c (Gains.counted qH) (fun _ _ => 0)
    (fun k n => (Gains.counted qH).factor k n (2 ^ 512)) M) :
    a ≤ tokensBound (calls qH M) ε o (r + l + 2 ^ (-131.9 : ℝ)) c := by
  obtain ⟨m0, k1, k2⟩ := tokens_le
  have j := rejection_nonneg c0
  have n0 := calls_nonneg qH M; have n2 := sq_nonneg (calls qH M)
  unfold tokensBound
  rcases le_total (2 ^ 256) (calls qH M) with top | top
  · refine one.trans ((one_le_rpow ?_ (by norm_num)).trans (le_add_of_nonneg_left (by linarith)))
    have := pow_le_pow_left₀ (by positivity) top 2
    linarith
  obtain ⟨e0, out⟩ := counted_outside qH M
  obtain ⟨x0, b0, ins⟩ := counted_inside qH M
  obtain ⟨s0, s1⟩ := counted_beside qH M top
  have j' := LastMessage.rejection_le c0 s0 s1
  have g0 := gate_nonneg (add_nonneg c0 s0)
  have k0 : 0 ≤ proved.eK := rpow_nonneg zero_le_two _
  rw [gained, xa_eq, ← mul_assoc _ splitFactor, x0, add_zero, sq_sqrt (by linarith)] at main
  generalize phi ^ caps.tries * _ = g at main g0 j'
  generalize hZ : eMask + _ = W at main
  have Z0 : 0 ≤ W := by linarith
  have p0 : 0 ≤ exp (Flood.lnR N 0) * splitFactor * W := mul_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg _)) Z0
  have p' : (exp (Flood.lnR N 0) * splitFactor * W) ^ (1 - 1 / 4096 : ℝ) ≤ (1.048 * W) ^ (4095 / 4096 : ℝ) := by
    rw [show (1 - 1 / 4096 : ℝ) = 4095 / 4096 by norm_num]
    exact rpow_le_rpow p0 (mul_le_mul_of_nonneg_right (flood_le most) Z0) (by norm_num)
  have p1 := rpow_nonneg p0 (1 - 1 / 4096); have p2 := rpow_nonneg zero_le_two (-194 : ℝ)
  rw [show (Gains.counted qH).hideX _ _ _ = 0 from rfl, add_zero, add_zero,
    sq_sqrt (add_nonneg (add_nonneg (add_nonneg pos p2) p1) e0)] at main
  generalize (exp (Flood.lnR N 0) * splitFactor * W) ^ (1 - 1 / 4096 : ℝ) = u at main p'
  generalize ea _ _ _ _ _ = w at main out
  refine (fold (δ := calls qH M ^ 2 / 2 ^ 514 + calls qH M / 2 ^ 320 + 1 / 2 ^ 193) (c := 1.048) (θ := 4095 / 4096) one
    (add_nonneg o0 pos) (by linarith) Z0 (by norm_num) (by norm_num) (by norm_num) ?_).trans
    (add_le_add_right (rpow_le_rpow (by linarith) ?_ (by norm_num)) _)
  all_goals linarith
set_option exponentiation.threshold 600 in
theorem quantum_fold {q d h M : ℕ} (main : a ≤ gained N o ε r l c (mixed q d h) (part q d h) (fun _ _ => 0) M) :
    a ≤ quantumTokensBound (d * q + calls (q + h) M) ε o (r + l + 2 ^ (-131.9 : ℝ)) c := by
  obtain ⟨m0, k1, k2⟩ := tokens_le
  have j := rejection_nonneg c0
  rcases le_total (2 ^ 250) (d * q + calls (q + h) M) with top | top
  · refine one.trans (le_add_of_nonneg_of_le o0 (one_le_pow₀ ?_))
    exact le_add_of_nonneg_of_le (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) ((one_le_div (by positivity)).2 top)
  obtain ⟨δ0, δ1⟩ := mixed_beside q d h M top
  have j' := LastMessage.rejection_le c0 δ0 δ1
  have g0 := gate_nonneg (add_nonneg c0 δ0)
  have k0 : 0 ≤ proved.eK := rpow_nonneg zero_le_two _
  obtain ⟨x0, b0, s, s0, ins, ins'⟩ := mixed_inside q d h M
  obtain ⟨x1, e0, t, y, t0, y0, col, out, out'⟩ := mixed_outside q d h M
  rw [gained, ← mul_assoc _ splitFactor, ← add_assoc eMask, col] at main
  unfold quantumTokensBound
  generalize phi ^ caps.tries * _ = g at main g0 j'
  generalize eb _ _ = eb at main b0 ins
  generalize xb _ _ = xb at main x0 ins'
  generalize ea _ _ _ _ _ = e at main e0 out
  generalize xa _ _ _ _ _ = x at main x1 out'
  have low := gather (c := eMask + (r + proved.eK)) (y := 0) (b := eb + l + caps.tries * eToken + g)
    (b' := r + l + 2 ^ (-131.9 : ℝ) + rejection c)
    (by linarith) le_rfl (by linarith) x0 s0 (by linarith) (by linarith) ((add_zero xb).symm ▸ ins')
  rw [zero_pow two_ne_zero, add_zero] at low
  generalize hZ : eMask + _ + _ = W at main low
  have Z0 : 0 ≤ W := by rw [← hZ]; exact add_nonneg (add_nonneg m0 (add_nonneg r0 k0)) (sq_nonneg _)
  have p0 : 0 ≤ exp (Flood.lnR N 0) * splitFactor * W := mul_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg _)) Z0
  have p' := rpow_le_rpow p0 (mul_le_mul (flood_le most) low Z0 (by norm_num)) (show 0 ≤ (4095 / 4096 : ℝ) by norm_num)
  have p1 := rpow_nonneg p0 (4095 / 4096)
  rw [show (1 - 1 / 4096 : ℝ) = 4095 / 4096 by norm_num] at main
  generalize (exp (Flood.lnR N 0) * splitFactor * W) ^ (4095 / 4096 : ℝ) = u at main p' p1
  dsimp only
  generalize (1.048 * _ : ℝ) ^ (4095 / 4096 : ℝ) = u' at p' ⊢
  have f1 := Flood.two_small (k := 1248) 300 (by norm_num)
  have f2 := Flood.two_small (k := 194) 194 (by norm_num)
  have f3 : (1 : ℝ) / 2 ^ 193 = 2 ^ (-193 : ℝ) := by rw [rpow_neg zero_le_two, one_div]; norm_num
  have f4 := rpow_nonneg zero_le_two (-1248 : ℝ); have f5 := rpow_nonneg zero_le_two (-194 : ℝ)
  generalize (2 : ℝ) ^ (-1248 : ℝ) = w at main f1 f4
  generalize (2 : ℝ) ^ (-194 : ℝ) = w' at main f2 f5
  rw [← f3]
  have up := gather (c := 1 / 2 ^ 257 + w) (b := ε + w' + u + e) (b' := ε + 1 / 2 ^ 193 + u') (by linarith) y0 (by linarith) x1 t0
    (by linarith) (by linarith) out'
  rw [add_assoc (√_)]
  linarith
end

/-! ## The chain -/
variable (h : Hops)
include h
section
open Graupel.Proof.Two.Up.Tokens.Held (Rosters Fits Ranges toHeld caller Z1)
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} {R : Rosters S} {N : Tokens.Links S} {C : Sign.Caps} {H : ℕ}
/-- The game on single attempts, from the game on stored shares. -/
theorem wide_le (fits : Fits R) (A : Tokens.Caller C S Sign.Output) {g x e M} (l : Tokens.Limits C A g x e M) {b : ℝ}
    (hb : (handed R C H given).chance ((guard R).run ((Tokens.toHanded R N C _).run ((Tokens.control R N C _).run A))) ≤ b) :
    (wide R N C H).chance A ≤ (√(b + ea C E g e M) + xa C E g x M) ^ 2 := by
  obtain ⟨u1, u2, u3⟩ := h.upward C H E S R N A g x e M l
  have k : tests M + 1 * (Up.own M - 32 * (M + 2)) + 1 * (32 * (M + 2)) = tests M + Up.own M := by unfold Up.own; omega
  have μ : 0 ≤ Commit.eSeed (Up.seals C E) := by unfold Commit.eSeed; positivity
  have near := Commit.bound (Up.seals C E) _ _ _ _ _ u1 u2 u3 (l.pos _ _ 0 _ μ).2.2.2 (l.signs ..).1 (l.signs ..).2
  simp only [Gains.under, id, k] at near
  have below := (h.waits C H E S R N A).trans <|
    (Up.Pad.uniform (Tokens.pads R N) (fun x y e => Tokens.names E S N x y (congrArg Prod.snd e)) _).trans <|
      (h.agrees C H E S R N A fits).trans <| (Moment.renames.2 _ _ Up.Tokens.Draws.dist _).le.trans <|
        (h.fresh C H E S R _ _ _).trans hb
  rw [wide, chance_comp, composes]
  exact chains.2.2.2 _ _ _ _ (Sign.chance_nonneg ..) (chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left below _) le_rfl near)
/-- The game on stored shares, from the game with one ideal signer with tokens. -/
theorem handed_le {eK a} (r : Ranges C R eK a) (B) {b : ℝ} (hb : (tokens C E).chance (caller R C H B) ≤ b) :
    (handed R C H given).chance ((guard R).run B) ≤ Z1 R.most H eK a b := by
  have o := r.base.order
  have six := Up.Held.hop6 _ _ (Sign.Top.dist E) R.most H (2 ^ C.bits) a
    ((asks R C H given).run ((Release.passing (toHeld R _) _).run ((guard R).run B))) r.base.fits.most.2
    (Nat.pow_le_pow_right two_pos r.base.grid) o.1 o.2
  have e : 0 ≤ 1 - 1 / a := sub_nonneg.2 (div_le_one_of_le₀ o.1.le (by linarith [o.1]))
  refine (h.relayed C H E S R _ _ r.fits _).trans ((h.hop5 C H E S R eK a r _ _ _).trans
    ((add_comm _ _).trans_le (add_le_add_right (six.trans ?_) _)))
  exact rpow_le_rpow (mul_nonneg (exp_pos _).le (Sign.chance_nonneg ..))
    (mul_le_mul_of_nonneg_left ((h.known C H E S R eK a r B).trans hb) (exp_pos _).le) e
end
section
open Graupel.Proof.Sign
variable {C : Caps} {E : Two.Sign.Engine} {L : Constants} {v : Gains}
/-- The game with no table, from a bound y on the simulated game. -/
theorem core_le (P : Premises C E L) (B : Tokens.Caller E) (p : Positive v)
    (b : ∀ r, v.Bounds Sign.Call.isOra ((toCore E).run ((toTokens E r).run B))) (few : Paid (fresh E none B)) {y : ℝ}
    (hy : (Release.plain C E fun A => Stock.key.map (Common.image A)).chance (fresh E none B) ≤ y) :
    (core C E).chance ((toCore E).run ((toTokens E flag).run B)) ≤
      (√(Tokens.eb C v + (Lock.advantages (Sign.setup C E) ((toLock C E).run (fresh E flag B)) +
        gap (Sign.blocks E) ((toBlocks C E).run ((toCore E).run ((toTokens E flag).run B)) ())) + C.tries * eToken +
        phi ^ C.tries * (L.CG * (L.eγ + L.Fρ * keyTestRate⁻¹ * y) ^ (1 - 1 / 450 : ℝ) + L.est)) + Tokens.xb C v) ^ 2 := by
  obtain ⟨cg, es, -, fρ, -⟩ := P.signs
  have b2 (r) : (v.under (max · 1) 0).Bounds Sign.Call.isOra (fresh E r B) := (Sign.through v).2 _ (b r)
  have a12 := h.hop12 C E _ v p (b flag)
  have a7 := chains.1 _ _ _ (h.hop7 C E (fresh E flag B))
  have a8 := h.hop8 C E _ _ (b2 flag)
  have a9 := h.hop9 C E _ _ P.grid p.under (b2 flag)
  have a16 := chains.1 _ _ _ (h.raised C E B P.grid)
  have a10 := chains.1 _ _ _ (h.hidden C E _ few)
  have u : (Release.tried C E .sim).chance (fresh E none B) ≤ L.eγ + L.Fρ * keyTestRate⁻¹ * y := (Release.hop15 C E L P _).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hy (mul_nonneg fρ (inv_nonneg.2 ENNReal.toReal_nonneg))) _)
  have a13 := chains.1 _ _ _ ((Release.hop13 C E (fresh E none B)).trans (add_le_add_left (mul_le_mul_of_nonneg_left
    ((Release.hop14 C E L P _).trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Sign.chance_nonneg ..) u (by norm_num)) cg) _)) (pow_nonneg phi_nonneg _)) _))
  simp only [Gains.under, max_self, mul_zero, add_zero] at a8 a9
  have s (μ : ℝ) (m : ℕ) (h : 0 ≤ μ) := p 1 (Sign.own C) m μ h
  have ⟨_, e1, _⟩ := s eTau C.blocks (by unfold eTau; positivity)
  have ⟨_, e2, _⟩ := s eName C.blocks (by unfold eName; positivity)
  have ⟨x3, e3, _⟩ := s eCell C.tries (by unfold eCell; positivity)
  have ⟨x4, e4, _⟩ := s Lock.mass C.tries (by unfold Lock.mass; positivity)
  have e5 : 0 ≤ (C.tries + C.tries) * Sign.eSeed := by unfold Sign.eSeed; positivity
  have g3 : 0 ≤ gap (Sign.blocks E) ((toBlocks C E).run ((toCore E).run ((toTokens E flag).run B)) ()) := abs_nonneg _
  have g4 : 0 ≤ Lock.advantages (Sign.setup C E) ((toLock C E).run (fresh E flag B)) := sum_nonneg fun _ _ => abs_nonneg _
  have m1 : 0 ≤ eSmooth := by unfold eSmooth; positivity
  have m2 : 0 ≤ eApart := by unfold eApart; positivity
  have m3 : 0 ≤ C.tries * eToken := by unfold eToken; positivity
  have y0 : 0 ≤ L.eγ + L.Fρ * keyTestRate⁻¹ * y := (Sign.chance_nonneg ..).trans u
  have tail : 0 ≤ phi ^ C.tries * (L.CG * (L.eγ + L.Fρ * keyTestRate⁻¹ * y) ^ (1 - 1 / 450 : ℝ) + L.est) :=
    mul_nonneg (pow_nonneg phi_nonneg _) (add_nonneg (mul_nonneg cg (Real.rpow_nonneg y0 _)) es)
  have two {x : ℝ} (h : 0 ≤ x) : 0 ≤ 2 * x := mul_nonneg zero_le_two h
  have a11 := Sign.join a16 a10 (Sign.chance_nonneg _ _) (Sign.chance_nonneg _ _) m3 e5 le_rfl
  have j := six a12 a7 a8 a9 a11 a13 (Sign.chance_nonneg _ _) (Sign.chance_nonneg _ _) (Sign.chance_nonneg _ _)
    (Sign.chance_nonneg _ _) (Sign.chance_nonneg _ _) tail (add_nonneg (add_nonneg (two e1) e2) g3) (add_nonneg m1 m2) e3
    (add_nonneg (two e4) g4) (add_nonneg m3 e5) m1 x3 (two x4) (add_nonneg le_rfl le_rfl)
  have := chains.2.2.1 _ _ (Tokens.eb C v + (Lock.advantages (Sign.setup C E) ((toLock C E).run (fresh E flag B)) +
      gap (Sign.blocks E) ((toBlocks C E).run ((toCore E).run ((toTokens E flag).run B)) ())) + C.tries * eToken +
      phi ^ C.tries * (L.CG * (L.eγ + L.Fρ * keyTestRate⁻¹ * y) ^ (1 - 1 / 450 : ℝ) + L.est)) _ (Tokens.xb C v) _ 0
    (by unfold Tokens.eb; linarith) (by unfold Tokens.xb; linarith) j
  simpa only [add_zero] using chains.2.2.2 _ _ _ _ (Sign.chance_nonneg _ _) this
end
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party} {A : Adversary F Z (Forgery types)}
omit h in
attribute [local irreducible] Layer.run Leaves in
set_option exponentiation.threshold 600 in
theorem plain_le {v M} (p : Sign.Positive (atSign v M)) (b : (atSign v M).Bounds Sign.Call.isOra (Opening.carried F Z C A none)) :
    (Release.plain caps engine fun A => Stock.key.map (image A)).chance (Opening.freshBlocks F Z C A none) ≤
      2 ^ (1.21 : ℝ) * advForgery F Z C A + beside v M := by
  have b' : (((atSign v M).under (max · 1) 0).under (max · 1) 0).Bounds Sign.Call.isOra (Opening.freshBlocks F Z C A none) :=
    (Sign.through _).2 _ ((Sign.through _).1 engine _ b)
  have hinted := Opening.hinted F Z C A
  unfold advForgery beside looping
  generalize Opening.freshBlocks F Z C A none = B at *
  generalize atSign v M = u at *
  have y := Release.ending caps engine.toEngine B _ rfl LastMessage.capped p.under.under b' hinted
  simp only [Gains.under, max_self, mul_zero, add_zero] at y
  exact y.trans (le_of_le_of_eq (add_le_add_left (LastMessage.unseen_fold ENNReal.toReal_nonneg
    (p _ _ _ _ (by unfold eCell; positivity)).2.1) _) (add_assoc ..))
attribute [local irreducible] Law.Calls Sign.Tokens.Pays in
set_option exponentiation.threshold 600 in
theorem tokens_le' {v M} (p : Sign.Positive (atSign v M)) (b : ∀ o, (atSign v M).Bounds Sign.Call.isOra (Opening.carried F Z C A o)) :
    (tokens caps engine).chance (Opening.central F Z C A) ≤ splitFactor * (eMask + (advOpening F Z C A + advCircular F Z C A + proved.eK +
      (√(eb caps (atSign v M) + (advLock F Z C A + advGenerator F Z C A) + caps.tries * eToken + phi ^ caps.tries *
        (proved.CG * (proved.eγ + proved.Fρ * keyTestRate⁻¹ * (2 ^ (1.21 : ℝ) * advForgery F Z C A + beside v M)) ^
          (1 - 1 / 450 : ℝ) + proved.est)) + xb caps (atSign v M)) ^ 2)) := by
  have P := Actual.premised caps _ _ _ _ ready
  have core := core_le h P ((ownMasks engine).run (Opening.central F Z C A)) p.under (fun r => (Sign.through _).1 engine _ (b r))
    (Sign.Tokens.masks_few none _) (Opening.fresh_eq none ▸ plain_le p (b none))
  have e : xb caps ((atSign v M).under (max · 1) 0) = xb caps (atSign v M) ∧
      eb caps ((atSign v M).under (max · 1) 0) = eb caps (atSign v M) := by
    simp only [xb, eb, Gains.under, max_self, mul_zero, add_zero, and_self]
  rw [e.1, e.2] at core
  have c : advGenerator F Z C A = _ := generator_eq (h.capped.2.2 _)
  have d : advLock F Z C A = _ := sum_congr rfl fun m _ => lock_eq (lock_asks _ m _)
  rw [c, d]
  exact ((h.masked caps engine _).trans ((h.carried caps engine _).trans (add_le_add_left ((h.rows _ _ P).trans
    (mul_le_mul_of_nonneg_left ((add_le_add_left core _).trans_eq (add_comm ..)) (sq_nonneg _))) _))).trans under_split
set_option exponentiation.threshold 600 in
theorem le_gained {ε v x e M} (fit : Z.Fit) (few : #C ≤ Z.f) (pos : 0 ≤ ε) (right : E.Correct ε)
    (gains : v.Bounds Move.isOracle A) (parts : Commit.Parts Move.isOracle A x e) (sends : Sends Move.isOracle A M)
    (signs : Sign.Positive v) (signs' : ∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n) :
    chance F Z (clean F Z) C A ≤ gained Z.N (outer F Z C A) ε (advOpening F Z C A + advCircular F Z C A)
      (advLock F Z C A + advGenerator F Z C A) (2 ^ (1.21 : ℝ) * advForgery F Z C A) v x e M := by
  have r := ranged E Z C ε fit few pos right
  have lim := through_wide (C := C) A v x e M gains parts sends signs signs'
  obtain ⟨g, s⟩ := Tokens.through caps engine _ (rosters E Z C) (links F Z C) _ _ _ _ lim.gains lim.sends
  have t := Up.Tokens.Held.through caps 0 engine _ (rosters E Z C) Sign.Output
  have u := (t _ _).2 _ (fun a _ _ => a) _ g s
  have w' := (t _ _).1 _ u.1 u.2
  have w := Sign.Tokens.masks_through _ _ _ w'.1 w'.2
  have low := tokens_le' (A := A) (v := v) (M := M) h (fun _ _ _ _ l => signs _ _ _ _ l)
    fun o => Sign.Tokens.through engine o _ _ _ w.1 w.2
  have wide := wide_le h (N := links F Z C) r.fits _ lim (handed_le h r _ low)
  have a1 := h.outer E F Z C A fit few
  have a2 := h.mus E F Z C A fit few v M gains sends
  have a3 := h.mirrors E F Z C A fit few
  refine le_trans ?_ (add_le_add_right wide _)
  linarith
omit h in
theorem signs : 0 ≤ outer F Z C A ∧ 0 ≤ advOpening F Z C A + advCircular F Z C A ∧ 0 ≤ advLock F Z C A + advGenerator F Z C A ∧
    0 ≤ 2 ^ (1.21 : ℝ) * advForgery F Z C A ∧ machinery F Z C A = advOpening F Z C A + advCircular F Z C A +
      (advLock F Z C A + advGenerator F Z C A) + 2 ^ (-131.9 : ℝ) :=
  ⟨add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg, add_nonneg (abs_nonneg _) (abs_nonneg _),
    add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _),
    mul_nonneg (rpow_nonneg zero_le_two _) ENNReal.toReal_nonneg, by unfold machinery; ring⟩
omit h in
theorem chance_le_one {α : Type} (win : Aim F Z α) (A) : chance F Z win C A ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one ..)
theorem unless_barred_of : UnlessBarred := fun E F Z C ε A qH M fit few pos right b => by
  have gains : (Gains.counted qH).Bounds Move.isOracle A := (Hop.Pass.meets _ _ _ _ _).1 A qH fun x => (b x).1
  have main := le_gained (A := A) h fit few pos right gains ((Commit.parted _ _ _ _ _).1 A _ gains)
    (fun x => (b x).2) (fun _ _ _ _ _ => by simp only [Gains.counted]; refine ⟨le_rfl, ?_, le_rfl, ?_⟩ <;> positivity)
    fun k n => ⟨le_rfl, by
      have := pairs_nonneg (k * qH + n); push_cast at this; simp only [Gains.counted]; positivity⟩
  obtain ⟨o, r, l, c, s⟩ := signs (C := C) (A := A)
  exact (h.split E F Z C A fit few).trans (add_le_add_right
    (s ▸ classical_fold (chance_le_one _ A) o fit.2.2.2 pos r l c main) _)
theorem quantum_unless_barred_of : QuantumUnlessBarred := fun E F Z C ε B q d k M fit few pos right cap sends => by
  intro A
  have main := le_gained (A := A) h fit few pos right (Mixed.meets _ _ _ _ _ B q d k cap).1
    (Mixed.meets _ _ _ _ _ B q d k cap).2 sends
    (fun _ _ _ _ _ => by simp only [mixed, Gains.quantum]; refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity)
    fun _ _ => ⟨by unfold Mixed.part Mixed.factor; positivity, le_rfl⟩
  obtain ⟨o, r, l, c, s⟩ := signs (C := C) (A := A)
  exact (h.split E F Z C A fit few).trans (add_le_add_right
    (s ▸ quantum_fold (chance_le_one _ A) o fit.2.2.2 pos r l c main) _)
omit h
theorem members_alone_of (c : UnlessBarred) (q : QuantumUnlessBarred) (n : NoApprovers) : MembersAlone :=
  fun E F Z C ε fit few pos right no =>
    ⟨fun A qH M b => by simpa only [n E F Z C _ A no, zero_add] using c E F Z C ε A qH M fit few pos right b,
      fun B q' d h M caps' sends => (q E F Z C ε B q' d h M fit few pos right caps' sends).trans_eq
        ((congrArg (· + _) (n E F Z C _ B.shadow no)).trans (zero_add _))⟩
theorem unforgeable_of (t : UnlessBarred) (a : Approvals) : Unforgeable := fun E F Z C ε A qH M fit few pos right b => by
  have u := t E F Z C ε A qH M fit few pos right b
  have v := a E F Z C _ A qH M b
  unfold tokensBound at u ⊢
  linarith
end Graupel.Turns.Whole.Pass
