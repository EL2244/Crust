import Graupel.Filter.Main
import Graupel.Proof.OneMore.Join
import Graupel.Proof.Strong.Join
import Graupel.Proof.Strong.LowDrop
import Graupel.Proof.Strong.MirThrough
import Graupel.Proof.Strong.MirTop
import Graupel.Proof.Strong.UpCount
import Graupel.Proof.Strong.UpOuter
import Graupel.Proof.Strong.UpSplit
open Common Common.Hop Graupel.LastMessage Graupel.OneMore Graupel.Proof Graupel.Proof.Commit Graupel.Proof.Hops Graupel.Proof.Mixed Graupel.Reductions
/-! # Graupel: the hops joined for strong unforgeability at the last message -/
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide
open Classical Finset Function Graupel.Proof.Games Common Graupel.Proof.Two.Up
open Common (Gains)
open Graupel.Proof.Two.Up.Held (Rosters)
open Graupel.OneMore (marking guard)
variable {E : Sign.Engine} {S : Up.Setup E} {R : Rosters S} {N : Links S} {C : Sign.Caps} {H : ℕ}
/-- The game on single attempts, from the game on sums with the layer guard. -/
theorem guarded_le (fits : R.Fits) (A : Caller C S Sign.Output)
    (few : ∀ i, Leaves (fun o : Sign.Output => ∀ f ∈ o, Common.weight f.2.h ≤ 55) (A i)) {g x e M}
    (l : Limits C ((marking R C).run A) g x e M) {b : ℝ} (hb : (Held.handed R C H valid).chance ((OneMore.guard C S).run
      ((toHanded R N C _).run ((Reductions.control R N C _).run ((marking R C).run A)))) ≤ b) :
    (game R N C H (fun a _ _ => a) valid).chance ((marking R C).run A) ≤ (√(b + ea C E g e M) + xa C E g x M) ^ 2 := by
  obtain ⟨u1, u2, u3⟩ := upward parted C H E S R N _ _ (fun a _ _ => a) _ _ fits (LastMessage.fair _).1 (LastMessage.fair _).2 g x e M l
  have k : tests M + 1 * (Up.own M - 32 * (M + 2)) + 1 * (32 * (M + 2)) = tests M + Up.own M := by unfold Up.own; omega
  have μ : 0 ≤ eSeed (seals C E) := by unfold eSeed; positivity
  have near := Commit.bound (seals C E) _ _ _ _ _ u1 u2 u3 (l.pos _ _ 0 _ μ).2.2.2 (l.signs ..).1 (l.signs ..).2
  simp only [Gains.under, id, k] at near
  have below := (waits C H E S R N _ _ (fun a _ _ => a) _ ((marking R C).run A) fits (LastMessage.fair _).1 (LastMessage.fair _).2).trans <|
    (Up.Pad.uniform (pads R N) (fun x y e => names E S N x y (congrArg Prod.snd e)) _).trans <|
      (Graupel.Marked.agrees names C H E S R N A fits few).trans <|
      (Moment.renames.2 _ _ Up.Draws.dist _).le.trans <| (fresh C H E S R _ _ _ _ _).trans hb
  rw [game, chance_comp, composes]
  exact chains.2.2.2 _ _ _ _ (Sign.chance_nonneg ..) (chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left below _) le_rfl near)
theorem caller_bounds {B} {v : Gains} {M} (b : v.Bounds Held.Ask.isOra B) (m : Sends Held.Ask.isOra B M) :
    (Up.Held.passed v M).Bounds Sign.Call.isOra (Held.caller (α := Sign.Output) R C H B) :=
  have t := Held.through C H E S R Sign.Output
  have w := (t v M).2 _ (fun a _ _ => a) B b m
  (t _ (M + 2)).1 _ w.1 w.2
end Graupel.Proof.Two.Whole.Wide
namespace Graupel.Marked
open Classical Finset Function Common Common.Threshold Real
open Common (Gains Sends)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Up (tests)
open Graupel.Proof.Actual (proved)
open Graupel.Proof.Mixed (part)
open Graupel.Proof.Sign (phi eCell)
open Graupel.OneMore (noting beside nearOnce own_le positive_under)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
theorem asks_blocks (A : Adversary F T N) : Asks ((Sign.Blind.toBlocks caps engine).run (tableless F T N C A) ()) (2 ^ 64) :=
  (Sign.Blind.labelled_shaped caps engine _ fun _ => calls_one _).2 (tableless F T N C A) ()
theorem asks_lock (A : Adversary F T N) (m : Fin 5) : Asks ((Lock.reduction (Sign.setup caps engine) m).run
    ((Sign.Blind.toLock caps engine).run (freshBlocks F T N C A)) ()) (2 ^ 60 * 768 * 64) :=
  lock_asks _ m _
/-- The gains at the game with one ideal party, where the layer guard makes n calls. -/
def atGuard (v : Gains) (M n : ℕ) : Gains := Up.Held.passed ((((atWide v M).under id (32 * (sentWide M + 2))).under (max · 2)
  (3 * tests (sentWide M))).under id n) (tests (sentWide M))
def atCore (v : Gains) (M : ℕ) : Gains := (atGuard v M (noting + noting)).under (max · 1) 0
def atEnd (v : Gains) (M : ℕ) : Gains := (((atGuard v M noting).under (max · 1) 0).under (max · 1) 0).under id noting
theorem at_one (f : ℕ → ℕ → ℝ) (M n j m : ℕ) (e : m = n + j + (nearSign M - Sign.own caps)) :
    f (max (max 1 2) 1) (n + 1 * (133 * (tests (sentWide M) + 4)) + 1 * (3 * (tests (sentWide M) + 2)) + 1 * j +
      1 * (3 * tests (sentWide M)) + max 1 2 * (32 * (sentWide M + 2)) + max 1 2 * ownWide M) = f 2 m := by
  refine congrArg (f 2) (e.trans ?_).symm
  simp only [nearSign, show max 1 2 = 2 from rfl]; omega
theorem core_at (v : Gains) (M n : ℕ) : let m := n + (noting + noting) + (nearSign M - Sign.own caps)
    (atCore v M).freshX 1 n = v.freshX 2 m ∧ (atCore v M).freshE 1 n = v.freshE 2 m ∧ (atCore v M).hideX 1 n = v.hideX 2 m ∧
      (atCore v M).hideE 1 n = v.hideE 2 m := by
  simp only [atCore, atGuard, Up.Held.passed, atWide, Gains.under, id, max_self, mul_zero, add_zero]
  exact ⟨funext₂ fun a μ => at_one (v.freshX · · a μ) M _ _ _ rfl, funext₂ fun a μ => at_one (v.freshE · · a μ) M _ _ _ rfl,
    funext fun μ => at_one (v.hideX · · μ) M _ _ _ rfl, funext fun μ => at_one (v.hideE · · μ) M _ _ _ rfl⟩
theorem end_at (v : Gains) (M n : ℕ) : let m := n + (noting + noting) + (nearSign M - Sign.own caps)
    (atEnd v M).freshX 1 n = v.freshX 2 m ∧ (atEnd v M).freshE 1 n = v.freshE 2 m ∧ (atEnd v M).hideX 1 n = v.hideX 2 m ∧
      (atEnd v M).hideE 1 n = v.hideE 2 m ∧ (atEnd v M).search 1 n = v.search 2 m := by
  simp only [atEnd, atGuard, Up.Held.passed, atWide, Gains.under, id, max_self, mul_zero, add_zero]
  have e : n + (noting + noting) + (nearSign M - Sign.own caps) = n + 1 * noting + noting + (nearSign M - Sign.own caps) := by
    omega
  exact ⟨funext₂ fun a μ => at_one (v.freshX · · a μ) M _ _ _ e, funext₂ fun a μ => at_one (v.freshE · · a μ) M _ _ _ e,
    funext fun μ => at_one (v.hideX · · μ) M _ _ _ e, funext fun μ => at_one (v.hideE · · μ) M _ _ _ e,
    funext fun μ => at_one (v.search · · μ) M _ _ _ e⟩
theorem end_eq (v : Gains) (M : ℕ) : 3 * (atEnd v M).freshE 1 (OneMore.own caps) caps.tries eCell +
    2 ^ 14 * (atEnd v M).freshX 1 (OneMore.own caps) caps.tries eCell ^ 2 + (max 0 ((atEnd v M).search 1 (Sign.own caps) (1 / 2 ^ 512)) +
      (1 / 2 ^ 198 + 1 / 2 ^ 300)) = OneMore.beside (v.under id noting) M := by
  have := own_le M
  rw [(end_at v M _).1, (end_at v M _).2.1, (end_at v M _).2.2.2.2, OneMore.beside, looping_eq,
    show OneMore.own caps + (noting + noting) + (nearSign M - Sign.own caps) = nearOnce M + 2 * noting by unfold nearOnce; omega,
    show Sign.own caps + (noting + noting) + (nearSign M - Sign.own caps) = nearSign M + 2 * noting by omega]
  rfl
theorem core_eq (v : Gains) (M : ℕ) : Sign.eb caps (atCore v M) = Sign.eb caps (atSign (v.under id noting) M) ∧
    Sign.xb caps (atCore v M) = Sign.xb caps (atSign (v.under id noting) M) := by
  have := own_le M
  rw [eb_eq, xb_eq, Sign.eb, Sign.xb, (core_at v M _).1, (core_at v M _).2.1, (core_at v M _).2.2.1, (core_at v M _).2.2.2,
    show Sign.own caps + (noting + noting) + (nearSign M - Sign.own caps) = nearSign M + 2 * noting by omega]
  exact ⟨rfl, rfl⟩
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 600 in
theorem sign_le (A : Adversary F T N) (fair : 0.035 ≤ filterRate) {v : Gains} {M : ℕ} (p : Sign.Positive v)
    (w : ∀ n, 34 * caps.tries + 4 ≤ n → (atGuard v M n).Bounds Sign.Call.isOra (central F T N C A)) :
    (Sign.Blind.sign caps engine).chance (central F T N C A) ≤ splitFactor * (advOpening F T N C A + advCircular F T N C A + proved.eK +
      (√(Sign.eb caps (atSign (v.under id noting) M) + (advLock F T N C A + advGenerator F T N C A) + phi ^ caps.tries *
        (proved.CG * (proved.eγ + proved.Fρ * keyTestRate⁻¹ * (2 ^ (1.21 : ℝ) * advForgery F T N C A +
          OneMore.beside (v.under id noting) M)) ^ (1 - 1 / 450 : ℝ) + proved.est)) + Sign.xb caps (atSign (v.under id noting) M)) ^ 2) := by
  have P := Actual.premised caps _ _ _ _ ready
  have room : 34 * caps.tries + 4 ≤ noting := by decide
  have b : (atCore v M).Bounds Sign.Call.isOra (tableless F T N C A) := (Sign.through _).1 engine _ (w _ (by omega))
  have b' : (atEnd v M).Bounds Sign.Call.isOra (freshBlocks F T N C A) := Sign.Low.drop_bounds caps _ _ (by omega)
    ((Sign.through _).2 _ ((Sign.through _).1 engine _ (w _ room)))
  have p₀ : Sign.Positive (atCore v M) := fun _ _ _ _ h => p _ _ _ _ h
  have p' : Sign.Positive (atEnd v M) := fun _ _ _ _ h => p _ _ _ _ h
  have y : (Sign.Blind.plain caps engine.toEngine fun A => Stock.key.map (Common.image A)).chance (freshBlocks F T N C A) ≤
      unseen * (√(advForgery F T N C A + _) + _) ^ 2 + _ :=
    OneMore.ending fair caps engine.toEngine (toInner.run (tableless F T N C A)) _ rfl capped b'
  have fold := unseen_fold (x := (atEnd v M).freshX 1 (OneMore.own caps) caps.tries eCell)
    (show 0 ≤ advForgery F T N C A from ENNReal.toReal_nonneg) (p' 1 (OneMore.own caps) caps.tries eCell (by unfold eCell; positivity)).2.1
  have y' := (y.trans (add_le_add_left fold _)).trans_eq ((add_assoc ..).trans (congrArg _ (end_eq v M)))
  have core := Sign.Blind.core_le' P _ _ p₀ p' b b' ((end_at v M _).1.trans (core_at v M _).1.symm)
    ((end_at v M _).2.1.trans (core_at v M _).2.1.symm) ((end_at v M _).2.2.1.trans (core_at v M _).2.2.1.symm)
    ((end_at v M _).2.2.2.1.trans (core_at v M _).2.2.2.symm) (dropped caps 0 engine _ (rosters E T N C) _) y'
  have c : advGenerator F T N C A = _ := generator_eq (asks_blocks F T N C A)
  have d : advLock F T N C A = _ := sum_congr rfl fun m _ => lock_eq (asks_lock F T N C A m)
  rw [← (core_eq v M).1, ← (core_eq v M).2, c, d]
  exact (LastMessage.rows_hop (central F T N C A) P).trans (mul_le_mul_of_nonneg_left ((add_le_add_left core _).trans_eq (add_comm ..))
    (sq_nonneg _))
theorem le_gained (A : Adversary F T N) (fair : 0.035 ≤ filterRate) {ε v x e M} (tn : T ≤ N) (most : N ≤ 128)
    (few : #C < T) (pos : 0 ≤ ε) (right : E.Correct ε) (gains : v.Bounds Move.isOracle A)
    (gains' : (v.under id noting).Bounds Move.isOracle A) (parts : Commit.Parts Move.isOracle A x e)
    (sends : Sends Move.isOracle A M) (signs : Sign.Positive v) (signs' : ∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n) :
    fresh F T N C A ≤ OneMore.gained N (advPrf F T N C A + advCollision F T N C A) ε (advOpening F T N C A + advCircular F T N C A)
      (advLock F T N C A + advGenerator F T N C A) (2 ^ (1.21 : ℝ) * advForgery F T N C A + OneMore.beside (v.under id noting) M)
      (v.under id noting) x e M := by
  have r := ranged E T N C ε tn most few pos right
  obtain ⟨light, pass⟩ := through E F T N C A tn most few
  have lim := pass v x e M gains parts sends signs signs'
  have lim' := pass _ x e M gains' parts sends (positive_under signs _ _) signs'
  obtain ⟨g, s⟩ := Wide.through caps engine _ (rosters E T N C) (links F T N C) _ _ _ _ lim.gains lim.sends
  have guarded (n room) := guards caps engine _ _ _ _ n room g s
  have sign := sign_le F T N C A fair (M := M) signs fun n room => Wide.caller_bounds (guarded n room).1 (guarded n room).2
  have low := Sign.Blind.handed_le' (H := 0) r valid _ _ (guarded noting (by decide)).1 (guarded noting (by decide)).2 fun _ => sign
  have wide := Wide.guarded_le (N := links F T N C) r.fits _ light lim' low
  have a₁ := outer E F T N C A tn most few
  have a₂ := mus E F T N C A tn most few _ M gains' sends
  have a₃ := mirrors E F T N C A tn most few
  refine le_trans ?_ (add_le_add_right (le_trans (le_of_eq (show (wideGame F T N C).chance (watched F T N C A) = _ from rfl)) wide) _)
  linarith
theorem signs (A : Adversary F T N) : 0 ≤ advPrf F T N C A + advCollision F T N C A ∧ 0 ≤ advOpening F T N C A + advCircular F T N C A ∧
    0 ≤ advLock F T N C A + advGenerator F T N C A ∧ machinery F T N C A = advOpening F T N C A + advCircular F T N C A +
      (advLock F T N C A + advGenerator F T N C A) ∧ 0 ≤ 2 ^ (1.21 : ℝ) * advForgery F T N C A :=
  ⟨add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg, add_nonneg (abs_nonneg _) (abs_nonneg _),
    add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _), by unfold machinery; ring,
    mul_nonneg (rpow_nonneg zero_le_two _) ENNReal.toReal_nonneg⟩
theorem fresh_le_one (A : Adversary F T N) : fresh F T N C A ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one ..)
set_option exponentiation.threshold 600 in
theorem counted_collide (q M : ℕ) :
    (Gains.counted q).collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 384) ≤ calls (q + 2 ^ 66) M ^ 2 / 2 ^ 387 := by
  simp only [Gains.counted, calls]
  push_cast
  have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have m0 : (0 : ℝ) ≤ M := M.cast_nonneg
  generalize hx : (1 * q + 2 ^ 14 * (M + 2) : ℝ) = x
  have x0 : 0 ≤ x := by rw [← hx]; positivity
  have up : 2 * x ≤ 2 * (q + 2 ^ 66) + 2 ^ 21 * M + 2 ^ 66 := by rw [← hx]; linarith
  have := pow_le_pow_left₀ (by positivity) up 2
  nlinarith
set_option exponentiation.threshold 600 in
theorem mixed_collide (q d h M : ℕ) : (Mixed.mixed q d h).collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 384) ≤
    (d * q + calls (q + (h + 2 ^ 66)) M) * calls (q + (h + 2 ^ 66)) M / 2 ^ 379 := by
  have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have h0 : (0 : ℝ) ≤ h := h.cast_nonneg
  have m0 : (0 : ℝ) ≤ M := M.cast_nonneg
  have a0 : (0 : ℝ) ≤ d * q := by positivity
  simp only [Mixed.mixed, Mixed.collide, calls, Nat.cast_one, one_mul, mul_one, show max (2 - 1 : ℝ) 0 = 1 by norm_num]
  push_cast
  generalize hn : (16384 * (M + 2) + h : ℝ) = n
  generalize hK : (2 * (q + (h + 73786976294838206464)) + 2 ^ 21 * M + 2 ^ 66 : ℝ) = K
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
/-- The layer that keeps the first signature. -/
def keeping : Layer (Given E) (Moves F T N) (Forgery types × Sig) (Given E) (Moves F T N) (Forgery types) where
  σ := Unit
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := pure (i, ())
  host x u := (·, u) <$> call (R := Two (Moves F T N) Nothing) (Sum.inl x)
  last a _ := pure a.1
theorem run_keeping (A : StrongAdversary F T N) : (keeping F T N).run A = first F T N A := funext fun x => by
  have all (p : Prog (Move (scheme F T N)) (Moves F T N) (Forgery types × Sig)) (U) : (·.1) <$>
      (p.serve (keeping F T N).host () >>= fun r => (keeping F T N).last r.1 r.2).serve (keeps (keeping F T N).ν) U = (·.1) <$> p := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask y k ih => exact congrArg (Prog.ask y) (funext ih)
  exact all (A x) _
theorem profile_keeping : (keeping F T N).Profile Move.isOracle Move.isOracle id := fun _ _ h =>
  ⟨_, rfl, fun _ => weigh_below h le_rfl⟩
theorem own_keeping (A : StrongAdversary F T N) {M} (sends : Sends Move.isOracle A M) :
    (keeping F T N).Own Move.isOracle (onBelow Move.isOracle) A 0 :=
  (tools.owns _ _ _ _ _ _ _ _ (keeping F T N) Move.isOracle _ A M sends).2.1 (fun _ _ => 0) _ ⟨fun _ => le_rfl,
    fun x _ _ h => ⟨by show x.isOracle.toNat ≤ 0; simp [h], fun _ => Nat.zero_le _⟩, fun _ _ _ => trivial⟩
theorem both_claims : StronglyUnforgeableAtLastMessage ∧ QuantumStronglyUnforgeableAtLastMessage := by
  have pass {E} (F : Primitives E) (T N) (A : StrongAdversary F T N) (M) (sends : Sends Move.isOracle A M) (v : Gains)
      (b : v.Bounds Move.isOracle A) : (v.under id 0).Bounds Move.isOracle (first F T N A) := run_keeping F T N A ▸
    (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (profile_keeping F T N)).1 ⟨()⟩ A v _ (own_keeping F T N A sends) b
  have fair : 0.035 ≤ filterRate := Filter.rate
  refine ⟨fun E F T N C ε A qH M tn most few pos right b => ?_, fun E F T N C ε B q d h M tn most few pos right cap b => ?_⟩
  · intro A' n
    have sends : Sends Move.isOracle A M := fun x => (b x).2
    have meet (k) (l : qH ≤ k) : (Gains.counted k).Bounds Move.isOracle A' :=
      (Pass.meets _ _ _ _ _).1 A' k fun x => Law.calls_map.2 (Law.calls_mono (b x).1 l)
    have big := meet (qH + noting) (Nat.le_add_right ..)
    have main := le_gained F T N C A' fair tn most few pos right (meet qH le_rfl) (by rw [counted_under]; exact big)
      ((parted _ _ _ _ _).1 A' _ big) (fun x => Law.calls_map.2 (sends x))
      (fun _ _ _ _ _ => by simp only [Gains.counted]; refine ⟨le_rfl, ?_, le_rfl, ?_⟩ <;> positivity)
      fun k m => ⟨le_rfl, by
        have := pairs_nonneg (k * (qH + noting) + m); push_cast at this; simp only [Gains.counted]; push_cast; positivity⟩
    rw [counted_under] at main
    obtain ⟨o, r, l, s, c⟩ := signs F T N C A'
    exact (split E F T N C A _ M ((Pass.meets _ _ _ _ _).1 A qH fun x => (b x).1) sends).trans (add_le_add
      (add_le_add_right (counted_collide qH M) _) (classical_fold (fresh_le_one F T N C A') o most pos r l s c
        (counted_beside _ M) main))
  · intro A A' n D
    have more (k) : B.Caps Move.isOracle 1 q d (h + k) :=
      ⟨cap.1, fun i => (cap.2 i).mono (fun _ u => u) le_rfl le_rfl (Nat.le_add_right ..)⟩
    have meet (k) : (Mixed.mixed q d (h + k)).Bounds Move.isOracle A' := by
      have := pass F T N A M b _ (Mixed.meets _ _ _ _ _ B q d _ (more k)).1
      rwa [mixed_under, Nat.add_zero] at this
    have parts : Commit.Parts Move.isOracle A' (Mixed.part q d (h + noting)) fun _ _ => 0 := by
      have := (parted _ _ _ _ _).2.2 _ _ _ _ (keeping F T N) _ _ A _ _ _ ⟨()⟩ (profile_keeping F T N)
        (own_keeping F T N A b) (Mixed.meets _ _ _ _ _ B q d _ (more noting)).2
      rw [run_keeping] at this
      simp only [id, mul_zero, add_zero] at this
      exact this
    have main := le_gained F T N C A' fair tn most few pos right (meet 0) (by rw [mixed_under]; exact meet noting)
      parts (fun x => Law.calls_map.2 (b x))
      (fun _ _ _ _ _ => by simp only [Mixed.mixed, Gains.quantum]; refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity)
      fun _ _ => ⟨by unfold Mixed.part Mixed.factor; positivity, le_rfl⟩
    rw [mixed_under, Nat.add_zero] at main
    obtain ⟨o, r, l, s, c⟩ := signs F T N C A'
    exact (split E F T N C A _ M (Mixed.meets _ _ _ _ _ B q d _ cap).1 b).trans (add_le_add
      (add_le_add_right (mixed_collide q d h M) _) (quantum_fold (fresh_le_one F T N C A') o most pos r l s c
        (mixed_beside q d _ M) main))
end Graupel.Marked
