import Graupel.Reshare.Last.Proof.Join
open Common.Hop Graupel.Proof Graupel.Proof.Hops Graupel.Proof.Commit Graupel.Reductions
/-! # The test of the last tags: the counts and the closed bound -/
noncomputable section
namespace Graupel.Reshare.Out.Late
open Classical Finset Function Common Common.Threshold Real Graupel.Proof.Hops.Tool Graupel.Reshare.Last
open Common (Gains Sends onBelow)
open Graupel.Proof.Two
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (tests xa ea)
open Graupel.Proof.Up.Held (forging)
open Graupel.Proof.Actual (proved)
open Graupel.Proof.Sign (phi)
attribute [local irreducible] rings
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) (A : Last.Caller F (Forgery (types L kem.EK)))

theorem counted {qH M : ℕ} (b : ∀ x, Law.Calls (Act.isOracle F) (A x) qH ∧ Law.Calls (!Act.isOracle F ·) (A x) M) (x) :
    Law.Calls Move.isOracle (teller F C A x) qH ∧ Law.Calls (!Move.isOracle ·) (teller F C A x) M := by
  constructor <;> refine Law.calls_map.2 (Graupel.Out.Mu.calls_serveBy (fun y u => ?_) (by first | exact (b x).1 | exact (b x).2) _) <;>
    rcases y with (z | ⟨i, r, y⟩ | i | ⟨_, y⟩) | ⟨i, t⟩ <;>
    first | exact y.elim | exact calls_pure _ | exact Law.calls_map.2 (calls_call _ le_rfl)
theorem tested (fin : Forgery (types L kem.EK) → Players F → Prog Oracles Oracles.Ans Bool) (M : ℕ) (sends : Sends (Act.isOracle F) A M) (x) :
    Law.Calls (·.2 matches .test ..) ((testers F C fin).run A x) (256 * (M + 2)) := by
  let o : StoreCall L kem.CT → Bool := fun y => !(y.2 matches .test ..)
  have side {β : Type} (p : Prog Oracles Oracles.Ans β) (n) :
      Law.Calls (onBelow (!o ·)) (p.via fun z => (call (Sum.inr z) : Over L kem.CT _)) n :=
    Law.calls_mono (calls_via (k := 0) (Out.calls_none p) fun _ => calls_call _ le_rfl) (Nat.zero_le _)
  have code {β : Type} (i) {p : Steps E L kem.CT β} (h : Law.Calls isTest p 256) (l) : Law.Calls (onBelow (!o ·)) (p.serve (serving F i) l) 256 := by
    refine Graupel.Out.Mu.calls_serveBy (fun a u => ?_) h _
    rcases a with z | (a | a) | (_ | ⟨_, _, _ | _ | _, _⟩ | _ | _ | _ | _ | _ | _) <;>
      first | exact calls_pure _ | exact Law.calls_map.2 (calls_call _ le_rfl)
  have steps : (testers F C fin).Steps (Act.isOracle F) (onBelow (!o ·)) (fun _ => True) 256 := by
    refine Proof.Up.steps_of (fun _ => Law.calls_map.2 (Law.calls_map.2 (Law.calls_mono (calls_via (k := 0) (Out.calls_none _)
      fun _ => calls_call _ le_rfl) (Nat.zero_le _)))) (fun y s hy => ?_) fun _ _ => side ..
    rcases y with (z | ⟨i, n, y⟩ | i | ⟨_, y⟩) | ⟨i, t⟩
    · exact (hy rfl).elim
    · exact Law.calls_map.2 (calls_ite (Law.calls_map.2 (code i (tests_step ..) _)) (calls_pure _))
    · exact calls_pure _
    · exact y.elim
    · show Law.Calls _ ((s.2 i).elim _ _) _
      cases s.2 i; · exact calls_pure _
      refine Law.calls_map.2 (code i ?_ _)
      refine Law.calls_map.2 (calls_whenever (n := 256) (j := 1) fun _ => ?_)
      exact calls_call _ le_rfl
  have profile : (testers F C fin).Profile (Act.isOracle F) o fun _ => 1 := by
    rintro ((z | _ | _ | _) | _) s hx <;> try cases hx
    exact ⟨call (Sum.inr z), rfl, fun _ => weigh_side _ le_rfl⟩
  have := (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ profile).2.1 A _
    ((tools.owns _ _ _ _ _ _ _ _ _ (Act.isOracle F) _ A M sends).1 _ _ steps) x
  simp only [o, Bool.not_not] at this
  exact this
set_option exponentiation.threshold 600 in
/-- The hops on keys, and the step to the game with no test. -/
theorem upper_le {M} (sends : Sends (Act.isOracle F) A M) : Last.forge F C A ≤ Last.outer F C A + 1 / 2 ^ 321 + (256 * (M + 2) : ℕ) / 2 ^ 256 +
    (Reshare.staged (leaking F) C .opened 1 (Apart (leaking F))).chance (teller F C A) := by
  have a := layered F C A
  obtain ⟨l, l'⟩ := Keys.lasting E L kem F C (Last.caller F C A)
  obtain ⟨b, b'⟩ := Keys.capsules E L kem F C (Last.caller F C A)
  obtain ⟨c, c', c''⟩ := Keys.derived E L kem F C (Last.caller F C A)
  have d := Keys.tagged E L kem F C (Last.caller F C A) _ (tested F C A _ M sends)
  have d' := told F C A
  have k1 := le_max_right 0 ((kems L kem true).chance ((toKem F C).run (Last.caller F C A)) -
    (kems L kem false).chance ((toKem F C).run (Last.caller F C A)))
  have k2 (second : ℕ) : (prfs F true).chance ((toPrf F C second).run (Last.caller F C A)) -
      (prfs F false).chance ((toPrf F C second).run (Last.caller F C A)) ≤
      advantage (prfs F) ((toPrf F C second).run (Last.caller F C A) ()) := le_abs_self _
  have k3 := k2 1; have k4 := k2 2; have k5 := k2 4; have k6 := k2 5; have k7 := k2 6
  rw [Last.outer, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
  linarith
set_option exponentiation.threshold 600 in
/-- The hops below, for each adversary of the game with no test. -/
theorem lower_le (A : Adversary F) {ε v x e M} (fits : Fits C) (pos : 0 ≤ ε) (right : E.Correct ε)
    (gains : v.Bounds Move.isOracle A) (parts : Commit.Parts Move.isOracle A x e) (sends : Sends Move.isOracle A M)
    (signs : Sign.Positive v) (signs' : ∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n) :
    (Reshare.staged F C .opened 1 (Apart F)).chance A ≤ 1 / 2 ^ 255 + 1 / 2 ^ 440 + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512) +
      2 ^ (-1248 : ℝ) + below F C A ε v x e M := by
  have r := ranged E L C ε fits pos right
  have lim := limits_pass E L kem F C .opened A fits v x e M gains parts sends signs signs'
  obtain ⟨g, s⟩ := Wide.through caps engine _ (rosters E C) (links F C) _ _ _ _ lim.gains lim.sends
  have low := Key.handed_le (H := 2 ^ 32) (L := proved) r (Actual.premised caps _ _ _ _ ready) _ _
    (by exact fun _ _ _ _ h => signs _ _ _ _ h) g s (hinted F C A) (sq_nonneg _)
    (rows_hop _ (Actual.premised caps _ _ _ _ ready))
  have wide : (wideGame F C).chance ((toWide F C).run A) ≤ below F C A ε v x e M :=
    simulated caps (2 ^ 32) engine _ (rosters E C) (links F C) _ _ (fun a _ _ => a) forging _ r.fits (fair _).1 (fair _).2
      _ _ _ _ lim _ low
  obtain ⟨f, f'⟩ := fresh E L kem F C .opened A fits
  have p := places E L kem F C .opened A fits
  have m := mus E L kem F C .opened A fits v M gains sends
  have i := Mirror.mirrors_of_hands Runs.sorted_ge Mirror.hands E L kem F C .opened A fits
  linarith
set_option exponentiation.threshold 600 in
theorem unforgeable : Last.Unforgeable := fun E L kem F₀ C ε A₀ qH M fits pos right b₀ => by
  have up := upper_le F₀ C A₀ fun x => (b₀ x).2
  have b := counted F₀ C A₀ b₀
  have one : Last.forge F₀ C A₀ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one ..)
  have o : 0 ≤ Last.outer F₀ C A₀ := add_nonneg (add_nonneg ENNReal.toReal_nonneg (le_max_left ..)) (sum_nonneg fun _ _ => abs_nonneg _)
  generalize teller F₀ C A₀ = A at up b ⊢
  generalize Last.forge F₀ C A₀ = p₀ at up one ⊢
  generalize Last.outer F₀ C A₀ = o₀ at up o ⊢
  generalize leaking F₀ = F at A up b ⊢
  have gains : (Gains.counted qH).Bounds Move.isOracle A := (Pass.meets _ _ _ _ _).1 A qH fun x => (b x).1
  have down := lower_le F C A fits pos right gains ((parted _ _ _ _ _).1 A _ gains)
    (fun x => (b x).2) (fun _ _ _ _ _ => by simp only [Gains.counted]; refine ⟨le_rfl, ?_, le_rfl, ?_⟩ <;> positivity)
    fun k n => ⟨le_rfl, by
      have := pairs_nonneg (k * qH + n); push_cast at this; simp only [Gains.counted]; positivity⟩
  have main := up.trans (add_le_add_right down _)
  rw [← add_assoc, ← add_assoc, ← add_assoc, ← add_assoc, add_assoc o₀, add_assoc o₀, add_assoc o₀, ← chances] at main
  have r := upper_nonneg F C A; have l := lower_nonneg F C A
  have c := core_nonneg F C A
  have j := rejection_nonneg c
  have n0 := calls_nonneg qH M
  rw [bound, machinery_eq]
  rcases le_total (2 ^ 256) (calls qH M) with top | top
  · refine one.trans ((one_le_rpow ?_ (by norm_num)).trans (le_add_of_nonneg_left (by linarith)))
    have : 2 ≤ calls qH M / 2 ^ 255 := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  obtain ⟨e0, out⟩ := counted_outside qH M top
  obtain ⟨x0, b0, ins⟩ := counted_inside qH M
  obtain ⟨y0, y1⟩ := chances_le (D := calls qH M) M (by have : (0 : ℝ) ≤ qH := qH.cast_nonneg; unfold calls; linarith)
  have j' := rejection_le c (looping_nonneg _ M) (counted_looping qH M top)
  have g0 := gate_nonneg (add_nonneg c (looping_nonneg (Gains.counted qH) M))
  have k0 : 0 ≤ proved.eK := rpow_nonneg zero_le_two _
  rw [below, xa_eq, Up.Held.Z1, ended_eq, ← mul_assoc _ splitFactor, x0, add_zero, sq_sqrt (by linarith)] at main
  generalize phi ^ caps.tries * _ = g at main g0 j'
  generalize hZ : _ + proved.eK + _ = Z at main
  have Z0 : 0 ≤ Z := by linarith
  have p0 : 0 ≤ exp (Flood.lnR 128 (2 ^ 32)) * splitFactor * Z := mul_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg _)) Z0
  have p : (exp (Flood.lnR 128 (2 ^ 32)) * splitFactor * Z) ^ (1 - 1 / 4096 : ℝ) ≤ (1.048 * Z) ^ (4095 / 4096 : ℝ) := by
    rw [show (1 - 1 / 4096 : ℝ) = 4095 / 4096 by norm_num]
    exact rpow_le_rpow p0 (mul_le_mul_of_nonneg_right flood_le Z0) (by norm_num)
  have p1 := rpow_nonneg p0 (1 - 1 / 4096); have p2 := rpow_nonneg zero_le_two (-194 : ℝ)
  rw [show (Gains.counted qH).hideX _ _ _ = 0 from rfl, add_zero, add_zero,
    sq_sqrt (add_nonneg (add_nonneg (add_nonneg pos p2) p1) e0)] at main
  generalize (exp (Flood.lnR 128 (2 ^ 32)) * splitFactor * Z) ^ (1 - 1 / 4096 : ℝ) = u at main p
  generalize ea _ _ _ _ _ = w at main out
  refine (fold (δ := calls qH M / 2 ^ 257 + 1 / 2 ^ 193 + chances M) (c := 1.048) (θ := 4095 / 4096) one (add_nonneg o pos)
    (by linarith) Z0 (by norm_num) (by norm_num) (by norm_num) ?_).trans
    (add_le_add_right (rpow_le_rpow (by linarith) ?_ (by norm_num)) _)
  all_goals linarith
end Graupel.Reshare.Out.Late
