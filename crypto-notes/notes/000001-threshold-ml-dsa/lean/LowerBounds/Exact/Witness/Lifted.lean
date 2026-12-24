import LowerBounds.Exact.Witness.Joined
import Quantum.Lift.Seeds
/-! # One stock attempt, joined to the recipe for quantum adversaries

The counts are those of `Quantum.RecipeSizes` at depth `2^64`: `2^128` quantum queries, `2^80` classical calls, `2^74` attempts
and the cap `2^-512` on the chance of a commitment. The games open every attempt. -/
noncomputable section
namespace LowerBounds.Exact.Once
open Classical Common Common.KeyOnly Common.Regularity Quantum
open scoped ENNReal

def sized : Caps := ⟨2 ^ 74, 1, 1 / 2 ^ 512⟩
/-- The signer `once` with seed and matrix drawn from `seeds`. -/
@[reducible] def onSeeds (seeds : PMF (Rho × Mat)) : Signer := { once sized with key := idealOn seeds Stock.key }
/-- The share of irregular matrices. -/
def irregular (seeds : PMF (Rho × Mat)) : ℝ := (seeds.toOuterMeasure {a | 1 / 2 ^ 234 < fine a.2}).toReal
theorem spoilt_le (seeds) : spoilt (onSeeds seeds) (Good (1 / 2 ^ 234)) ≤ irregular seeds := by
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (measure_le_one ..)) ?_
  rw [← mean_ind, ← mean_ind]
  show Common.mean (PMF.bind _ fun a => PMF.bind _ fun s => PMF.pure (a, s)) _ ≤ _
  simp only [Common.mean_bind, Common.mean_pure]
  exact mean_mono _ fun a _ => mean_le _ fun s hs => ind_mono fun h => not_le.1 fun l => h ⟨l, Stock.key_short hs⟩
set_option exponentiation.threshold 512 in
theorem irregular_le : irregular (unif _) ≤ 1 / 2 ^ 161 := by
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [← mean_ind, mean_unif_prod]
  refine (Common.mean_const (unif Rho) (Common.mean (unif Mat) fun A => ind (1 / 2 ^ 234 < fine A))).trans_le ?_
  refine (mean_ind_mono _ fun A _ h => (one_lt_div (by positivity)).2 h).trans
    ((Ladder.mean_ind_lt _ fun A => div_nonneg (Main.meanFine.1 A) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_))
  rw [← Finset.expect_div]
  exact (div_le_div_of_nonneg_right Main.meanFine.2 (by positivity)).trans (by norm_num)
theorem mean_coord {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [Nonempty β] (i : ι) (g : β → ℝ≥0∞) :
    Common.mean (unif (ι → β)) (fun v => g (v i)) = Common.mean (unif β) g :=
  (mean_unif_congr (Equiv.funSplitAt i β) fun p => g p.1).trans ((mean_unif_prod _).trans
    (Common.mean_congr _ fun b _ => Common.mean_const _ (g b)))
/-- A uniform seed with the matrix that `E` makes of it. -/
def seeded (E : Rho → Mat) : PMF (Rho × Mat) := (unif Rho).map fun rho => (rho, E rho)
theorem irregular_mean : Common.mean (unif (Rho → Mat)) (fun E => .ofReal (irregular (seeded E))) ≤ .ofReal (1 / 2 ^ 161) := by
  have e (p : PMF (Rho × Mat)) : ENNReal.ofReal (irregular p) = Common.mean p fun a => ind (1 / 2 ^ 234 < fine a.2) :=
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (measure_le_one ..))).trans (mean_ind ..).symm
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal irregular_le)
  simp only [e, seeded, KeyOnly.mean_map']
  rw [mean_comm, mean_unif_prod]
  exact Common.mean_congr _ fun rho _ => mean_coord rho fun A => ind (1 / 2 ^ 234 < fine A)
set_option exponentiation.threshold 6141 in
theorem sized_fits : (1 / 2 ^ 6141 : ℝ) ≤ sized.ε :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
set_option exponentiation.threshold 600 in
theorem collide_sized {n : ℕ} (hn : n ≤ 2 ^ 80) : 0 ≤ (sharp (2 ^ 128) (2 ^ 64) (2 ^ 80)).collide 1 n (1 / 2 ^ 512) ∧
    (sharp (2 ^ 128) (2 ^ 64) (2 ^ 80)).collide 1 n (1 / 2 ^ 512) ≤ 1 / 2 ^ 187 := by
  have a : (n : ℝ) ≤ 2 ^ 80 := by exact_mod_cast hn
  refine ⟨by simp only [sharp, Hybrid.factor, collisionBound]; positivity, ((min_le_left ..).trans (min_le_right ..)).trans ?_⟩
  have root : √(2 * 2 ^ 64 * 2 ^ 128 : ℝ) ≤ 2 ^ 97 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
  have : collisionBound (2 ^ 128) (2 ^ 64) (n + 2 ^ 80) (1 / 2 ^ 512) ≤
      (2 * 2 ^ 97 + (2 ^ 80 + 2 ^ 80)) ^ 2 * ((2 ^ 128 + (2 ^ 80 + 2 ^ 80)) * (1 / 2 ^ 512)) := by
    unfold collisionBound; gcongr
  refine le_trans (le_of_eq ?_) (this.trans (by norm_num))
  norm_num
set_option exponentiation.threshold 600 in
theorem writes_sized {n : ℕ} (hn : n ≤ 2 ^ 80) :
    let e : ℝ := ((2 ^ 128 : ℕ) + (n + (2 ^ 80 : ℕ))) * sized.Q * sized.ε; 0 ≤ e ∧ e ≤ 1 / 2 ^ 308 ∧ √e ≤ 1 / 2 ^ 154 := by
  have a : (n : ℝ) ≤ 2 ^ 80 := by exact_mod_cast hn
  intro e
  have : e = (2 ^ 128 + (n + 2 ^ 80)) * 2 ^ 74 * (1 / 2 ^ 512) := by simp only [e, sized]; push_cast; ring
  have top : e ≤ 1 / 2 ^ 308 := this.trans_le ((by gcongr : _ ≤ (2 ^ 128 + (2 ^ 80 + 2 ^ 80)) * 2 ^ 74 * (1 / 2 ^ 512 : ℝ)).trans (by norm_num))
  exact ⟨by rw [this]; positivity, top, Real.sqrt_le_iff.2 ⟨by positivity, top.trans (by norm_num)⟩⟩
theorem stage_ok : ∀ s ∈ [(⟨1, 1, sized.Q * (1 / 2 ^ 234)⟩ : Stage)], s.Ok := fun s hs => by
  obtain rfl := List.mem_singleton.1 hs
  exact ⟨one_pos, one_pos, le_rfl, mul_nonneg (Nat.cast_nonneg _) (by positivity)⟩
theorem rekey {F : Signer} (ι : PMF Key) {C good Φ w} (a : Close F C good Φ) (b : Light F w) (c : Fresh F C good) :
    Close { F with key := ι } C good Φ ∧ Light { F with key := ι } w ∧ Fresh { F with key := ι } C good := by
  cases F; exact ⟨a, ⟨b.step, b.sim⟩, c⟩
theorem tiny : (0 : ℝ) < 1 / 2 ^ 512 := by positivity
variable {A : Attacker Unit (Bytes ⊕ Option Bytes) (Two (fun _ => Out) Reply) (Bytes × Sig)} {enc}
  (sends : Sends Sum.isLeft A.shadow (2 ^ 74)) (c : A.Usual Sum.isLeft enc (2 ^ 128) (2 ^ 64) (2 ^ 80))
include sends c
set_option exponentiation.threshold 600 in
theorem ordinary_sized (seeds) : Pr (gameAll (onSeeds seeds) sized (A.shadow ())) ≤
    latticeOn seeds Stock.key (toNma (onSeeds seeds) (A.shadow ())) + 2 * irregular seeds + (1 / 2 ^ 152 - 1 / 2 ^ 160) := by
  obtain ⟨close, -, light, fresh, -⟩ := stock_attempt_fits sized (1 / 2 ^ 234) (by positivity) (by norm_num) le_rfl sized_fits
  obtain ⟨close, light, fresh⟩ := rekey (idealOn seeds Stock.key) close light fresh
  have bad := spoilt_le seeds
  have s0 : 0 ≤ spoilt (onSeeds seeds) (Good (1 / 2 ^ 234)) := ENNReal.toReal_nonneg
  have n0 := le_trans ENNReal.toReal_nonneg (Lifting.nmaOn_le seeds Stock.key (toNma (onSeeds seeds) (A.shadow ())))
  obtain ⟨c0, c1⟩ := collide_sized (n := 2 ^ 74 * (4 * 2) + 3) (by norm_num)
  obtain ⟨e0, e1, x1⟩ := writes_sized (n := ((sized.m + 2) * 2 + 7) * (2 ^ 74 + 2)) (by norm_num [sized])
  have q : ((sized.Q : ℕ) : ℝ) = 2 ^ 74 := by norm_num [sized]
  have h := (Lift.recipeOnSeeds (onSeeds seeds) sized seeds Stock.key (Good (1 / 2 ^ 234)) [⟨1, 1, sized.Q * (1 / 2 ^ 234)⟩] 1 _ A enc
    _ _ _ _ 2 light sends c).2
    stage_ok close zero_le_one
    (fun _ => by simp) tiny.le (add_pos_of_nonneg_of_pos (add_nonneg n0 c0) tiny) (one_mul _).le
  simp only [chain, Real.rpow_one, one_mul] at h
  have := near_add h ENNReal.toReal_nonneg (pr_le _) (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (add_nonneg n0 c0) tiny.le) (stage_ok _ List.mem_cons_self).2.2.2) s0) e0)
    (Real.sqrt_nonneg _) (x1.trans (by norm_num))
  have u := (no_test_on_attempts (onSeeds seeds) sized _ (A.shadow ()) fresh).1
  generalize (_ * _ * sized.ε : ℝ) = e at *
  rw [q] at this
  norm_num at c1 e1 x1 this ⊢
  linarith
set_option exponentiation.threshold 600 in
theorem released_sized : Pr (strictAll (once sized) sized (fun st m w => (m, w) ∈ st) (A.shadow ())) ≤
    lattice Stock.key (toNmaStrict sized (sparing sized) (A.shadow ())) + 1 / 2 ^ 151 := by
  obtain ⟨-, close, light, fresh, calls, fit, bad⟩ :=
    stock_attempt_fits sized (1 / 2 ^ 234) (by positivity) (by norm_num) le_rfl sized_fits
  have s0 : 0 ≤ spoilt (once sized) (Good (1 / 2 ^ 234)) := ENNReal.toReal_nonneg
  have n0 := le_trans ENNReal.toReal_nonneg (Lifting.nma_le Stock.key (toNmaStrict sized (sparing sized) (A.shadow ())))
  obtain ⟨c0, c1⟩ := collide_sized (n := 2 ^ 74 * (2 * (sized.m + 2 + 3)) + 3) (by norm_num [sized])
  obtain ⟨e0, e1, x1⟩ := writes_sized (n := ((sized.m + 2) * 2 + 7) * (2 ^ 74 + 2)) (by norm_num [sized])
  obtain ⟨e0', e1', x1'⟩ := writes_sized (n := ((sized.m + 2 + 2) * 2 + 7) * (2 ^ 74 + 2)) (by norm_num [sized])
  have q : ((sized.Q : ℕ) : ℝ) = 2 ^ 74 := by norm_num [sized]
  set e' : ℝ := ((2 ^ 128 : ℕ) + ((((sized.m + 2 + 2) * 2 + 7) * (2 ^ 74 + 2) : ℕ) + (2 ^ 80 : ℕ))) * sized.Q * sized.ε
  set r := lattice Stock.key (toNmaStrict sized (sparing sized) (A.shadow ())) + spoilt (once sized) (Good (1 / 2 ^ 234)) +
    (sharp (2 ^ 128) (2 ^ 64) (2 ^ 80)).collide 1 (2 ^ 74 * (2 * (sized.m + 2 + 3)) + 3 : ℕ) (1 / 2 ^ 512) + 1 / 2 ^ 512 + e' with hr
  have r0 : 0 < r := add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg n0 s0) c0) tiny) e0'
  have y0 : 0 < r + 3 * √e' := add_pos_of_pos_of_nonneg r0 (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have one := pr_le (strictAll (once sized) sized (fun st m w => (m, w) ∈ st) (A.shadow ()))
  rcases le_total 1 r with big | small
  · norm_num at bad c1 e1' hr ⊢; linarith
  have y : (√r + √e') ^ 2 ≤ r + 3 * √e' := by
    have := Real.sqrt_le_one.2 small
    have : √e' ≤ 1 := x1'.trans (by norm_num)
    rw [add_sq, Real.sq_sqrt r0.le]; nlinarith [Real.sqrt_nonneg r, Real.sqrt_nonneg e']
  have h := (Lifting.releasedQuantum (once sized) sized (sparing sized) (fun st m w => (m, w) ∈ st) Stock.key (Good (1 / 2 ^ 234))
    (Good (1 / 2 ^ 234)) [⟨1, 1, sized.Q * (1 / 2 ^ 234)⟩] 1 (r + 3 * √e') A enc _ _ _ _ 2 light.step calls (fun _ _ => trivial) sends c).2
    stage_ok close zero_le_one
    (fun _ => by simp [once]) tiny.le fit y0 ((one_mul _).trans_le y)
  simp only [chain, Real.rpow_one, one_mul] at h
  have := near_add h ENNReal.toReal_nonneg (pr_le _)
    (add_nonneg (add_nonneg (add_nonneg y0.le (stage_ok _ List.mem_cons_self).2.2.2) s0) e0) (Real.sqrt_nonneg _) (x1.trans (by norm_num))
  have u := (no_test_on_attempts (once sized) sized _ (A.shadow ()) fresh).2 fun st m w => (m, w) ∈ st
  generalize (_ * _ * sized.ε : ℝ) = e at e0 e1 x1 this
  rw [q] at this
  norm_num at bad c1 e1 x1 e1' x1' hr this ⊢
  linarith
omit sends c
set_option exponentiation.threshold 600 in
/-- **This signer meets the recipe's premises at the cap `2^-512`,** with the ratio 1, one stage of error `2^-160` and few bad keys.
Under a fixed function of a uniform seed the bad keys are the seeds of irregular matrices. Their share is a premise on the
function, with mean at most `2^-161` over all functions. -/
theorem recipe_met : let Φ := chain [⟨1, 1, sized.Q * (1 / 2 ^ 234)⟩]; let good := Good (1 / 2 ^ 234)
    (Close (once sized) sized good Φ ∧ CloseStrict sized (sparing sized) (fun st m w => (m, w) ∈ st) good Φ ∧
      Light (once sized) 2 ∧ Fresh (once sized) sized good ∧ (∀ k x s, ((sparing sized).step k x s).Calls (fun _ => true) 2) ∧
      (∀ s o, ((sparing sized).fix s o).Calls (fun _ => true) 2) ∧
      (∀ k x s, good k → Only sized.Fit ((sparing sized).step k.pub x s)) ∧
      RatioLe (.ofReal 1) (once sized).key (ideal Stock.key) ∧ spoilt (once sized) good ≤ 1 / 2 ^ 161) ∧
    (∀ seeds, Close (onSeeds seeds) sized good Φ ∧ Light (onSeeds seeds) 2 ∧ Fresh (onSeeds seeds) sized good ∧
      RatioLe (.ofReal 1) (onSeeds seeds).key (idealOn seeds Stock.key) ∧ spoilt (onSeeds seeds) good ≤ irregular seeds) ∧
    Common.mean (unif (Rho → Mat)) (fun E => .ofReal (irregular (seeded E))) ≤ .ofReal (1 / 2 ^ 161) := by
  obtain ⟨close, strict, light, fresh, calls, fit, bad⟩ :=
    stock_attempt_fits sized (1 / 2 ^ 234) (by positivity) (by norm_num) le_rfl sized_fits
  refine ⟨⟨close, strict, light, fresh, calls, fun _ _ => trivial, fit, fun _ => by simp [once], bad.trans (by norm_num)⟩,
    fun seeds => ?_, irregular_mean⟩
  obtain ⟨close, light, fresh⟩ := rekey (idealOn seeds Stock.key) close light fresh
  exact ⟨close, light, fresh, fun _ => by simp, spoilt_le seeds⟩
/-- **What the recipe gives for this signer.** Beside MLWE and SelfTargetMSIS the loss is under `2^-152` in
the ordinary game, and under `2^-151` where a release excuses its own commitment alone. Under any distribution of seed and matrix,
such as a fixed function of a uniform seed, the ordinary game adds twice the share of irregular matrices. -/
theorem recipe_joined (A : Attacker Unit (Bytes ⊕ Option Bytes) (Two (fun _ => Out) Reply) (Bytes × Sig)) (enc)
    (sends : Sends Sum.isLeft A.shadow (2 ^ 74)) (c : A.Usual Sum.isLeft enc (2 ^ 128) (2 ^ 64) (2 ^ 80)) :
    Pr (gameAll (once sized) sized (A.shadow ())) ≤ lattice Stock.key (toNma (once sized) (A.shadow ())) + 1 / 2 ^ 152 ∧
    Pr (strictAll (once sized) sized (fun st m w => (m, w) ∈ st) (A.shadow ())) ≤
      lattice Stock.key (toNmaStrict sized (sparing sized) (A.shadow ())) + 1 / 2 ^ 151 ∧
    ∀ seeds, Pr (gameAll (onSeeds seeds) sized (A.shadow ())) ≤
      latticeOn seeds Stock.key (toNma (onSeeds seeds) (A.shadow ())) + 2 * irregular seeds + 1 / 2 ^ 152 := by
  refine ⟨(ordinary_sized sends c (unif _)).trans ?_, released_sized sends c,
    fun seeds => (ordinary_sized sends c seeds).trans (add_le_add_right (sub_le_self _ (by positivity)) _)⟩
  have := irregular_le
  show lattice Stock.key (toNma (once sized) (A.shadow ())) + _ + _ ≤ _
  norm_num at this ⊢
  linarith
end LowerBounds.Exact.Once
