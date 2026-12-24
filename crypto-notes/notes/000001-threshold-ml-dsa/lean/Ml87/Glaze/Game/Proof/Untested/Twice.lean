import Ml87.Glaze.Game.Proof.Untested.Plan
import Ml87.Glaze.Game.Proof.Untested.TwiceFront
import Ml87.Glaze.Game.Proof.Figures.All
-- A copy of `Glaze.Game.Proof.Untested.Twice` at the constants of ML-DSA-87.
/-! # A block that serves twice: how often both turns pass -/
noncomputable section
namespace Glaze.Game.Untested.Proof
open Common hiding Vec
open Common.Threshold Common.KeyOnly Real Classical JointTest Prem Glaze.Game.Run Glaze.Game.Run.Passing
open Finset hiding image
open scoped ENNReal
namespace TwiceRate
variable {Γ : Setting} (P : Probe Γ) (g : Table Γ) (δ : Pad 11) (k : Public) (d : Deal Γ.ρ) (mu : Bytes)

/-- The two picks, if both exist and differ. -/
def two (x : Pad 11) : Option (Chal × Chal) := (pickAt g.H (Γ.rules #P.S) k mu x).bind fun p =>
  (pickAt g.H (Γ.rules #P.S) k mu (x + δ)).bind fun p' => if p.c ≠ p'.c then some (p.c, p'.c) else none
theorem two_ne (x : Pad 11) : two P g δ k mu x ≠ none ↔ ∃ p ∈ pickAt g.H (Γ.rules #P.S) k mu x, ∃ p' ∈ pickAt g.H (Γ.rules #P.S) k mu (x + δ), p.c ≠ p'.c := by
  unfold two
  cases pickAt g.H (Γ.rules #P.S) k mu x <;> cases pickAt g.H (Γ.rules #P.S) k mu (x + δ) <;> simp
variable {P g δ k mu} in
theorem two_some {x c} (h : two P g δ k mu x = some c) : ∃ p p', pickAt g.H (Γ.rules #P.S) k mu x = some p ∧
    pickAt g.H (Γ.rules #P.S) k mu (x + δ) = some p' ∧ c = (p.c, p'.c) ∧ p.c ≠ p'.c := by
  obtain ⟨p, e, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨p', e', h⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at h with ne
  exact ⟨p, p', e, e', (Option.some.inj h).symm, ne⟩
abbrev rest : Pair := Γ.Δ.rest d P.S P.i
/-- One turn, for given entry, twist, coin and nonce. -/
def turn (e : Run.Listed) (w : Twist Γ.R) (E : ℤ) (y : Drawn) (δ : Pad 11) : PMF (Option Chal) :=
  (pickAt g.H (Γ.rules #P.S) k mu (cells (image k.1.2 y.2) + δ)).elim (.pure none) fun p => (scored Γ.ρ (rest P d) e.1.κ y.1.2 p.c).map fun θ =>
    if Γ.ρ.InWindow (E + θ - (Γ.ρ.T' - 1) * Γ.ρ.half : ℤ) ∧ e.1.Proves Γ.ρ w p.c y.1.1 θ then some p.c else none
/-- The result of both turns. -/
def turns (fits : Prop) (e : Run.Listed) (w : Twist Γ.R) (E : ℤ) (y : Drawn) : PMF (Option Heard) :=
  (turn P g k d mu e w E y 0).bind fun c => (turn P g k d mu e w E y δ).map fun c' =>
    if fits then c.bind fun c => c'.map fun c' => (c - c', scale (c - c') (modq d.secret.1)) else none
/-- The same as a program. -/
def turnCode (e : Run.Listed) (w : Twist Γ.R) (E : ℤ) (y : Drawn) (δ : Pad 11) : (world Γ).Prog (Option Chal) := do
  let some p ← steered (Γ.rules #P.S) (world Γ).hash k mu (cells (image k.1.2 y.2) + δ) | pure none
  let θ ← sample (scored Γ.ρ (rest P d) e.1.κ y.1.2 p.c)
  pure (if Γ.ρ.InWindow (E + θ - (Γ.ρ.T' - 1) * Γ.ρ.half : ℤ) ∧ e.1.Proves Γ.ρ w p.c y.1.1 θ then some p.c else none)
theorem fixed_turn (e w E y) : fixed g (turnCode P k d mu e w E y δ) = turn P g k d mu e w E y δ := by
  refine (Witness.fixed_bind g (steered ..) _).trans ?_
  erw [(reads_fixed g).steered (H := g.H) (fun _ => rfl), PMF.pure_bind]
  unfold turn
  cases pickAt g.H (Γ.rules #P.S) k mu (cells (image k.1.2 y.2) + δ) <;> rfl
theorem fixed_twice : fixed g (bareTwice P δ k d mu) = (each Γ.ρ.K fun _ => listed (Γ.Δ.shape #P.S (rest P d))).bind fun e =>
    Γ.R.twist.bind fun w => Γ.ρ.coin.bind fun E => (committed Γ.ρ k.1.2 (rest P d) (e P.n) w).bind
      (turns P g δ k d mu (∀ n, (e n).1.Fits) (e P.n) w E.1) := by
  refine congrArg _ (funext fun e => congrArg _ (funext fun w => congrArg _ (funext fun E => congrArg _ (funext fun y => ?_))))
  refine (Witness.fixed_bind g (turnCode P k d mu (e P.n) w E.1 y 0) _).trans ?_
  rw [fixed_turn, turns]
  refine congrArg _ (funext fun c => (Witness.fixed_bind g (turnCode P k d mu (e P.n) w E.1 y δ) _).trans ?_)
  rw [fixed_turn]
  exact congrArg _ (funext fun c' => congrArg PMF.pure (by congr))
/-- Two independent scores both pass, unless one of them is far or has no proof. -/
theorem both_pass (a b : PMF ℤ) {W Q Q' : ℤ → Prop} (h : ∀ θ, ¬ Far θ → W θ) :
    1 ≤ (mean a fun θ => mean b fun θ' => ind ((W θ ∧ Q θ) ∧ W θ' ∧ Q' θ')) + ((mean a fun θ => ind (Far θ)) + mean b fun θ => ind (Far θ)) +
      ((mean a fun θ => ind ¬ Q θ) + mean b fun θ => ind ¬ Q' θ) := by
  refine le_of_le_of_eq (le_mean a fun θ _ => le_mean b (g := fun θ' => ind ((W θ ∧ Q θ) ∧ W θ' ∧ Q' θ') + (ind (Far θ) + ind (Far θ')) +
    (ind (¬ Q θ) + ind (¬ Q' θ'))) fun θ' _ => ?_) (by simp only [mean_add, mean_const])
  by_cases f : Far θ; · rw [ind_pos f]; exact le_add_right (le_add_left le_self_add)
  by_cases f' : Far θ'; · rw [ind_pos f']; exact le_add_right (le_add_left le_add_self)
  by_cases q : Q θ; swap; · rw [ind_pos q]; exact le_add_left le_self_add
  by_cases q' : Q' θ'; swap; · rw [ind_pos q']; exact le_add_left le_add_self
  rw [ind_pos ⟨⟨h θ f, q⟩, h θ' f', q'⟩]; exact le_add_right le_self_add
/-- The first and the second of two different picks. -/
abbrev first (t : Common.Vec 8 Fq) : Option Chal := (two P g δ k mu (cells t)).map (·.1)
abbrev second (t : Common.Vec 8 Fq) : Option Chal := (two P g δ k mu (cells t)).map (·.2)
theorem turns_ge (exact : ExactOne) (short : size d.secret.1 ≤ 2 ^ 14) (fits : Prop) (w : Twist Γ.R) (E : ℤ) (z : Run.Listed × Drawn) :
    ind (Zone Γ.ρ E) * ind (first P g δ k mu (image k.1.2 z.2.2) ≠ none) ≤
      mean (turns P g δ k d mu fits z.1 w E z.2) (fun o => ind (∃ h ∈ o, leastSquares [h] = d.secret.1)) +
      ind (Zone Γ.ρ E) * (atPick (first P g δ k mu) Γ.ρ k.1.2 (rest P d) z (fun _ θ => ind (Far θ)) +
        atPick (second P g δ k mu) Γ.ρ k.1.2 (rest P d) z fun _ θ => ind (Far θ)) +
      (atPick (first P g δ k mu) Γ.ρ k.1.2 (rest P d) z (fun c θ => ind ¬ z.1.1.Proves Γ.ρ w c z.2.1.1 θ) +
        atPick (second P g δ k mu) Γ.ρ k.1.2 (rest P d) z fun c θ => ind ¬ z.1.1.Proves Γ.ρ w c z.2.1.1 θ) + ind ¬ fits := by
  by_cases f : fits; swap
  · rw [ind_pos f]; exact le_add_left (mul_le_one' (ind_le_one _) (ind_le_one _))
  by_cases zone : Zone Γ.ρ E; swap
  · rw [ind_neg zone, zero_mul]; exact zero_le
  cases e : two P g δ k mu (cells (image k.1.2 z.2.2)) with
  | none => simp [first, e]
  | some c =>
    obtain ⟨p, p', e₁, e₂, rfl, ne⟩ := two_some e
    refine le_add_right ((mul_le_one' (ind_le_one _) (ind_le_one _)).trans ?_)
    simp only [atPick, first, second, e, Option.map_some, Option.elim_some, ind_pos zone, one_mul, turns, turn, add_zero, e₁, e₂, mean_bind,
      mean_map, if_pos f]
    refine (both_pass _ _ zone).trans (add_le_add_left (add_le_add_left (mean_mono _ fun θ _ => mean_mono _ fun θ' _ => ind_mono fun h => ?_) _) _)
    rw [if_pos h.1, if_pos h.2]
    exact ⟨_, rfl, exact _ _ _ (fit_of_pick e₁) (fit_of_pick e₂) ne short⟩
theorem rows_K : ∀ ρ ∈ rows, ρ.K ≤ 375 := by decide +kernel
/-- The arithmetic of the end. -/
theorem finish_le {z z₀ u S a k : ℝ≥0∞} {x : ℝ} (x0 : 0 ≤ x) (z0 : .ofReal (0.1875 * x) ≤ z) (z1 : z ≤ 1) (u1 : u ≤ 1) (S1 : S ≤ 1)
    (k1 : k ≤ .ofReal 1.0001) (low : u ≤ k * a) (up : z * a ≤ S + z * (k * (u * .ofReal 0.0136) + k * (u * .ofReal 0.0136)) + z₀) :
    .ofReal (0.18 * x) * u ≤ S + z₀ := by
  by_cases t : z₀ = ⊤; · simp [t]
  replace up := (mul_le_mul_right low z).trans ((mul_left_comm ..).trans_le ((mul_le_mul_right up k).trans (by gcongr :
    _ ≤ .ofReal 1.0001 * (S + z * (.ofReal 1.0001 * (u * .ofReal 0.0136) + .ofReal 1.0001 * (u * .ofReal 0.0136)) + z₀))))
  lift z to NNReal using ne_top_of_le_ne_top ENNReal.one_ne_top z1
  lift u to NNReal using ne_top_of_le_ne_top ENNReal.one_ne_top u1
  lift S to NNReal using ne_top_of_le_ne_top ENNReal.one_ne_top S1
  lift z₀ to NNReal using t
  simp (disch := positivity) only [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul, ← ENNReal.ofReal_add, ENNReal.ofReal_le_ofReal_iff] at z0 up ⊢
  nlinarith [mul_le_mul_of_nonneg_right z0 u.2, mul_nonneg z.2 u.2, S.2, z₀.2]
/-- **Both turns pass** with `0.18 e^(-Λ)` times the share of sums with two picks. -/
theorem rate (exact : ExactOne) {r} (s : Sane P r k d) (short : size d.secret.1 ≤ 2 ^ 14) :
    .ofReal (0.18 * exp (-(Γ.ρ.level / 1000))) * mean (Common.unif (Pad 11))
      (fun x => ind (∃ p ∈ pickAt g.H (Γ.rules #P.S) k mu x, ∃ p' ∈ pickAt g.H (Γ.rules #P.S) k mu (x + δ), p.c ≠ p'.c)) ≤
    mean (fixed g (bareTwice P δ k d mu)) (fun o => ind (∃ h ∈ o, leastSquares [h] = d.secret.1)) + 2⁻¹ ^ 101 := by
  have ch := Qty.figured _ s.haar _ s.row
  have key := s.check
  have f₁ (t c) (e : first P g δ k mu t = some c) : Fit c := by
    obtain ⟨_, e', rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨_, _, h, -, rfl, -⟩ := two_some e'
    exact fit_of_pick h
  have f₂ (t c) (e : second P g δ k mu t = some c) : Fit c := by
    obtain ⟨_, e', rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨_, _, -, h, rfl, -⟩ := two_some e'
    exact fit_of_pick h
  have s₁ (t c e) := signer s.row s.smooth key.2 (f₁ t c e)
  have s₂ (t c e) := signer s.row s.smooth key.2 (f₂ t c e)
  have share (f : Chal × Chal → Chal) : mean inside (fun t => ind ((two P g δ k mu (cells t)).map f ≠ none)) = mean (Common.unif (Pad 11))
      fun x => ind (∃ p ∈ pickAt g.H (Γ.rules #P.S) k mu x, ∃ p' ∈ pickAt g.H (Γ.rules #P.S) k mu (x + δ), p.c ≠ p'.c) := by
    rw [← JointTest.Proof.inside_cells 0, mean_map]
    simp only [add_zero, ← two_ne, ne_eq, Option.map_eq_none_iff]
  have es : ENNReal.ofReal Numbers.es ≤ .ofReal 1.0001 := ENNReal.ofReal_le_ofReal (by unfold Numbers.es smoothFactor; norm_num)
  have swap (φ : Twist Γ.R → Run.Listed × Drawn → ℝ≥0∞) : mean (each Γ.ρ.K fun _ => listed (Γ.Δ.shape #P.S (rest P d))) (fun e =>
      mean Γ.R.twist fun w => mean (committed Γ.ρ k.1.2 (rest P d) (e P.n) w) fun y => φ w (e P.n, y)) =
      mean Γ.R.twist fun w => mean (Passing.front Γ.ρ k.1.2 (rest P d) (Γ.Δ.shape #P.S (rest P d)) w) (φ w) := by
    rw [Gauss.mean_each_coord _ P.n fun e => mean Γ.R.twist fun w => mean (committed Γ.ρ k.1.2 (rest P d) e w) fun y => φ w (e, y), mean_comm]
    simp only [Passing.front, mean_bind, mean_map]
  have all := mean_mono (each Γ.ρ.K fun _ => listed (Γ.Δ.shape #P.S (rest P d))) fun e _ => mean_mono Γ.R.twist fun w _ =>
    mean_mono Γ.ρ.coin fun E _ => mean_mono (committed Γ.ρ k.1.2 (rest P d) (e P.n) w) fun y _ =>
      turns_ge P g δ k d mu exact short (∀ n, (e n).1.Fits) w E.1 (e P.n, y)
  simp only [mean_add, mean_mul, mean_mul_const, mean_const] at all
  rw [swap fun _ z => ind (first P g δ k mu (image k.1.2 z.2.2) ≠ none), swap fun _ z => atPick _ _ _ _ z _, swap fun _ z => atPick _ _ _ _ z _,
    swap fun w z => atPick _ _ _ _ z fun c θ => ind ¬ z.1.1.Proves Γ.ρ w c z.2.1.1 θ,
    swap fun w z => atPick _ _ _ _ z fun c θ => ind ¬ z.1.1.Proves Γ.ρ w c z.2.1.1 θ, add_assoc _ (_ + _)] at all
  rw [fixed_twice]
  simp only [mean_bind]
  refine (finish_le (exp_pos _).le (le_zone s.row) (mean_ind_le_one ..) (mean_ind_le_one ..) (mean_le_one _ fun _ => mean_le_one _ fun _ =>
    mean_le_one _ fun _ => mean_le_one _ fun _ => mean_ind_le_one ..) es (share _ ▸ (le_mean _ fun w _ => picked_ge _ s₁ w).trans_eq (mean_mul ..))
    (all.trans (add_le_add (add_le_add_right (mul_le_mul_right (add_le_add (mean_le _ fun w _ => share _ ▸ far_pick _ s₁ s.row w)
      (mean_le _ fun w _ => share _ ▸ far_pick _ s₂ s.row w)) _) _) (?_ : _ ≤ (2⁻¹ ^ 101 : ℝ≥0∞)))))
  have long : mean (each Γ.ρ.K fun _ => listed (Γ.Δ.shape #P.S (rest P d))) (fun e => ind ¬ ∀ n, (e n).1.Fits) ≤ 375 * .ofReal (2⁻¹ ^ 185) := by
    refine (mean_ind_mono _ fun e _ h => let ⟨n, h⟩ := not_forall.1 h; ⟨n, mem_univ n, h⟩).trans ((mean_ind_exists_le univ _ _).trans ?_)
    refine (sum_le_card_nsmul _ _ _ fun n _ => (Gauss.mean_each_coord _ n fun e : Run.Listed => ind ¬ e.1.Fits).trans_le
      (((mean_map _ _ ind).symm.trans (mean_ind_true _)).trans_le (ch.long _))).trans ?_
    rw [nsmul_eq_mul, card_univ, Fintype.card_fin]
    gcongr
    exact_mod_cast rows_K _ s.row
  refine (add_le_add (add_le_add (fail_pick _ s₁ fun t c e => ch.fail _ c key.1 (f₁ t c e) (room s.row key.2 (f₁ t c e)))
    (fail_pick _ s₂ fun t c e => ch.fail _ c key.1 (f₂ t c e) (room s.row key.2 (f₂ t c e)))) long).trans ((by gcongr : _ ≤
      .ofReal 1.0001 * .ofReal (2⁻¹ ^ 169) + .ofReal 1.0001 * .ofReal (2⁻¹ ^ 169) + 375 * ENNReal.ofReal (2⁻¹ ^ 185)).trans ?_)
  rw [← ENNReal.ofReal_ofNat 375, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos, ← ENNReal.ofReal_pow (by norm_num)]
  simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
end TwiceRate

theorem twiceRate (h : ExactOne) : TwiceRate := fun _ P g δ _ k d mu s short => TwiceRate.rate P g δ k d mu h s short

end Glaze.Game.Untested.Proof
