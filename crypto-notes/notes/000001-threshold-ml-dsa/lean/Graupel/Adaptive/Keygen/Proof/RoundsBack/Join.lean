import Graupel.Adaptive.Keygen.Proof.RoundsBack.Shares
import Graupel.Adaptive.Keygen.Proof.NetBack.Join
/-! # Part (b) on real messages: the steps give the claims -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Whole
open Classical Finset Function Common Common.Threshold Graupel.Falls Graupel.Proof
open Moulin.Engine (soundnessError)
open Graupel.Keygen.Whole (TailMatrix checks price lead)
open Graupel.Keygen.Links (guesses)
open Net (Seat rivals)
open Rounds (tosses)
open Back (Rises rises_bound rises_back rises_price rises_rejection reach reach_le core longRate)
open After.Exact Cost Share
set_option exponentiation.threshold 600

attribute [local irreducible] Law.Calls Leaves bound price checks Back.back Back.core in
/-- One cell, over the ideal engine. -/
theorem solo_le {T N : ℕ} {h : Party} {E : Evaluator} {F : Primitives E} {c : Count} {X : (solo T N h F c).Adversary}
    (one : OneParty) (reaches : Back.Reaches) (rounds : Back.Rounds) (tables : Back.Tables) (long : Back.Long)
    (tails : Back.Tails) (eager : Back.Eager) (lowers : Back.Lowers) (hosts : Back.Hosts) (laws : Back.Laws) (mirrors : Back.Mirrors)
    (matrix : TailMatrix) (fit : Fit T N h) (blind : IdealKeygen.Blind E) {ε a₀ a₁ a₂ : ℝ} (ε0 : 0 ≤ ε)
    (right : IdealKeygen.Correct E ε) {q M : ℕ} (within : Law.Calls (fun _ => true) (X ()) q)
    (few : After.Bounded F T N (Solo.forger T N F c h X) q (M + 1)) (top : reach q (M + 1) ≤ 2 ^ 256)
    (a2 : 0 ≤ a₂) (terms : let B := Solo.forger T N F c h X; let S := After.central F T N B
      After.advCollision F T N B ≤ a₀ ∧
      After.Ideal.table c.late S + After.advGenerator c.late After.drawn S + After.advLock c.late After.drawn S ≤ a₁ ∧
      advantage IdealKeygen.circular (Back.toCircular c.late S) + advantage IdealKeygen.openingLwe (Back.toOpening c.late S) +
        (longRate + 2 ^ (-20 : ℝ)) * core c (Back.toLong c.late S) ≤ a₂) :
    (solo T N h F c).chance N (others N h) X ≤ checks q + price (bound (calls q (M + 1)) ε (a₀ + calls q (M + 1) / 2 ^ 256) a₁
        (Back.back a₂ (Back.portion T N h F c X).toReal)) := by
  obtain ⟨h1, h2, h3, -⟩ := id fit
  have pos : 1 ≤ T := one_le_two.trans h1
  have n0 := Figure.calls_nonneg q (M + 1)
  obtain ⟨t₀, t₁, t₂⟩ := terms
  have low (i) := (After.central_costs After.fronted After.imitated After.paid pos h2 h3 few 1 1 1 i).calls (c := fun _ => true) Back.marks_le
  have cell := Back.cell_le rounds tables long tails eager lowers hosts laws mirrors matrix fit _ low top t₂
  have main := one T N h E F c _ _ h1 h2 h3 fit.2.2.2 blind within
  refine main.trans (add_le_add_right (Join.price_after ((reaches T N E F c _ ε _ _ _ pos h2 h3 ε0 right few cell).trans ?_)) _)
  have r0 := rises_rejection.nonneg _ ((rises_back a2).nonneg _ (ENNReal.toReal_nonneg (a := Back.portion T N h F c X)))
  generalize Solo.forger T N F c h X = B at t₀ t₁ ⊢
  have m0 : 0 ≤ After.Ideal.table c.late (After.central F T N B) + After.advGenerator c.late After.drawn (After.central F T N B) +
      After.advLock c.late After.drawn (After.central F T N B) :=
    add_nonneg (add_nonneg (After.ideal_nonneg ..) (abs_nonneg _)) (sum_nonneg fun _ _ => abs_nonneg _)
  unfold bound
  exact add_le_add (add_le_add_left (add_le_add_left t₀ _) _) (Real.rpow_le_rpow (by positivity)
    (mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_left t₁ _) _) (by norm_num)) (by norm_num))
theorem closing {X Y e e' s t g w z : ℝ} (X1 : 1 ≤ X) (Y1 : 1 ≤ Y) (e0 : 0 ≤ e) (e1 : 0 ≤ e') (s0 : 0 ≤ s) (t0 : 0 ≤ t) (g0 : 0 ≤ g) :
    e + s + Y * (e' + (X * (w + z) + g)) + t + 2 * g ≤ X * (2 * (t + g) + e + s + Y * (e' + (t + g) + w + z)) := by
  have Y0 := zero_le_one.trans Y1
  have b₁ := mul_le_mul_of_nonneg_right X1 (show 0 ≤ 2 * (t + g) + e + s by positivity)
  have b₂ := mul_le_mul_of_nonneg_right X1 (show 0 ≤ Y * (e' + (t + g)) by positivity)
  have b₃ := mul_nonneg Y0 t0
  nlinarith
attribute [local irreducible] Law.Calls Leaves bound price checks Back.back wired cell oblivious reduced Discreet in
theorem _root_.Graupel.Adaptive.Keygen.RoundsBack.wayBackWith_of (parts : Parts) (primes : Primes) (gathers : Gathers) (widens : Widens)
    (hosts : Hosts) (alone : Wire.Alone) (kernels : NetBack.Kernels) (one : OneParty) (reaches : Back.Reaches)
    (rounds : Back.Rounds) (tables : Back.Tables) (long : Back.Long) (tails : Back.Tails) (ends : Back.Ends) (eager : Back.Eager)
    (lowers : Back.Lowers) (laws : Back.Laws) (mirrors : Back.Mirrors) (matrix : TailMatrix)
    {x y} (u₀ : x ∈ generatorTerms) (f : ∀ B, World.rom.nma65 true B ≤ y B) : WayBackWith x y :=
  fun T N J loads E F c shown A qH q M m ε e e' a₀ a₁ a₂ a₃ => by
  intro h1 h2 h3 ε0 blind right plain₀ fair u terms
  let n := calls (qH + 6 * M) (M + 1); let g := tosses q m + guesses q M; let core' := weighed c y
  show _ ≤ Real.exp (N * 2 ^ (-75.79 : ℝ) + 2 ^ (-70 : ℝ)) * T * (2 * g + e + soundnessError 1 +
    Moulin.Engine.factor 1 * (e' + g + checks (qH + 6 * M) + price (bound n ε (a₀ + n / 2 ^ 256) a₁
      (Back.back a₂ (core' (oblivious T loads F c J A) / T + a₃ + g + 2 * 2 ^ (-200 : ℝ))))))
  have hosts' : Back.Hosts := fun T N E F c κ => let ⟨U, μ, _, a, b⟩ := hosts T N E F c κ; ⟨U, μ, a, b⟩
  have pos : 1 ≤ T := one_le_two.trans h1
  have k (K) : core c K ≤ core' K := add_le_add_left (mul_le_mul_of_nonneg_left (f K) (by split_ifs <;> positivity)) _
  have k0 (K) : 0 ≤ core c K := by
    have : 0 ≤ World.rom.nma65 true K := Env.pr_nonneg ..
    unfold core; split_ifs <;> positivity
  have r0 : 0 ≤ longRate + 2 ^ (-20 : ℝ) := add_nonneg ENNReal.toReal_nonneg (by positivity)
  have gen (h : Seat N) : After.advGenerator c.late After.drawn (After.central F T N (forger T loads F c J h A)) ≤
      x ((After.Solver.generator After.drawn F T N c.late).run (forger T loads F c J h A) ()) := by
    have asks : Asks ((After.Solver.generator After.drawn F T N c.late).run (forger T loads F c J h A) ()) (2 ^ 64) := by
      rw [After.Solver.run_generator]
      exact ((After.costs E F T N c.late).2.2 _ _ _ _ _ pos h2 h3 (forger_bounded h3 u)).1
    exact ((After.Solver.names E F T N c.late).1 _ _ _).1.trans_le (Graupel.Top.generator_term u₀ _ asks)
  have n0 : 0 ≤ n := Figure.calls_nonneg ..
  have g₁ : 0 ≤ tosses q m := by unfold tosses; positivity
  have g₂ : 0 ≤ guesses q M := by unfold guesses; positivity
  have g0 : 0 ≤ g := add_nonneg g₁ g₂
  obtain ⟨y₀, y₁, z₀, z₁, z₂, z₃⟩ := terms ⟨0, pos.trans h2⟩ pos
  have e0 : 0 ≤ e := le_trans (add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)) y₀
  have e1 : 0 ≤ e' := le_trans (add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => add_nonneg (add_nonneg (add_nonneg (abs_nonneg _)
    (sum_nonneg fun _ _ => abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)) (by positivity)) y₁
  have a0 : 0 ≤ a₀ := le_trans ENNReal.toReal_nonneg z₀
  have a1 : 0 ≤ a₁ := le_trans (add_nonneg (add_nonneg (After.ideal_nonneg ..) ((abs_nonneg _).trans (gen _))) (sum_nonneg fun _ _ => abs_nonneg _)) z₁
  have a2 : 0 ≤ a₂ := le_trans (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg r0 ((k0 _).trans (k _)))) z₂
  have a3 : 0 ≤ a₃ := le_trans (sum_nonneg fun _ _ => abs_nonneg _) z₃
  have c0 : 0 ≤ checks (qH + 6 * M) := le_trans (by positivity) (Figure.checks_ge (by positivity))
  have s0 : 0 ≤ soundnessError 1 := by unfold soundnessError; positivity
  have f1 : 1 ≤ Moulin.Engine.factor 1 := Real.one_le_exp (by positivity)
  have shift : Rises fun x => x + a₃ + g + 2 * 2 ^ (-200 : ℝ) := ((Rises.same.add a3).add g0).add (by positivity)
  have inner := (rises_bound n0 ε0 (show 0 ≤ a₀ + n / 2 ^ 256 by positivity) a1).comp (rises_back a2)
  have front : 0 ≤ 2 * g + e + soundnessError 1 := by positivity
  have outer := Rises.plus front (Rises.times (zero_le_one.trans f1) (Rises.plus (add_nonneg (add_nonneg e1 g0) c0) (rises_price.comp inner)))
  have whole := outer.comp shift
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (whole.mono _ _ (div_nonneg (k0 (oblivious T loads F c J A)) T.cast_nonneg)
    (div_le_div_of_nonneg_right (k _) T.cast_nonneg)) (by positivity))
  by_cases top : reach (qH + 6 * M) (M + 1) ≤ 2 ^ 256
  swap
  · have big : 1 ≤ n / 2 ^ 256 := (one_le_div (by positivity)).2 (le_trans (by exact_mod_cast (not_le.1 top).le) (reach_le ..))
    refine (Env.pr_le_one ..).trans (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp (by positivity)) (by exact_mod_cast pos)) (le_add_of_nonneg_of_le front
        (one_le_mul_of_one_le_of_one_le f1 (le_add_of_nonneg_of_le (add_nonneg (add_nonneg e1 g0) c0) (Figure.one_le_price ?_)))))
    have := (rises_bound n0 le_rfl le_rfl a1).nonneg _ ((rises_back a2).nonneg _ (shift.nonneg _
      (div_nonneg (k0 (oblivious T loads F c J A)) T.cast_nonneg)))
    unfold bound at this ⊢
    linarith
  have card : #{h : Seat N | h.val < T} = T := (Fin.card_filter_val_lt ..).trans (min_eq_right h2)
  have sum := whole.sum_le _ _ (fun _ _ => ENNReal.toReal_nonneg) (shares_le (loads := loads) (c := c) hosts h2 h3 ends pos u
    (le_trans (by simp only [reach, max_self]; omega) top)) (card.symm ▸ pos)
  rw [card] at sum
  rw [mul_assoc, Real.exp_add, mul_assoc]
  refine (parts T N J loads E F c shown A qH q M m h1 h2 h3 plain₀ fair u).trans (mul_le_mul_of_nonneg_left (le_trans ?_
    (mul_le_mul_of_nonneg_left sum (Real.exp_pos _).le)) (Real.exp_pos _).le)
  rw [mul_sum]
  refine sum_le_sum fun h l => ?_
  have lt := (mem_filter.1 l).2
  have lt' : h.party.val < T := (Net.party_val h3 h).trans_lt lt
  obtain ⟨t, t', t₀, t₁, t₂, t₃⟩ := terms h lt
  have v := counted (loads := loads) (c := c) (h := h) h3 u
  have plain := And.intro t₀ (And.intro (le_trans (add_le_add_left (add_le_add_right (gen h) _) _) t₁)
    (le_trans (add_le_add_right (mul_le_mul_of_nonneg_left (k _) r0) _) t₂))
  rw [forger_eq] at plain
  have lone := solo_le one reaches rounds tables long tails eager lowers hosts' laws mirrors matrix ⟨h1, h2, h3, lt'⟩ blind ε0 right
    (within (h := h.party) (loads := loads) (c := c) v) (bounded v) top a2 plain
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at lone
  have prime := primes J.late T N h.party loads E F c (reduced T loads F c J h A) ⟨h2, h3, lt'⟩
  have wire := alone J.late T N loads E F c _ qH q M h1 h2 h3 v h.party lt'
  have net := Keygen.Program.Main.on_network _ (Rounds.after T J loads F c h) N N _ 0 1 (cell T loads F c J h A) (Net.sized (h1.trans h2) h3 h)
  have first := Keygen.Program.Main.first_session _ (Wire.cellHost J.late T N h.party loads F c) N (rivals N h) (reduced T loads F c J h A)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (outer.mono _ _ ENNReal.toReal_nonneg (share_le hosts h2 h3 lt gathers widens kernels u t₃))
    (Real.exp_pos _).le)
  have E1 : 1 ≤ Real.exp (2 ^ (-70 : ℝ)) := Real.one_le_exp (by positivity)
  have all := (first.trans_le wire).trans (add_le_add_left (prime.trans (mul_le_mul_of_nonneg_left lone (Real.exp_pos _).le)) _)
  unfold reduced at all ⊢
  have net' := net.trans (add_le_add (add_le_add_left t _) (mul_le_mul_of_nonneg_left (add_le_add t' all) (zero_le_one.trans f1)))
  refine (add_le_add_left (add_le_add_left net' _) _).trans ?_
  exact closing E1 f1 e0 e1 s0 g₁ g₂
theorem _root_.Graupel.Adaptive.Keygen.RoundsBack.claims_of (w : ∀ {x y}, x ∈ generatorTerms → (∀ B, World.rom.nma65 true B ≤ y B) → WayBackWith x y) :
    WayBack ∧ FromStandard :=
  ⟨w (.inl rfl) fun _ => le_rfl, fun _ u => ⟨fun _ v => w u (Graupel.Top.key_term v),
    fun passes pre S low high => w u fun B => Graupel.Ending.toStock B passes pre S low high⟩⟩
end Graupel.Adaptive.Keygen.RoundsBack.Whole
