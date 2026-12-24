import Quantum.Witness.ChainGroverClaims
import Quantum.Witness.GroverTop
import Common.OracleGames.Proof.HashChainTop
import Common.Prog
import Common.Laws
import Common.Oracle
/-! # A witness of a true quantum gain for the rule HashChain: proofs -/
noncomputable section
namespace Quantum.ChainGrover
open Classical Common Matrix Finset Quantum.Wit
open scoped ENNReal

/-! ## Shares of values -/
theorem card_val : Fintype.card Val = 4 * 2 ^ 24 := Fintype.card_fin _
theorem share_rare : (unif Val).toOuterMeasure {y | Rare y} = .ofReal (1 / 4) := by
  have e : Fintype.card {y : Val | Rare y} = 2 ^ 24 := by
    exact (Fintype.card_of_finset' (p := {y : Val | Rare y}) (Finset.Iio (⟨2 ^ 24, by norm_num⟩ : Val))
      fun y => Finset.mem_Iio).trans (Fin.card_Iio _)
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, e, Fintype.card_fin, ENNReal.ofReal_div_of_pos (by norm_num),
    ENNReal.div_eq_div_iff (by simp) (by simp) (by simp) (by simp)]
  norm_num
theorem share_one (t : Val) : (unif Val).toOuterMeasure {y | id y = t} ≤ .ofReal (1 / (4 * 2 ^ 24)) := by
  rw [show {y : Val | id y = t} = {t} from rfl, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, Fintype.card_fin,
    one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num
/-- The bit of a value. -/
def rb (y : Val) : ZMod 2 := if Rare y then 1 else 0
/-- The mean over one value of a function of its bit. -/
def mix (G : ZMod 2 → ℝ) : ℝ := 1 / 4 * G 1 + 3 / 4 * G 0
theorem mix_nonneg {G : ZMod 2 → ℝ} (h : ∀ b, 0 ≤ G b) : 0 ≤ mix G :=
  add_nonneg (mul_nonneg (by norm_num) (h 1)) (mul_nonneg (by norm_num) (h 0))
theorem tsum_rb {G : ZMod 2 → ℝ} (h : ∀ b, 0 ≤ G b) :
    ∑' y, unif Val y * .ofReal (G (rb y)) = .ofReal (mix G) := by
  have h1 : ∑' y, unif Val y * (if Rare y then 1 else 0) = .ofReal (1 / 4) := by
    rw [← share_rare, PMF.toOuterMeasure_apply]
    exact tsum_congr fun y => by by_cases h : Rare y <;> simp [h]
  have h2 : ∑' y, unif Val y * (if Rare y then 0 else 1) = .ofReal (3 / 4) := by
    have : ∑' y, unif Val y * (if Rare y then 1 else 0) + ∑' y, unif Val y * (if Rare y then 0 else 1) = 1 := by
      rw [← ENNReal.tsum_add]
      exact (tsum_congr fun y => by by_cases h : Rare y <;> simp [h]).trans (PMF.tsum_coe (unif Val))
    rw [h1] at this
    rw [show (3 / 4 : ℝ) = 1 - 1 / 4 by norm_num, ENNReal.ofReal_sub _ (by norm_num), ENNReal.ofReal_one]
    exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top (by rw [add_comm]; exact this)
  have split : ∀ y, unif Val y * .ofReal (G (rb y)) =
      unif Val y * (if Rare y then 1 else 0) * .ofReal (G 1) + unif Val y * (if Rare y then 0 else 1) * .ofReal (G 0) := by
    intro y; by_cases hy : Rare y <;> simp [rb, hy]
  rw [tsum_congr split, ENNReal.tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, h1, h2, mix,
    ENNReal.ofReal_add (mul_nonneg (by norm_num) (h 1)) (mul_nonneg (by norm_num) (h 0)),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]

/-! ## The game -/
theorem wins_single (i : Fin 4) (y : Val) : game.Wins () {(i, y)} ↔ Rare y := by
  constructor
  · rintro (⟨a, ha, b, hb, hab, -⟩ | ⟨D', hD, x, u, rfl, hu⟩)
    · exact absurd (by rw [mem_singleton.1 ha, mem_singleton.1 hb]) hab
    · have := mem_singleton.1 (hD (mem_singleton_self _)); cases this; exact hu
  · exact fun h => .inr ⟨{(i, y)}, subset_rfl, i, y, rfl, h⟩
theorem game_ok : game.Ok sizes where
  spread := share_one
  few _ _ := le_rfl
  parts _ _ _ h := by cases h; exact one_pos
  last := by rintro _ _ _ ⟨y, rfl, -⟩; exact ⟨⟨y, mem_singleton_self _⟩, rfl⟩
  one := by rintro _ _ _ ⟨y, rfl, -⟩ a ha b hb - -; rw [mem_singleton.1 ha, mem_singleton.1 hb]
  rest := by rintro _ _ _ ⟨y, rfl, -⟩; simp [game]
  linked := by rintro _ _ _ ⟨y, rfl, -⟩ a ha h; exact absurd (by rw [mem_singleton.1 ha]) h
  rare _ D x _ _ _ hx _ := (MeasureTheory.measure_mono fun y => by
    rintro ⟨D', hD, u, rfl, hu⟩
    rcases (@mem_insert _ (_) _ _ _).1 (hD (mem_singleton_self _)) with e | e
    · exact (Prod.mk.inj e).2 ▸ hu
    · exact absurd e (hx u)).trans (share_rare.trans_le (by norm_num [sizes]))

/-! ## The chance -/
/-- The game around a program, on the values of the oracle. -/
def gameL (p : Prog (Fin 4 ⊕ Fin 4) Reply Unit) : Prog (Fin 4) (fun _ => Val) Bool := do
  let r ← ((fun _ => ()) <$> looks.go p () fun _ => none).serve HashChain.answer ∅
  pure (decide (game.Wins () r.2))
theorem chance_eq (p : Prog (Fin 4 ⊕ Fin 4) Reply Unit) : HashChain.chance game (fun _ => (fun _ => ()) <$> looks.run p) =
    (avg (lazy (fun _ => unif Val) (gameL p) fun _ => none) fun b => if b then 1 else 0).toReal := by
  unfold HashChain.chance avg
  rw [Relay.run_eq, tsum_fintype]
  simp only [Fintype.sum_bool, if_true, mul_one, Bool.false_eq_true, if_false, mul_zero, add_zero]
  exact congrArg (fun q : PMF Bool => (q true).toReal) (PMF.pure_bind () fun _ => lazy _ (gameL p) fun _ => none)
theorem fixed_look (g : Fin 4 → Val) (i : Fin 4) :
    fixed g (gameL (.ask (.inr i) .ret)) = .pure (decide (Rare (g i))) := by
  have : fixed g (gameL (.ask (.inr i) .ret)) = .pure (decide (game.Wins () {(i, g i)})) := by
    simp [gameL, Relay.go, looks, down, HashChain.answer, Prog.bind, Prog.serve, pure, bind, Functor.map, call, fixed,
      Probe.point]
  rw [this]; congr 1; exact decide_eq_decide.2 (wins_single i (g i))
theorem fixed_game (g : Fin 4 → Val) :
    avg (fixed g (gameL (grover.shadow ()))) (fun b => if b then 1 else 0) = .ofReal (hits fun x => rb (g x)) := by
  have e : (0 : ZMod 2) ≠ 1 := by decide
  refine (val_every (S := one 4) (fun p => avg (fixed g (gameL p)) fun b => if b then 1 else 0)
    (fun | .inl x => g x | .inr _ => ()) (·.isLeft) (fun | .inl _, _, _ => rfl) .inl _ (fun _ => rfl) _).trans ?_
  refine (avg_bind (born reflect (post 4 fun x => rb (g x))) (fun i => fixed g (gameL (.ask (.inr i) .ret))) _).trans ?_
  rw [tsum_fintype, hits, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (weight_nonneg _ i) (by split <;> norm_num)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [born_eq _ _ _ (mass_shift_first (by norm_num) _) (mass_reflect _) (weight_nonneg _) (sum_weight _),
    ENNReal.ofReal_mul (weight_nonneg _ i)]
  congr 1
  rw [fixed_look, avg_pure]
  by_cases h : Rare (g i) <;> simp [rb, h, e]
/-- The program that reads the four bits in order. -/
def four : Prog (Fin 4) (fun _ => Val) (Fin 4 → ZMod 2) := .ask 0 fun a => .ask 1 fun b =>
  .ask 2 fun c => .ask 3 fun d => .ret ![rb a, rb b, rb c, rb d]
theorem lazy_four : avg (lazy (fun _ => unif Val) four fun _ => none) (fun v => .ofReal (hits v)) =
    .ofReal (mix fun a => mix fun b => mix fun c => mix fun d => hits ![a, b, c, d]) := by
  rw [← tsum_rb fun _ => mix_nonneg fun _ => mix_nonneg fun _ => mix_nonneg fun _ => hits_nonneg _,
    four, lazy_ask_none _ rfl, avg_bind]
  refine tsum_congr fun a => congrArg _ ?_
  rw [← tsum_rb fun _ => mix_nonneg fun _ => mix_nonneg fun _ => hits_nonneg _, lazy_ask_none _ (by simp), avg_bind]
  refine tsum_congr fun b => congrArg _ ?_
  rw [← tsum_rb fun _ => mix_nonneg fun _ => hits_nonneg _, lazy_ask_none _ (by simp), avg_bind]
  refine tsum_congr fun c => congrArg _ ?_
  rw [← tsum_rb fun _ => hits_nonneg _, lazy_ask_none _ (by simp), avg_bind]
  exact tsum_congr fun d => congrArg _ (avg_pure _ _)
theorem wins_eq : wins = 17 / 32 := by
  have e : (0 : ZMod 2) ≠ 1 := by decide
  unfold wins
  rw [chance_eq, avg_eq _ _ four _ (fun v => .ofReal (hits v)) fun g => (fixed_game g).trans (Eq.symm ((avg_pure _ _).trans
    (congrArg (fun v => ENNReal.ofReal (hits v)) (funext fun x => by fin_cases x <;> rfl)))), lazy_four,
    ENNReal.toReal_ofReal (mix_nonneg fun _ => mix_nonneg fun _ => mix_nonneg fun _ => mix_nonneg fun _ => hits_nonneg _)]
  simp only [mix, hits, Wit.weight, Fin.sum_univ_four, sign, Matrix.cons_val, e, e.symm, if_true, if_false]
  norm_num
/-! ## The claim -/
theorem fits (a c : Probe (Fin 4) → Bool) (ha : ∀ x, a (.ask x)) : looks.Fits Sum.isLeft a c (grover.shadow ()) 1 1 := by
  refine fits_of_own _ (fun | .inl x, _, _ => ⟨.ask (.inl (.ask x)) .ret, ⟨ha x, one_pos, fun _ => trivial⟩, rfl⟩) ?_
  refine (congrArg (Law.Own _ _ _ · _ 1) (Law.map_bind _ _ _)).mpr
    (own_every _ (fun j => Sum.inl _) _ (fun _ => rfl) _ fun _ i _ => ?_)
  exact (if_neg (by simp)).mpr ⟨Bool.toNat_le _, fun _ => trivial⟩
theorem gain : Gain := by
  refine ⟨⟨mass_first (by norm_num), fun _ => ⟨fun x => ⟨⟨1, rfl, one_pos, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩,
    (Finset.card_singleton _).le, le_rfl, reflect_keeps.trans (Wit.one_any _ _), fun i => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    game_ok, fun _ => fits _ _ fun _ => rfl, wins_eq, fun h => ?_, fun p hp => ?_⟩
  · have := h _ _ _ _ game (fun _ => looks) game_ok fun _ =>
      ⟨fits _ _ fun _ => rfl, fits _ _ fun _ => rfl, fun x _ a b => absurd a b⟩
    rw [show HashChain.chance _ _ = wins from rfl, wins_eq] at this
    norm_num at this
  · have := HashChain.counted.2 _ _ _ Sum.isLeft Sum.isLeft p sizes 1 1 1 (1 / 4) hp (by norm_num [sizes]) (by norm_num)
      fun _ _ => le_rfl
    convert this using 1
    norm_num [sizes]
end Quantum.ChainGrover
