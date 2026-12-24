import Graupel.Adaptive.Keygen.Proof.Back.Upper
import Graupel.Adaptive.Keygen.Proof.Tight
import Graupel.Keygen.Whole.Proof.Start.Choice
import Graupel.Keygen.Whole.Proof.Start.Coin
import Graupel.Keygen.Whole.Proof.IdealRun.Keys
/-! # The way back: the coin, the draw of Γ and the true rows -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back
open Classical Finset Function Common Real
open Graupel.Keygen.Whole (Coin Public Made Halves Place Group Errors Ideal phi seeds rowsOf chosenBodies)
open Graupel.Keygen.Whole.Start (number number_val digit mean_noise)
open Graupel.Keygen.Checks (P')
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk Keygen.Whole.places Keygen.Whole.group indep

/-! ## The coin -/
/-- Each seed ρ comes from some coin. -/
theorem bytes_onto (ρ : Key) : ∃ ω : Coin, ω.bytes 10 = ρ := by
  let n : Fin (256 ^ 32) := finFunctionFinEquiv ρ
  let d := finFunctionFinEquiv.symm (⟨n, n.2.trans_le (by norm_num [P'])⟩ : Fin (P' ^ 10))
  let ω : Coin := fun k a => if l : 3 * k.val + a < 10 then ((d ⟨_, l⟩).val : ℕ) else 0
  have e : number digit ω = ⟨n, n.2.trans_le (by norm_num [P'])⟩ := by
    refine (Equiv.eq_symm_apply _).1 (funext fun j => Fin.ext ?_)
    have l : 3 * (j.val / 3) + j.val % 3 < 10 := by omega
    show (ω _ _).val = _
    simp only [ω, dif_pos l]
    exact (ZMod.val_natCast_of_lt (d _).2).trans (congrArg (fun i => (d i).val) (Fin.ext (Nat.div_add_mod ..)))
  refine ⟨ω, funext fun i => Fin.ext ?_⟩
  have := (number_val digit ω).symm.trans (congrArg Fin.val e)
  refine (congrArg (· / 256 ^ i.val % 256) this).trans ?_
  exact (finFunctionFinEquiv_symm_apply_val n i).symm.trans (congrArg (fun f : Key => (f i).val) (Equiv.symm_apply_apply ..))
theorem passes {test : Coin → Prop} (e : ∃ ω, test ω) {ω} (m : ω ∈ (given (unif Coin) test).support) : test ω :=
  let ⟨x, l⟩ := e; given_passes (event_ne_zero_iff.2 ⟨x, l, PMF.mem_support_uniformOfFintype x⟩) m
theorem publics_support {t : Table} (s : t.seed ∈ (seeds t.ρ).support) {P : Public} (m : P ∈ (publics t).support) :
    P.table.ρ = t.ρ ∧ P.table.seed = t.seed ∧ P.A = t.A ∧ P.halves = (t.halvesSk, t.halvesOk) := by
  obtain ⟨ω₀, m₀, e₀⟩ := (PMF.mem_support_map_iff ..).1 s
  obtain ⟨ω, m₁, l⟩ := (PMF.mem_support_bind_iff ..).1 m
  iterate 4 obtain ⟨_, -, l⟩ := (PMF.mem_support_bind_iff ..).1 l
  obtain rfl := (PMF.mem_support_pure_iff ..).1 l
  obtain ⟨a, b⟩ := passes (test := fun ω => ω.bytes 10 = t.ρ ∧ ω.bytes 12 = t.seed) ⟨ω₀, passes (bytes_onto _) m₀, e₀⟩ m₁
  exact ⟨a, b, rfl, rfl⟩

/-! ## The draw of Γ -/
theorem wide_entry (a : ℝ) : mean (gauss 2 a) (fun z => .ofReal (exp (3 / 32 * ((z : ℝ) - a) ^ 2))) ≤ .ofReal (exp 0.75) := by
  have pos := Common.Gauss.theta_pos' (s := 2) two_ne_zero a
  rw [Common.Gauss.mean_exp_eq (s' := 4) two_ne_zero (by norm_num) a a 0 _ fun x => by ring, exp_zero, one_mul]
  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ pos).2 ?_)
  have u := Proof.Gamma.theta_le (s := 4) (by norm_num) a
  have l := Proof.Gamma.theta_ge (s := 2) (by norm_num) a
  have x := quadratic_le_exp_of_nonneg (x := 0.75) (by norm_num)
  have r : 0 ≤ √(2 * π) := sqrt_nonneg _
  norm_num at u l x ⊢
  nlinarith
theorem wide_tail (a : Fin 128 → ℝ) :
    mean (each 128 fun k => gauss 2 (a k)) (fun z => ind (¬ ∑ k, ((z k : ℝ) - a k) ^ 2 ≤ 48 ^ 2)) ≤ .ofReal (2 ^ (-144 : ℝ)) := by
  refine (mean_ind_mono _ fun z _ e => (not_le.1 e).le).trans ((Common.Gauss.chernoff _ (fun z : Fin 128 → ℤ => ∑ k, ((z k : ℝ) - a k) ^ 2)
    (l := 3 / 32) (K := 128 * 0.75) (by norm_num) ?_).trans (ENNReal.ofReal_le_ofReal ?_))
  · have e (z : Fin 128 → ℤ) : ENNReal.ofReal (exp (3 / 32 * ∑ k, ((z k : ℝ) - a k) ^ 2)) =
        ∏ k, .ofReal (exp (3 / 32 * ((z k : ℝ) - a k) ^ 2)) := by
      rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (exp_pos _).le, ← exp_sum, mul_sum]
    simp only [e]
    rw [Common.Gauss.mean_each_prod _ fun k (z : ℤ) => .ofReal (exp (3 / 32 * ((z : ℝ) - a k) ^ 2))]
    refine (prod_le_pow_card _ _ _ fun k _ => wide_entry (a k)).trans (le_of_eq ?_)
    rw [card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul]; rfl
  · rw [rpow_def_of_pos two_pos, exp_le_exp]
    have := log_two_lt_d9
    norm_num; linarith
/-- A draw within 48 of its centre and a short move stay near the rounded centre. -/
theorem near_round {Γ d : Gamma} {a c : Fin 128 → ℝ} (hc : ∀ k, |c k| ≤ 1 / 2) (h : ∑ k, (Γ k - (a k + c k)) ^ 2 ≤ 48 ^ 2)
    (h' : ∑ k, d k ^ 2 ≤ 11650 ^ 2) : ∑ k, ((Γ + d) k - round (a k)) ^ 2 ≤ 11900 ^ 2 := by
  have c' : ∑ k, (c k + (a k - round (a k))) ^ 2 ≤ (12 : ℝ) ^ 2 := by
    refine (sum_le_card_nsmul _ _ ((1 : ℝ) ^ 2) fun k _ => ?_).trans (by norm_num)
    rw [← sq_abs]; gcongr
    exact (abs_add_le ..).trans (by linarith [hc k, abs_sub_round (a k)])
  have d' : ∑ k, (d k : ℝ) ^ 2 ≤ 11650 ^ 2 := by exact_mod_cast h'
  have := Keygen.Whole.Bridge.sq_add_le (by norm_num) (by norm_num) (Keygen.Whole.Bridge.sq_add_le (by norm_num) (by norm_num) h d') c'
  have e (k) : (Γ k - (a k + c k) + d k + (c k + (a k - round (a k))) : ℝ) = (((Γ + d) k - round (a k) : ℤ) : ℝ) := by
    rw [Pi.add_apply]; push_cast; ring
  simp only [e] at this
  exact_mod_cast this.trans (show _ ≤ (11900 : ℝ) ^ 2 by norm_num)

/-! ## The rows -/
theorem mean_rows (P : Public) (κ : Made) (c : IdealKeygen.Choice) (Γ) (G : Halves → ℝ≥0∞) :
    mean (trueRows κ P.halves c Γ) G = mean c.values fun w =>
      mean (indep fun g : Group => if g.Seed then pure 0 else partsOf (gauss 3.2)) fun e => G (phi κ.value P.table Γ w + Errors.rows e) := by
  refine (mean_bind ..).trans (congrArg _ (funext fun w => ?_))
  refine Eq.trans ?_ (mean_noise fun e => G (phi κ.value P.table Γ w + e)).symm
  refine (mean_bind ..).trans ((mean_map ..).trans (congrArg _ (funext fun e => (mean_bind ..).trans ((mean_map ..).trans
    (congrArg _ (funext fun e' => (mean_pure ..).trans (congrArg G ?_)))))))
  have move {R : Type} [CommRing R] (a e m : R) : -a + e + m = m - a + e := by ring
  rw [Keygen.Whole.Made.phi_made]
  exact Prod.ext (move ..) (move ..)
theorem rows_moved (P : Public) (κ : Made) (I : Ideal) (δ : Place → ℤ) : rowsOf P I.tuple (κ.value + δ) =
    chosenBodies P κ I + phi δ P.table 0 0 + I.prepared.rests.rows + phi 0 P.table I.prepared.move 0 := by
  have a := Keygen.Whole.Read.phi_add P.table κ.value δ I.tuple.gamma 0 I.tuple.e.seeds 0
  have b := Keygen.Whole.Bridge.rowsOf_tuple P κ I
  rw [add_zero, add_zero] at a
  rw [rowsOf] at b ⊢
  rw [a, add_right_comm, b]; abel
end Graupel.Adaptive.Keygen.Back
