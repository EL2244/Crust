import Quantum.Proof.RationalAct
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # The proof of Rational

The first vector is made by an operation from a basis vector, so that it is approximated with the other operations. -/
noncomputable section
namespace Quantum.Rat
open Classical Matrix Finset Common Approx
open scoped ENNReal
variable {I Q α β σ : Type} {R : Q → Type} {S : Regs}

theorem exists_nearby [Nonempty α] {κ : ℝ} (hκ : 0 < κ) (t : Tree S Q R α) :
    ∀ l η : ℝ, 1 / 2 < l * κ → 0 < η → ∃ t', Nearby κ l η t t' := by
  induction t with
  | ret a =>
    refine fun l η hl hη => ⟨.ret a, fun _ _ _ _ _ _ => trivial, fun _ _ => .ret a, fun _ σ host s ψ ψ' => ?_⟩
    have l0 : 0 < l := by
      by_contra c; nlinarith [not_lt.1 c]
    refine (dist_ret host a ψ ψ' s).trans (ENNReal.ofReal_le_ofReal ((abs_mass_sub ψ ψ' l0 hl.le).trans ?_))
    exact le_add_of_nonneg_right (mul_nonneg hη.le (mass_nonneg _))
  | draw p k ih =>
    intro l η hl hη
    have l0 : 0 < l := by
      by_contra c; nlinarith [not_lt.1 c]
    obtain ⟨N, φ, hφ, near⟩ := exists_coin_support p (η := .ofReal (η / 2)) (by simpa using hη)
    choose k' hk using fun b => ih b l (η / 2) hl (half_pos hη)
    refine ⟨.draw ((unif (Fin (N + 1))).map φ) k', fun o ok q d n c b hb => ?_, fun ψ hψ => .draw φ fun i => (hk _).2.1 ψ hψ,
      fun g σ host s ψ ψ' => ?_⟩
    · rw [PMF.support_map] at hb
      obtain ⟨i, -, rfl⟩ := hb
      exact (hk _).1 _ _ _ _ _ (c _ (hφ i))
    · rw [weighed_draw, weighed_draw]
      refine (dist_mix p _ _ _ (fun b hb => (hk b).2.2 (g b hb) σ host s ψ ψ') fun b => (tsum_weighed ..).le).trans ?_
      refine (add_le_add le_rfl (mul_le_mul_left near _)).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (half_pos hη).le, ← ENNReal.ofReal_add (bound_nonneg hκ.le l0.le (half_pos hη).le _ _)
        (mul_nonneg (half_pos hη).le (mass_nonneg _))]
      unfold bound; congr 1; ring
  | ask x k ih =>
    intro l η hl hη
    choose k' hk using fun r => ih r l η hl hη
    refine ⟨.ask x k', fun o ok q d n c => ⟨c.1, fun r => (hk r).1 _ _ _ _ _ (c.2 r)⟩,
      fun ψ hψ => .ask x fun r => (hk r).2.1 ψ hψ, fun g σ host s ψ ψ' => ?_⟩
    rw [weighed_ask, weighed_ask]
    simpa only [far_self, zero_mul, add_zero] using dist_mix (host x s) (host x s) _ _
      (fun r _ => (hk r.1).2.2 (g r.1) σ host r.2 ψ ψ') fun r => (tsum_weighed ..).le
  | act m op k ih => exact fun l η hl hη => nearby_act hκ hl hη op k ih
  | layer c f k ih =>
    intro l η hl hη
    by_cases h : ∀ x, NoDraw (f x)
    swap
    · exact ⟨_, nearby_stop (Classical.arbitrary α) fun g => h g.1⟩
    obtain ⟨k', hk⟩ := ih l η hl hη
    refine ⟨.layer c f k', fun o ok q d n a => ⟨a.1, a.2.1, a.2.2.1, hk.1 _ _ _ _ _ a.2.2.2⟩,
      fun ψ hψ => Played.bind (noDraw_every h) fun v => hk.2.1 _ fun z => hψ _, fun g σ host s ψ ψ' => ?_⟩
    rw [weighed_layer, weighed_layer]
    simpa only [far_self, zero_mul, add_zero] using dist_mix (lawWith host (every f) s) (lawWith host (every f) s) _ _
      (δ := .ofReal (bound κ l η ψ ψ')) (M := .ofReal (mass ψ'))
      (fun r _ => (hk.2.2 g.2 σ host r.2 _ _).trans (le_of_eq (by
        unfold bound
        rw [show shift c r.1 ψ - shift c r.1 ψ' = shift c r.1 (ψ - ψ') from rfl, mass_shift, mass_shift, mass_shift])))
      fun r => by rw [tsum_weighed, mass_shift]
/-- The basis vector at z. -/
def basis (z : S.Basis) : S.Basis → ℂ := Pi.single z 1
theorem mass_basis (z : S.Basis) : mass (basis z) = 1 := by
  unfold mass basis
  rw [sum_eq_single z (fun y _ h => by simp [h]) (by simp)]; simp
theorem ratVec_basis (z : S.Basis) : RatVec (basis z) := fun y => by
  by_cases h : y = z <;> simp [basis, IsRat, h]
/-- The operation that makes ψ of the basis vector at z. Its second outcome takes up the other basis vectors. -/
theorem exists_prepare {ψ : S.Basis → ℂ} (h : mass ψ = 1) (z : S.Basis) : ∃ op : Fin 2 → Matrix S.Basis S.Basis ℂ,
    ∑ o, (op o)ᴴ * op o = 1 ∧ op 0 *ᵥ basis z = ψ ∧ mass (op 1 *ᵥ basis z) = 0 := by
  let M : Matrix S.Basis S.Basis ℂ := Matrix.of fun i j => if j = z then ψ i else 0
  have e (x : S.Basis → ℂ) : M *ᵥ x = x z • ψ := by
    funext i
    simp [M, Matrix.mulVec, dotProduct, mul_comm]
  obtain ⟨B, hB⟩ := exists_rest (fun _ : Unit => M) fun x => by
    have : mass (x z • ψ) = ‖x z‖ ^ 2 * mass ψ := by simp only [mass, mul_sum, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    rw [Fintype.sum_unique, e, this, h, mul_one]
    exact single_le_sum (f := fun y => ‖x y‖ ^ 2) (fun y _ => by positivity) (mem_univ z)
  have keep : ∑ o, ((![M, B] : Fin 2 → _) o)ᴴ * (![M, B] : Fin 2 → _) o = 1 := by
    rw [Fin.sum_univ_two]; simpa using hB
  have one : M *ᵥ basis z = ψ := by rw [e]; simp [basis]
  refine ⟨![M, B], keep, one, ?_⟩
  have := sum_mass keep (basis z)
  rw [Fin.sum_univ_two, mass_basis] at this
  simp only [cons_val_zero, one, h] at this
  linarith
end Quantum.Rat

namespace Quantum
open Classical Matrix Finset Common Approx _root_.Quantum.Rat
theorem rational : Rational := by
  intro I Q α R _ A η hη hA
  obtain ⟨z⟩ : Nonempty A.S.Basis := by
    by_contra c
    rw [not_nonempty_iff] at c
    simp [mass] at hA
  obtain ⟨op, keep, first, second⟩ := exists_prepare hA z
  let T (i : I) : Tree A.S Q R α := .act 1 op ![A.tree i, .ret (Classical.arbitrary α)]
  have hκ : 0 < η / 4 := by positivity
  choose tree near using fun i => exists_nearby hκ (T i) (4 / η) (η / 2) (by field_simp; norm_num) (half_pos hη)
  choose c hc using fun i => (near i).2.1 _ (ratVec_basis z)
  refine ⟨basis z, tree, c, mass_basis z, hc, fun i o ok q d h a => (near i).1 _ _ _ _ _ ⟨keep, fun j => ?_⟩,
    fun i o ok q d h a n σ host t E => ?_⟩
  · fin_cases j
    · exact a
    · trivial
  · have g : Good (T i) := ⟨keep, fun j => by
      fin_cases j
      · exact good_of_caps a n
      · trivial⟩
    have key := (near i).2.2 g σ host t (basis z) (basis z)
    have left : weighed host (T i) (basis z) t = lawWith host (A.shadow i) t := by
      rw [weighed_act host keep]
      funext y
      simp [Fin.sum_univ_two, weighed, first, second, hA, Attacker.shadow]
    have right : weighed host (tree i) (basis z) t = lawWith host (ofCoins (c i)) t := by
      funext y
      rw [weighed, mass_basis, ENNReal.ofReal_one, one_mul, (hc i).lawWith_eq]
    rw [left, right] at key
    refine event_le _ _ E hη.le (key.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
    unfold bound
    rw [sub_self, mass_basis, show mass (0 : A.S.Basis → ℂ) = 0 by simp [mass]]
    ring
end Quantum
