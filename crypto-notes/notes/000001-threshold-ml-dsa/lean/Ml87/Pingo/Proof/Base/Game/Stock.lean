import Ml87.Glaze.Common.Regularity.Proof.Ring
import Ml87.Glaze.Common.Tools.LatticeSum
import Ml87.Glaze.Common.Tools.Product
import Ml87.Glaze.JointTest.Proof.Ends
import Ml87.Pingo.Proof.Base.Game.Ramp.Proper
-- A copy of `Pingo.Game.Stock`, cut to what is used here.
/-! A key of stock pieces: the parts of a team sum to the key, and one hidden piece carries the MLWE secret. -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Subgaussian Coin JointTest

/-- One of many independent draws may be made again. -/
theorem indep_update {ι α : Type} [Fintype ι] (p : ι → PMF α) (j : ι) :
    indep p = (indep p).bind fun x => (p j).map (update x j) := by
  have e (p : ι → PMF α) : indep p = pi p := PMF.ext (indep_apply p)
  have one (x : ι → α) : (p j).map (update x j) = pi fun k => if k = j then p j else PMF.pure (x k) := by
    ext z
    have a : ∏ k ∈ univ.erase j, (if k = j then p j else PMF.pure (x k)) (z k) = ∏ k ∈ univ.erase j, if z k = x k then 1 else 0 :=
      prod_congr rfl fun k hk => by rw [if_neg (ne_of_mem_erase hk), PMF.pure_apply]
    have b : z = update x j (z j) ↔ ∀ k ∈ univ.erase j, z k = x k := by simp [eq_update_iff]
    rw [pi_apply, ← mul_prod_erase _ _ (mem_univ j), if_pos rfl, a, prod_boole, PMF.map_apply]
    refine (tsum_eq_single (z j) fun a ha => if_neg fun h : z = update x j a => ha (by rw [h, update_self])).trans ?_
    simp only [b, mul_ite, mul_one, mul_zero]
  simp only [e, one]
  rw [← pi_bind (f := fun k a => if k = j then p j else PMF.pure a)]
  refine congrArg _ (funext fun k => ?_)
  split_ifs with h
  · rw [h, PMF.bind_const]
  · exact (PMF.bind_pure _).symm
/-- A sum of independent draws, beside a value that does not read draw `x`, is a fresh draw plus the sum of the others. -/
theorem planted {ι α β : Type} [Fintype ι] [AddCommMonoid α] (χ : PMF α) (x : ι) (seen : (ι → α) → β)
    (same : ∀ s b, seen (update s x b) = seen s) : (indep fun _ : ι => χ).map (fun s => (seen s, ∑ u, s u)) =
    PMF.map (fun d => (seen d.1, d.2)) (do
      let κ ← (update · x 0) <$> indep fun _ : ι => χ
      pure (κ, (← χ) + ∑ u, κ u)) := by
  have sum (s : ι → α) (b) : ∑ u, update s x b u = b + ∑ u ∈ univ \ {x}, s u := sum_update_of_mem (mem_univ x) _ _
  show _ = PMF.map _ (PMF.bind (PMF.map (update · x 0) (indep fun _ : ι => χ)) fun κ => χ.bind fun b => PMF.pure (κ, b + ∑ u, κ u))
  conv_lhs => rw [indep_update _ x]
  simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, PMF.pure_map, same, sum, zero_add]
  rfl

variable {N : ℕ} (K : Pieces N)
/-- The holders of a piece in a team split it evenly. -/
theorem sum_holders {R : Type} [CommRing R] (A : Finset (Fin N)) (v w : K.ι → R)
    (h : ∀ u, (#(A ∩ K.holders u) : R) * w u = 1) : ∑ i ∈ A, ∑ u with i ∈ K.holders u, v u * w u = ∑ u, v u := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul, mul_left_comm, h, mul_one]
theorem sum_pairs (s : K.ι → Pair) (A : Finset (Fin N)) (h : ∀ u, (A ∩ K.holders u).Nonempty) :
    ∑ i ∈ A, (K.part s i A).pair = real (∑ u, s u) := by
  have w (u) : (#(A ∩ K.holders u) : ℝ) * (#(A ∩ K.holders u) : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.2 (h u).card_ne_zero)
  refine Prod.ext (funext fun c => ?_) (funext fun c => ?_) <;>
    simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, real, Part.pair, parts, Pieces.part, div_eq_mul_inv, Int.cast_sum] <;>
    refine (sum_holders K A _ _ w).trans (sum_congr rfl fun u _ => congrArg _ ?_)
  · rw [Pieces.coeff, dif_pos (by simp only [Fin.coe_divNat]; omega)]
    exact congrArg _ (Fin.ext (by simp only [Fin.coe_divNat, Fin.coe_modNat]; omega))
  · rw [Pieces.coeff, dif_neg (by simp only [Fin.coe_divNat]; omega)]
    exact congrArg _ (Fin.ext (by simp only [Fin.coe_divNat, Fin.coe_modNat]; omega))
/-- A party outside the group `x` reads nothing of its piece. -/
theorem part_update (s : K.ι → Pair) {x : K.ι} {i : Fin N} (h : i ∉ K.holders x) (b : Pair) :
    K.part (update s x b) i = K.part s i := by
  have e (u) (hu : u ∈ univ.filter (i ∈ K.holders ·)) : update s x b u = s u :=
    update_of_ne (fun c : u = x => h (c ▸ (mem_filter.1 hu).2)) _ _
  have s₁ {R : Type} [AddCommMonoid R] (f : K.ι → Pair → R) :
      ∑ u with i ∈ K.holders u, f u (update s x b u) = ∑ u with i ∈ K.holders u, f u (s u) :=
    sum_congr rfl fun u hu => by rw [e u hu]
  funext A
  have s₂ : (K.part (update s x b) i A).rest = (K.part s i A).rest :=
    funext₂ fun p k => s₁ fun u y => (Pieces.coeff y p k : ℝ) / #(A ∩ K.holders u)
  have s₃ : (K.part (update s x b) i A).share = (K.part s i A).share :=
    funext fun c => s₁ fun u y => (y.1 c : Fq) * (#(A ∩ K.holders u) : Fq)⁻¹
  exact (congr (congr (congrArg Part.mk s₃) s₂) (congrArg K.shape s₂) :)

theorem sum_honest {ι α R : Type} [DecidableEq ι] [AddCommGroup R] (A C : Finset ι) (o : ι → α) (z : α) (f : α → R) {v : R}
    (h : ∑ i ∈ A, f (o i) = v) : ∑ i ∈ A \ C, f (o i) = v + -∑ i ∈ A ∩ C, f (if i ∈ C then o i else z) := by
  rw [← h, ← sum_inter_add_sum_sdiff A C, sum_congr rfl fun i hi => congrArg f (if_pos (mem_inter.1 hi).2)]
  abel

theorem decides_map {X Y : Type} (deal : PMF (X × Pair)) (f : X → Y) (D : Y → World.rom.Distinguisher (Vec 8 Fq)) :
    decides (deal.map fun d => (f d.1, d.2)) D = decides deal fun κ => D (f κ) := by
  unfold decides
  refine congrArg₂ (· - ·) (Proof.pr_same (Prog.Same.right _ fun a => ?_)) (Proof.pr_same (Prog.Same.right _ fun a => ?_))
  · exact Prog.Same.sample_map deal (fun d => (f d.1, d.2)) fun d => D d.1 a (image a.2 d.2)
  · exact Prog.Same.sample_map deal (fun d => (f d.1, d.2)) fun d => sample (Common.unif _) >>= D d.1 a

end Pingo.Game
