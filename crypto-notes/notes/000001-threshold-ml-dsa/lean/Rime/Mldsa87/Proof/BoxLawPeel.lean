import Rime.Mldsa87.Proof.BoxLawNear
import Rime.Mldsa87.Proof.BoxLawReject
open Rime.Core Rime.Mldsa87.Constants
noncomputable section
namespace Rime
namespace Mldsa87
namespace Box
namespace Law
open Classical Finset Function Shared.Games Common
open Rime.Core (xp xp_mono xp_zero xp_add each_bind each_pmf_map each_succ mem_support_each moment_bind_le moment_each_xp)
open Rime.Mldsa87.Constants (wide onCoset centre gaussAt conv)
open Rime.Constants (coin)
open scoped ENNReal
variable {ρ : Row} {A : Mat} {b : ℝ} {h : ℕ} {c : Challenge}
theorem centre_sum {ι : Type} (s : Finset ι) (D : ℕ) (c : Challenge) (N : ι → Pair) : ∑ i ∈ s, centre D c (N i) = centre D c (∑ i ∈ s, N i) := by
  induction s using Finset.induction_on with
  | empty => ext i <;> simp [centre, scale, ringMul]
  | insert a s e ih =>
    rw [sum_insert e, sum_insert e, ih]
    ext i <;> simp only [centre, Prod.fst_add, Prod.snd_add, scale_add, Pi.add_apply, Int.cast_add] <;> ring
theorem one_le_conv : 1 ≤ Constants.conv := Real.one_le_exp (by positivity)
theorem under_free (F : Claims) (hρ : ρ.Fine) : ∀ k : ℕ, Under (.ofReal Constants.conv ^ k) ((each (k + 1) fun _ => free ρ).map fun g => ∑ r, g r)
    (gaussAt √((k + 1 : ℕ) * ρ.vx1) √((k + 1 : ℕ) * ρ.vx2) 0)
  | 0 => by
    have : ((each 1 fun _ => free ρ).map fun g => ∑ r, g r) = free ρ := pmf_ext fun G => by
      simp [Core.each_succ, each]
    rw [this, pow_zero]; simp only [zero_add, Nat.cast_one, one_mul]; exact Under.refl (free ρ)
  | k + 1 => by
    have v₁ : (72 : ℝ) ≤ ρ.vx1 := by exact_mod_cast hρ.2.2.2.1.2.2.2.2.1
    have v₂ : (72 : ℝ) ≤ ρ.vx2 := by exact_mod_cast hρ.2.2.2.1.2.2.2.2.2
    have k1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
    have e : ((each (k + 2) fun _ => free ρ).map fun g => ∑ r, g r) =
        (free ρ).bind fun x => ((each (k + 1) fun _ => free ρ).map fun g => ∑ r, g r).map (x + ·) := pmf_ext fun G => by
      rw [Core.each_succ]; simp only [mean_map, mean_bind, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have u := Under.of (F.2.2.2.2.2.2.1 ρ.vx1 ρ.vx2 ((k + 1 : ℕ) * ρ.vx1) ((k + 1 : ℕ) * ρ.vx2) 0 0 v₁ v₂
      (by nlinarith) (by nlinarith))
    rw [e, show ((k + 1 + 1 : ℕ) : ℝ) * ρ.vx1 = ρ.vx1 + (k + 1 : ℕ) * ρ.vx1 by push_cast; ring,
      show ((k + 1 + 1 : ℕ) : ℝ) * ρ.vx2 = ρ.vx2 + (k + 1 : ℕ) * ρ.vx2 by push_cast; ring]
    rw [add_zero] at u
    exact (((Under.refl _).bind fun x => (under_free F hρ k).map (x + ·)).trans u).mono (by rw [one_mul, pow_succ])
theorem given_unif_mem {α : Type} [Fintype α] [Nonempty α] {Y : α → Prop} (hY : ∃ v, Y v) {x} (hx : x ∈ (given (unif α) Y).support) :
    Y x := by
  rw [given_unif hY, PMF.mem_support_uniformOfFinset_iff] at hx; exact (mem_filter.1 hx).2
variable {N : Fin h → Pair} {Y : Fin h → Vec 8 Fq → Prop} {i : Fin h} {w : Fin h → Vec 8 Fq}
theorem images_sum (hY : ∃ v, Y i v) (hw : ∀ r ≠ i, Y r = (· = w r)) :
    ((each h fun r => given (unif _) (Y r)).map fun v => ∑ r, v r) = given (unif _) fun v => Y i (v - ∑ r ∈ univ \ {i}, w r) := by
  have hY' : ∃ v, Y i (v - ∑ r ∈ univ \ {i}, w r) := hY.elim fun v u => ⟨v + _, by rwa [add_sub_cancel_right]⟩
  have e : ((each h fun r => given (unif _) (Y r)).map fun v => ∑ r, v r) = (given (unif _) (Y i)).map (· + ∑ r ∈ univ \ {i}, w r) :=
    pmf_ext fun G => by
      rw [mean_map, mean_each_update _ i, mean_map]
      refine mean_congr _ fun x _ => (mean_congr _ fun v hv => congrArg G ?_).trans (mean_const ..)
      rw [sum_update_of_mem (mem_univ i)]
      refine congrArg _ (sum_congr rfl fun r hr => ?_)
      have k : r ≠ i := by simpa using hr
      have := mem_support_each hv r
      rw [hw r k] at this
      exact given_unif_mem (Y := (· = w r)) ⟨_, rfl⟩ this
  rw [e, given_unif hY, given_unif hY']
  ext v
  have := Constants.map_equiv_apply (Equiv.addRight (∑ r ∈ univ \ {i}, w r)) (PMF.uniformOfFinset (univ.filter (Y i))
    (filter_some hY)) v
  refine this.trans ?_
  rw [PMF.uniformOfFinset_apply, PMF.uniformOfFinset_apply, card_bijective (s := univ.filter fun v => Y i (v - ∑ r ∈ univ \ {i}, w r))
    (t := univ.filter (Y i)) _ (Equiv.subRight (∑ r ∈ univ \ {i}, w r)).bijective fun x => by simp]
  simp only [mem_filter, mem_univ, true_and, Equiv.addRight_symm_apply, sub_eq_add_neg]
theorem under_sum (F : Claims) (hρ : ρ.Fine) (hA : Both ρ A) (hY : ∃ v, Y i v) (hw : ∀ r ≠ i, Y r = (· = w r)) :
    Under (.ofReal (Box.near * Constants.conv) ^ (h + 2)) (sumR ρ .ideal A c N Y) (sumR ρ .peeled A c N Y) := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by have := i.pos; omega⟩
  have v := V_ge hρ; have wd := widths hρ
  have v₁ : (72 : ℝ) ≤ ρ.vx1 := by exact_mod_cast hρ.2.2.2.1.2.2.2.2.1
  have v₂ : (72 : ℝ) ≤ ρ.vx2 := by exact_mod_cast hρ.2.2.2.1.2.2.2.2.2
  have k1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
  let u₁ : ℝ := (k + 1 : ℕ) * ((1 : ℕ) * (32 * ρ.V)); let u₂ : ℝ := (k + 1 : ℕ) * ((1 : ℕ) * ρ.V)
  have a₁ : 32 * (ρ.V : ℝ) ≤ u₁ := by simp only [u₁, Nat.cast_one]; nlinarith
  have a₂ : (ρ.V : ℝ) ≤ u₂ := by simp only [u₂, Nat.cast_one]; nlinarith
  let M := ∑ r, centre ρ.L c (N r)
  let K (w : Vec 8 Fq) (g : Pair) := (onCoset A (gaussAt √u₁ √u₂ M) (w - image A g)).map (· + g)
  have s₁ : Under (1 * .ofReal Box.near ^ (k + 1)) (sumR ρ .ideal A c N Y)
      ((each (k + 1) fun r => ahead ρ (Y r)).bind fun z => K (∑ r, (z r).1) (∑ r, (z r).2)) := by
    rw [sumR, if_pos rfl, members (l := .ideal) Y nofun, PMF.map_bind]
    refine (Under.refl _).bind fun z => ?_
    have := Under.map (Under.of (at_good F.2.2.2.2.2.2.2.2.1 hρ hA ((1 : ℕ) * (32 * ρ.V)) ((1 : ℕ) * ρ.V) (by push_cast; linarith)
      (by push_cast; linarith) (k + 1) (Nat.succ_pos k) (fun r => centre ρ.L c (N r)) fun r => (z r).1 - image A (z r).2))
      (· + ∑ r, (z r).2)
    rw [sum_sub_distrib, ← Lemmas.OneRound.Lat.image_sum, PMF.map_comp] at this
    rw [PMF.map_comp]; simp only [comp_def, sum_add_distrib] at this ⊢; exact this
  have s₂ : ((each (k + 1) fun r => ahead ρ (Y r)).bind fun z => K (∑ r, (z r).1) (∑ r, (z r).2)) =
      (given (unif _) fun v => Y i (v - ∑ r ∈ univ \ {i}, w r)).bind fun v =>
        ((each (k + 1) fun _ => free ρ).map fun g => ∑ r, g r).bind (K v) := by
    rw [← images_sum hY hw]; simp only [ahead, each_bind, each_pmf_map, PMF.bind_bind, PMF.bind_map, comp_def]
  have hY' : ∃ v, Y i (v - ∑ r ∈ univ \ {i}, w r) := hY.elim fun v u => ⟨v + _, by rwa [add_sub_cancel_right]⟩
  have s₃ (v) : Under (.ofReal Constants.conv ^ k * 1 * (.ofReal Box.near * .ofReal Constants.conv ^ 2))
      (((each (k + 1) fun _ => free ρ).map fun g => ∑ r, g r).bind (K v)) (onCoset A (sumLaw ρ (k + 1) c (∑ r, N r)) v) := by
    refine ((under_free F hρ k).bind fun _ => Under.refl _).trans ?_
    have := Under.of (at_good F.2.2.2.2.2.2.2.1 hρ hA u₁ u₂ ((k + 1 : ℕ) * ρ.vx1) ((k + 1 : ℕ) * ρ.vx2) M 0 v (by linarith) (by linarith)
      (by linarith) (by linarith) (by nlinarith) (by nlinarith))
    rw [add_zero, show u₁ + (k + 1 : ℕ) * ρ.vx1 = (k + 1 : ℕ) * (32 * ρ.V + ρ.vx1) by simp only [u₁]; push_cast; ring,
      show u₂ + (k + 1 : ℕ) * ρ.vx2 = (k + 1 : ℕ) * (ρ.V + ρ.vx2) by simp only [u₂]; push_cast; ring] at this
    rw [sumLaw, ← centre_sum]; exact this
  have s₄ : Under (.ofReal Box.near) ((given (unif _) fun v => Y i (v - ∑ r ∈ univ \ {i}, w r)).bind
      (onCoset A (sumLaw ρ (k + 1) c (∑ r, N r)))) (sumR ρ .peeled A c N Y) := by
    have := Under.back (at_good F.2.2.2.2.1 hρ hA ((k + 1 : ℕ) * (32 * ρ.V + ρ.vx1)) ((k + 1 : ℕ) * (ρ.V + ρ.vx2)) (centre ρ.L c (∑ r, N r))
      (by nlinarith) (by nlinarith) _ (filter_some hY'))
    rw [given_unif hY', sumR, if_neg nofun]
    refine (congrArg (fun E => Under _ _ (given _ E)) (funext fun y => propext ?_)).mp this
    rw [mem_filter, and_iff_right (mem_univ _)]
    refine ⟨fun u => ⟨update w i (image A y - ∑ r ∈ univ \ {i}, w r), fun r => ?_, ?_⟩, fun ⟨t, p, e⟩ => ?_⟩
    · by_cases e : r = i
      · subst e; rwa [update_self]
      · rw [update_of_ne e, hw r e]
    · rw [sum_update_of_mem (mem_univ i), sub_add_cancel]
    · rw [e, ← update_eq_self i t, sum_update_of_mem (mem_univ i), sum_congr rfl fun r hr => (show t r = w r by
        have := p r; rwa [hw r (by simpa using hr)] at this), add_sub_cancel_right]; exact p i
  refine ((s₁.trans (s₂ ▸ (Under.refl _).bind s₃)).trans s₄).mono ?_
  have c1 : 1 ≤ ENNReal.ofReal Constants.conv := ENNReal.one_le_ofReal.2 one_le_conv
  rw [ENNReal.ofReal_mul (zero_le_one.trans near_facts.1), mul_pow]
  calc _ = ENNReal.ofReal Box.near ^ (k + 1 + 2) * (ENNReal.ofReal Constants.conv ^ (k + 2) * 1) := by ring
    _ ≤ _ := by rw [show k + 1 + 2 = k + 2 + 1 from rfl, pow_succ (ENNReal.ofReal Constants.conv) (k + 2)]; gcongr
theorem charges_peel (F : Claims) (hρ : ρ.Fine) (z : ℕ) (hb : 1 < b) : let g := b * Real.log (1 + 2 ^ (-120 : ℤ))
    Charges ρ z .ideal .peeled b 0 g (ρ.honest z * g + (ρ.honest z + 2 : ℕ) * (b * Real.log (Box.near * Constants.conv))) := by
  intro g
  have e : 1 ≤ Box.near * Constants.conv := one_le_mul_of_one_le_of_one_le near_facts.1 one_le_conv
  have e' : (1 : ℝ) ≤ 1 + 2 ^ (-120 : ℤ) := le_add_of_nonneg_right (by positivity)
  have p := mul_nonneg (by linarith : 0 ≤ b) (Real.log_nonneg e)
  have p' : 0 ≤ g := mul_nonneg (by linarith : 0 ≤ b) (Real.log_nonneg e')
  have fl : Hop.moment b (coin (1 / ρ.M)) (coin ρ.rate) 1 ≤ xp g := Under.moment hb e' (Under.of (F.1 ρ hρ 2 le_rfl).grid.2.2)
  refine ⟨hb, ⟨le_rfl, p', le_add_of_nonneg_right (by positivity)⟩, fun A _ => (Core.moment_one hb _).trans xp_zero.ge,
    fun _ _ _ _ _ _ _ _ => fl, fun A c H N Y i hA _ _ l _ hi hY hw => plan_of_rank hb ?_⟩
  obtain ⟨r, rfl⟩ := seat_onto hi
  choose! w hw using hw
  have u := under_sum (c := c) (N := fun r => N (seat H r)) (Y := fun r => Y (seat H r)) (w := fun r => w (seat H r)) F hρ hA hY
    fun s k => hw _ (seat_mem H s) ((seat_inj H).ne k)
  rw [planR, planR, if_neg nofun, if_neg nofun, xp_add]
  refine moment_bind_le hb ((moment_each_xp hb fun _ => fl).trans (xp_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast l) p')))
    fun f => ?_
  split_ifs
  · exact (Hop.Moment.moment_map hb _ _ _ 1).trans (pow_moment hb e (by omega) u)
  · exact (Core.moment_one hb _).trans (one_le_xp (by positivity))
end Law
theorem peels (G : Given) : Peels := fun ρ W C' _ _ _ O B h _ _ _ => by
  refine Law.le_of_orders fun b hb => (Law.compare C' O G.tools (Law.charges_peel G.fig h _ hb) B).trans (le_of_eq ?_)
  have e : 0 < near * conv := mul_pos (one_pos.trans_le Law.near_facts.1) (Real.exp_pos _)
  have e' : (0 : ℝ) < 1 + 2 ^ (-120 : ℤ) := by positivity
  congr 1
  rw [peel, ← Real.exp_log (pow_pos (mul_pos (pow_pos e _) (pow_pos e' _)) _), Real.log_pow,
    Real.log_mul (pow_pos e _).ne' (pow_pos e' _).ne', Real.log_pow, Real.log_pow]
  congr 1; push_cast; field_simp; ring
end Box
end Mldsa87
end Rime
