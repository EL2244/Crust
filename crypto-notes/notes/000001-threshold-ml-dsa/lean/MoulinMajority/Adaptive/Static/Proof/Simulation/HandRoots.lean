-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.HandRoots`.
import Moulin.Proof.First.Mean.Base
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Adaptive.Static.Proof.AlgZero
import MoulinMajority.Adaptive.Static.Proof.Packed.Base
import MoulinMajority.Adaptive.Static.Proof.ResharingField
open Moulin MoulinMajority.ResharingField MoulinMajority.Adaptive.ResharingField
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Hand
set_option exponentiation.threshold 700
open Classical Finset Moulin.Proof Common Polynomial
open Common (q unif)
open Common (mean)
open Moulin.Base (mean_mono mean_le mean_comm mean_flat_prod mean_flat_add')
open scoped ENNReal
attribute [local irreducible] fintypeP fintypeq
variable {G : Setup} {ι V : Type} [AddCommGroup V] [Module Twin V] {x : ι → ℕ} {s : Finset ι}

theorem curve_at_zero (f : ℕ) (c : ℕ → V) : curve f c 0 = c 0 := by
  rw [curve, sum_range_succ']; simp
theorem eval_basis_eq {K : Type} [_root_.Field K] {v : ι → K} (hv : Set.InjOn v s) {f : ℕ} (hf : #s = f + 1) {a : ι} (ha : a ∈ s)
    (e : K) : (Lagrange.basis s v a).eval e = ∑ k ∈ range (f + 1), e ^ k * (Lagrange.basis s v a).coeff k := by
  rw [eval_eq_sum_range' (n := f + 1) (by rw [Lagrange.natDegree_basis hv ha]; omega)]
  exact sum_congr rfl fun k _ => mul_comm ..
theorem through_eq_curve (hx : Set.InjOn x s) (h128 : ∀ a ∈ s, x a ≤ 128) {f : ℕ} (hf : #s = f + 1) (v : ι → V) (e : ℕ) :
    through x s v e = curve f (fun k => ∑ a ∈ s, coefW x s k a • v a) e := by
  have hw (a) (ha : a ∈ s) : weight x s a e = ∑ k ∈ range (f + 1), (e : Twin) ^ k * coefW x s k a := by
    refine Prod.ext ?_ ?_
    · rw [weight_fst, eval_basis_eq (injOn_P hx h128) hf ha, Prod.fst_sum]; rfl
    · rw [weight_snd, eval_basis_eq (injOn_q hx h128) hf ha, Prod.snd_sum]; rfl
  rw [through, curve, sum_congr rfl fun a ha => by rw [hw a ha, sum_smul], sum_comm]
  exact sum_congr rfl fun k _ => by rw [smul_sum]; exact sum_congr rfl fun a _ => mul_smul ..
theorem map_curve' {W : Type} [AddCommGroup W] [Module Twin W] (L : V →ₗ[Twin] W) (F : ℕ) (c : ℕ → V) (e : ℕ) :
    L (curve F c e) = curve F (fun k => L (c k)) e := by simp only [curve, map_sum, map_smul]
theorem curve_add_const (f : ℕ) (c : ℕ → V) (v : V) (e : ℕ) :
    curve f (fun k => c k + if k = 0 then v else 0) e = curve f c e + v := by
  simp only [curve, smul_add, sum_add_distrib]
  rw [sum_range_succ' (fun k => (e : Twin) ^ k • if k = 0 then v else 0)]; simp

def lowest (G : Setup) (s : Finset (Party G)) (f : ℕ) : Finset (Party G) := (((s \ G.corrupt).sort (· ≤ ·)).take (f + 1)).toFinset
theorem least_subset (s : Finset (Party G)) (f : ℕ) : lowest G s f ⊆ s \ G.corrupt := fun _ h =>
  (mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 h))
theorem card_least {s : Finset (Party G)} {f : ℕ} (h : f + 1 ≤ #(s \ G.corrupt)) : #(lowest G s f) = f + 1 := by
  rw [lowest, List.toFinset_card_of_nodup ((sort_nodup _ _).sublist (List.take_sublist ..)), List.length_take, length_sort]
  omega
theorem honest_old (hG : G.Ok) {t : Task G} (ht : t.Ok) : t.f + 1 ≤ #(t.parties \ G.corrupt) := by
  have := f_bounds hG ht; have := corrupt_le hG ht; have := card_sdiff_add_card_inter t.parties G.corrupt; omega
theorem honest_on (hG : G.Ok) {ρ : ℕ} (h : (G.members ρ).Nonempty) : G.f ρ + 1 ≤ #(G.members ρ \ G.corrupt) := by
  have := roster_bounds hG h; have := card_sdiff_add_card_inter (G.members ρ) G.corrupt; omega
theorem total_apply (s : Finset (Party G)) (f : ℕ) (v : Party G → OutputShares) (y : Output) :
    secretOf s f v y = through G.point (lowest G s f) (fun j => v j y) 0 := by
  simp only [secretOf, through, lowest, Finset.sum_apply, Pi.smul_apply]
theorem least_inj (hG : G.Ok) {t : Task G} (ht : t.Ok) : Set.InjOn G.point (lowest G t.parties t.f : Set (Party G)) :=
  (point_injOn hG t.committee).mono fun _ h => old_subset ht (mem_sdiff.1 (least_subset _ _ h)).1
theorem total_curve (hG : G.Ok) {t : Task G} (ht : t.Ok) {v : Party G → OutputShares} {y : Output} {c : ℕ → Vals}
    (h : ∀ j ∈ t.parties \ G.corrupt, v j y = curve t.f c (G.point j)) : secretOf t.parties t.f v y = c 0 := by
  rw [total_apply, ← curve_at_zero t.f c, ← through_curve (least_inj hG ht) (fun j _ => (point_le hG j).2)
    (card_least (honest_old hG ht)).ge c 0]
  exact sum_congr rfl fun j hj => congrArg _ (h j (least_subset _ _ hj))
theorem total_add_Z (hG : G.Ok) {t : Task G} (ht : t.Ok) {v v' : Party G → OutputShares} {y : Output} {e : Vals}
    (h : ∀ j ∈ t.parties \ G.corrupt, v' j y = v j y + vanishing t.committee j • e) : secretOf t.parties t.f v' y = secretOf t.parties t.f v y + e := by
  have hz := through_deg (least_inj hG ht) (fun j _ => (point_le hG j).2) (card_least (honest_old hG ht)).ge
    (zAt_deg hG t.committee) 0
  rw [total_apply, total_apply, through, through, sum_congr rfl fun j hj => by rw [h j (least_subset _ _ hj), smul_add],
    sum_add_distrib]
  congr 1
  rw [zAt_zero, through] at hz
  calc _ = (∑ j ∈ lowest G t.parties t.f, weight G.point (lowest G t.parties t.f) j 0 • zAt G t.committee (G.point j)) • e := by
        rw [sum_smul]; exact sum_congr rfl fun j _ => (smul_assoc ..).symm
    _ = e := by rw [hz, one_smul]

def RowsAt (x : ι → ℕ) (s : Finset ι) (f : ℕ) (m : ι → Vals) (key blind d : Vals) (r : KP × ResharingField.Kq) : Prop :=
  ∃ y, (∀ j ∈ s, ResharingField.fitSum (2944, 1280) r (m j) = curve f y (x j)) ∧
    ResharingField.wide (ResharingField.fitSum (2944, 1280) r (cat (2944, 1280) key blind) - y 0) = ResharingField.wide (ResharingField.fitSum (2944, 1280) r d)
def WholeAt (x : ι → ℕ) (s : Finset ι) (f : ℕ) (m : ι → Vals) (key d : Vals) : Prop :=
  ∃ c, c 0 = cut (2944, 1280) key ∧ ∀ j ∈ s, cut (2944, 1280) (m j + d) = curve f c (x j)
theorem error_of (hx : Set.InjOn x s) (h128 : ∀ a ∈ s, x a ≤ 128) {f : ℕ} (hf : f + 1 ≤ #s) {m : ι → Vals} {key d : Vals}
    (blind : Vals) (h : ¬ WholeAt x s f m key d) :
    ∃ e : Vals, cut (2944, 1280) e ≠ 0 ∧ ∀ r, RowsAt x s f m key blind d r → ResharingField.wide (ResharingField.fitSum (2944, 1280) r e) = 0 := by
  obtain ⟨K, hK, hc⟩ := exists_subset_card_eq hf
  have hxK : Set.InjOn x K := hx.mono hK
  have hK8 : ∀ a ∈ K, x a ≤ 128 := fun a ha => h128 a (hK ha)
  let c (k : ℕ) : Vals := ∑ a ∈ K, coefW x K k a • m a
  have rows (r y) (hy : ∀ j ∈ s, ResharingField.fitSum (2944, 1280) r (m j) = curve f y (x j)) (e : ℕ) :
      ResharingField.fitSum (2944, 1280) r (curve f c e) = curve f y e := by
    rw [← through_eq_curve hxK hK8 hc, ← through_curve hxK hK8 hc.ge y e, ← ResharingField.fitSumL_apply, through, through, map_sum]
    exact sum_congr rfl fun a ha => by rw [map_smul, ResharingField.fitSumL_apply, hy a (hK ha)]
  by_cases on : ∀ j ∈ s, cut (2944, 1280) (m j) = cut (2944, 1280) (curve f c (x j))
  · refine ⟨cat (2944, 1280) key blind - c 0 - d, fun he => h ⟨fun k => cut (2944, 1280) (c k) +
      if k = 0 then cut (2944, 1280) d else 0, ?_, fun j hj => ?_⟩, fun r ⟨y, hy, ht⟩ => ?_⟩
    · rw [← cutL_apply, map_sub, map_sub, cutL_apply, cutL_apply, cutL_apply, cut_cat, sub_sub, sub_eq_zero] at he
      simpa using he.symm
    · rw [curve_add_const, ← cutL_apply, map_add, cutL_apply, cutL_apply, on j hj, ← cutL_apply, map_curve']; rfl
    · have h0 := rows r y hy 0
      rw [curve_at_zero, curve_at_zero] at h0
      rw [← ResharingField.fitSumL_apply, map_sub, map_sub, ResharingField.fitSumL_apply, ResharingField.fitSumL_apply, ResharingField.fitSumL_apply, h0, ResharingField.wide_sub, ht, sub_self]
  · push Not at on
    obtain ⟨j, hj, ne⟩ := on
    refine ⟨m j - curve f c (x j), fun he => ne ?_, fun r ⟨y, hy, _⟩ => ?_⟩
    · rwa [← cutL_apply, map_sub, sub_eq_zero] at he
    · rw [← ResharingField.fitSumL_apply, map_sub, ResharingField.fitSumL_apply, ResharingField.fitSumL_apply, hy j hj, rows r y hy, sub_self, ResharingField.wide_zero]
theorem figure_le : ((2944 : ℕ) : ℝ≥0∞) / (Moulin.P : ℝ≥0∞) ^ 16 ≤ 1 / 2 ^ 690 ∧ ((1280 : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) ^ 32 ≤ 1 / 2 ^ 690 := by
  have key (n d : ℕ) (hd : d ≠ 0) (h : n * 2 ^ 690 ≤ d) : (n : ℝ≥0∞) / (d : ℝ≥0∞) ≤ 1 / 2 ^ 690 := by
    rw [ENNReal.div_le_iff (Nat.cast_ne_zero.2 hd) (ENNReal.natCast_ne_top d), one_div, mul_comm, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by simp))]
    exact_mod_cast h
  constructor
  · rw [← Nat.cast_pow]; exact key _ _ (by norm_num) (by norm_num)
  · rw [← Nat.cast_pow]; exact key _ _ (by norm_num [q]) (by norm_num [q])
theorem roots_rare {e : Vals} (he : cut (2944, 1280) e ≠ 0) (r₀ : KP × ResharingField.Kq) :
    avg (unif (KP × ResharingField.Kq)) (fun r => if ResharingField.wide (ResharingField.fitSum (2944, 1280) (r₀ + r) e) = 0 then 1 else 0) ≤ 1 / 2 ^ 690 := by
  have split : (∃ k < 2944, (e k).1 ≠ 0) ∨ ∃ k < 1280, (e k).2 ≠ 0 := by
    by_contra hn
    push Not at hn
    refine he (funext fun k => Prod.ext ?_ ?_)
    · show (if k < 2944 then _ else _) = (0 : Fp); split_ifs with h; exacts [hn.1 k h, rfl]
    · show (if k < 1280 then _ else _) = (0 : Fq); split_ifs with h; exacts [hn.2 k h, rfl]
  refine (mean_flat_add' r₀ fun r => if ResharingField.wide (ResharingField.fitSum (2944, 1280) r e) = 0 then 1 else 0).trans_le ?_
  rw [mean_flat_prod]
  rcases split with h | h
  · rw [mean_comm]
    refine mean_le _ fun b _ => le_trans (mean_mono _ fun a _ => ?_)
      ((mean_coinP (ResharingField.fitSum_roots4 (2944, 1280) b e (.inl h))).trans figure_le.1)
    split_ifs with h1 h2
    exacts [le_rfl, absurd (mem_filter.2 ⟨mem_univ _, by rw [h1]; rfl⟩) h2, zero_le, le_rfl]
  · refine mean_le _ fun a _ => le_trans (mean_mono _ fun b _ => ?_)
      ((mean_coinq (ResharingField.fitSum_roots8 (2944, 1280) a e (.inl h))).trans figure_le.2)
    split_ifs with h1 h2
    exacts [le_rfl, absurd (mem_filter.2 ⟨mem_univ _, by rw [h1]; rfl⟩) h2, zero_le, le_rfl]
theorem rows_rare (hx : Set.InjOn x s) (h128 : ∀ a ∈ s, x a ≤ 128) {f : ℕ} (hf : f + 1 ≤ #s) (m : ι → Vals) (key blind d : Vals)
    (r₀ : KP × ResharingField.Kq) : avg (unif (KP × ResharingField.Kq))
      (fun r => if RowsAt x s f m key blind d (r₀ + r) ∧ ¬ WholeAt x s f m key d then 1 else 0) ≤ 1 / 2 ^ 690 := by
  by_cases h : WholeAt x s f m key d
  · exact mean_le _ fun r _ => by rw [if_neg fun y => y.2 h]; exact zero_le
  obtain ⟨e, he, root⟩ := error_of hx h128 hf blind h
  refine le_trans (mean_mono _ fun r _ => ?_) (roots_rare he r₀)
  split_ifs with h1 h2
  exacts [le_rfl, absurd (root _ h1.1) h2, zero_le, le_rfl]
end MoulinMajority.Adaptive.Hand
