import Aggregate.Flat.Proof.Digest.RingSum
open Aggregate.Iop.Inner.FrontProof

/-! # The true claims of the rounds on the digest -/

set_option linter.unusedSectionVars false

noncomputable section
namespace Aggregate.Flat.DigestRing
open Classical Finset Polynomial Aggregate.Circuit Aggregate.Iop Aggregate.Iop.Inner Aggregate.Iop.Inner.FrontProof
open Aggregate.Circuit.Compact (W)

variable {G : Type} [Field G] {n : ℕ} {T T' : ℕ → ℕ → ℕ → G}

theorem deg_ys (yu yg) : Deg 1 fun y => ext3 n T y yu yg :=
  Deg.sum _ fun j _ => Deg.sum _ fun _ _ => Deg.sum _ fun _ _ => (((Deg.eqZ n j).mul_const _).mul_const _).mul_const _
theorem deg_yu (ys yg) : Deg 1 fun y => ext3 n T ys y yg :=
  Deg.sum _ fun _ _ => Deg.sum _ fun u _ => Deg.sum _ fun _ _ => (((Deg.eqZ 8 u).const_mul _).mul_const _).mul_const _
theorem deg_yg (ys yu) : Deg 1 fun y => ext3 n T ys yu y :=
  Deg.sum _ fun _ _ => Deg.sum _ fun _ _ => Deg.sum _ fun g _ => ((Deg.eqZ 4 g).const_mul _).mul_const _
theorem ext3_mix {j u g : ℕ} (hj : j < 2 ^ n) (hu : u < 2 ^ 8) (hg : g < 2 ^ 4) :
    ext3 n T (FrontProof.mix n j 0) (FrontProof.mix 8 u 0) (FrontProof.mix 4 g 0) = T j u g := by
  simp only [ext3, mul_assoc, ← mul_sum]
  rw [sum_eqZ_mix hj, show 256 = 2 ^ 8 from rfl, sum_eqZ_mix hu, show 16 = 2 ^ 4 from rfl, sum_eqZ_mix hg]

/-- The true claims before the rounds on digits, before those on coefficients, and before those on slots. -/
def onDigits (n : ℕ) (T T' : ℕ → ℕ → ℕ → G) (ys yu : ℕ → G) : G := cube (fun y => ext3 n T ys yu y * ext3 n T' ys yu y) 4 0
@[inherit_doc onDigits]
def onPlaces (n : ℕ) (T T' : ℕ → ℕ → ℕ → G) (ys : ℕ → G) : G := cube (onDigits n T T' ys) 8 0
theorem deg_onDigits (ys) : Deg 2 (onDigits n T T' ys) := by
  unfold onDigits cube
  exact Deg.sum _ fun _ _ => (deg_yu _ _).mul (deg_yu _ _)
theorem deg_onPlaces : Deg 2 (onPlaces n T T') := by
  unfold onPlaces onDigits cube
  exact Deg.sum _ fun _ _ => Deg.sum _ fun _ _ => (deg_ys _ _).mul (deg_ys _ _)
theorem cube_onPlaces : cube (onPlaces n T T') n 0 =
    ∑ j ∈ range (2 ^ n), ∑ u ∈ range 256, ∑ g ∈ range 16, T j u g * T' j u g := by
  unfold onPlaces onDigits cube
  refine sum_congr rfl fun j hj => sum_congr rfl fun u hu => sum_congr rfl fun g hg => ?_
  beta_reduce
  rw [ext3_mix (mem_range.1 hj) (mem_range.1 hu) (mem_range.1 hg), ext3_mix (mem_range.1 hj) (mem_range.1 hu) (mem_range.1 hg)]

theorem rotate (ρ : G) {N t : ℕ} (ht : t < N) (D : ℕ → G) :
    ∑ a ∈ range N, (if a + t < N then ρ ^ (a + t) else -ρ ^ (a + t - N)) * D a =
      ∑ v ∈ range N, ρ ^ v * if t ≤ v then D (v - t) else -D (v + N - t) := by
  refine sum_nbij' (fun a => if a + t < N then a + t else a + t - N) (fun v => if t ≤ v then v - t else v + N - t)
    (fun a ha => ?_) (fun v hv => ?_) (fun a ha => ?_) (fun v hv => ?_) fun a ha => ?_
  all_goals simp only [mem_range] at *
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega
  · by_cases h : a + t < N
    · rw [if_pos h, if_pos h, if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel]
    · rw [if_neg h, if_neg h, if_neg (by omega), show a + t - N + N - t = a by omega, neg_mul, mul_neg]

variable [Algebra (ZMod p) G] (B : Ext G) (S : Digested) (z : ℕ → ℕ → W)
/-- The dropped part and the sum of products at coefficient `v` of half `h`. -/
def err (h : Fin 2) (v : ℕ) : ℤ := ∑ f ∈ range 128, if S.rounded ∧ (dropped f).1 = h ∧ f % 16 = v % 16 then
  (dropped f).2 * digit7 (Decode.blk (z (S.s + f / 14))) (16 * (v / 16) + f % 14) else 0
@[inherit_doc err]
def conv (h : Fin 2) (v : ℕ) : ZMod p := ∑ j ∈ range S.s, ∑ t ∈ range 4096, S.mat h j t *
  (if t ≤ v then digit7 (Decode.blk (z j)) (v - t) else -digit7 (Decode.blk (z j)) (v + 4096 - t) : ℤ)

theorem signers (ρ : G) : ∑ j ∈ range S.s, ∑ u ∈ range 256, ∑ g ∈ range 16, S.factor B ρ j u g * digits G S z j u g =
    ∑ v ∈ range 4096, ρ ^ v * (algebraMap _ G (conv S z 0 v) + B.x * algebraMap _ G (conv S z 1 v)) := by
  simp only [conv, map_sum, map_mul, map_intCast, mul_sum, ← sum_add_distrib]
  rw [sum_comm (s := range 4096)]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.1 hj
  simp only [Digested.factor, digits, if_pos hj, if_pos (hj.trans_le ((Nat.le_add_right _ _).trans S.all.le_used)), sum_mul,
    add_comm (16 * _) ]
  rw [← sum_split 16 256 fun a => ∑ t ∈ range 4096, (algebraMap _ G (S.mat 0 j t) + B.x * algebraMap _ G (S.mat 1 j t)) *
    (if a + t < 4096 then ρ ^ (a + t) else -ρ ^ (a + t - 4096)) * (digit7 (Decode.blk (z j)) a : G),
    show 16 * 256 = 4096 from rfl, sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  simp only [mul_assoc, ← mul_sum]
  rw [rotate ρ (mem_range.1 ht), mul_sum]
  refine sum_congr rfl fun v _ => ?_
  split_ifs <;> push_cast <;> ring

theorem spares (hs : S.slots ≤ 2 ^ S.n) (ρ : G) :
    ∑ k ∈ range (2 ^ S.n - S.s), ∑ u ∈ range 256, ∑ g ∈ range 16, S.factor B ρ (S.s + k) u g * digits G S z (S.s + k) u g =
    -∑ v ∈ range 4096, ρ ^ v * ((err S z 0 v : G) + B.x * (err S z 1 v : G)) := by
  simp only [Digested.factor, if_neg (Nat.le_add_right _ _).not_gt, Nat.add_sub_cancel_left, err]
  cases hr : S.rounded
  · simp
  have e : S.slots = S.s + 10 := by rw [Digested.slots, hr]; rfl
  let φ (f u : ℕ) : G := ((dropped f).2 : G) * B.x ^ (dropped f).1.val * ρ ^ (16 * u + f % 16) *
    (digit7 (Decode.blk (z (S.s + f / 14))) (16 * u + f % 14) : G)
  have left : ∀ k < 10, ∀ u, ∑ g ∈ range 16, (if true = true ∧ g < 14 ∧ 14 * k + g < 128 then
      -(((dropped (14 * k + g)).2 : G) * B.x ^ (dropped (14 * k + g)).1.val * ρ ^ (16 * u + (14 * k + g) % 16)) else 0) *
      digits G S z (S.s + k) u g = ∑ g ∈ range 14, if g + 14 * k < 128 then -φ (g + 14 * k) u else 0 := fun k hk u => by
    rw [← sum_subset (range_subset_range.2 (show 14 ≤ 16 by norm_num)) fun g _ hg => by
      rw [if_neg fun h => hg (mem_range.2 h.2.1), zero_mul]]
    refine sum_congr rfl fun g hg => ?_
    have hg := mem_range.1 hg
    rw [add_comm g, digits, if_pos (lt_of_lt_of_le (by omega : S.s + k < S.slots) S.all.le_used)]
    simp only [φ, show (14 * k + g) / 14 = k by omega, show (14 * k + g) % 14 = g by omega, hg, true_and]
    split_ifs <;> ring
  rw [← sum_subset (range_subset_range.2 (show 10 ≤ 2 ^ S.n - S.s by omega)) fun k _ hk =>
      sum_eq_zero fun u _ => sum_eq_zero fun g _ => by
        rw [if_neg fun h => hk (mem_range.2 (by omega)), zero_mul],
    sum_congr rfl fun k hk => sum_congr rfl fun u _ => left k (mem_range.1 hk) u, sum_comm,
    show 4096 = 16 * 256 from rfl, sum_split, ← sum_neg_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_split 14 10 fun f => if f < 128 then -φ f u else 0, ← sum_filter,
    show (range (14 * 10)).filter (· < 128) = range 128 by decide +kernel, sum_neg_distrib, neg_inj]
  simp only [Int.cast_sum, mul_sum, ← sum_add_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [sum_eq_single (f % 16) (fun a ha ne => by
      have := mem_range.1 ha
      rw [if_neg fun h => ne (by omega), if_neg fun h => ne (by omega)]; simp) fun h => (h (mem_range.2 (by omega))).elim,
    show (f % 16 + 16 * u) / 16 = u by omega, show (f % 16 + 16 * u) % 16 = f % 16 by omega, add_comm (f % 16)]
  simp only [φ]
  generalize dropped f = a
  obtain ⟨h, wt⟩ := a
  fin_cases h <;> simp <;> ring

theorem start_eq (hs : S.slots ≤ 2 ^ S.n) (ρ : G) :
    ∑ v ∈ range 4096, ρ ^ v * (algebraMap _ G (S.shown 0 v) + B.x * algebraMap _ G (S.shown 1 v)) -
      cube (onPlaces S.n (S.factor B ρ) (digits G S z)) S.n 0 = ∑ v ∈ range 4096,
      (algebraMap _ G (S.shown 0 v + err S z 0 v - conv S z 0 v) +
        B.x * algebraMap _ G (S.shown 1 v + err S z 1 v - conv S z 1 v)) * ρ ^ v := by
  have le : S.s ≤ 2 ^ S.n := (Nat.le_add_right _ _).trans hs
  rw [cube_onPlaces, ← Nat.add_sub_cancel' le, sum_range_add, signers, spares B S z hs, ← sub_eq_add_neg,
    ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  simp only [map_sub, map_add, map_intCast]
  ring

/-- If the digest does not open, the first claim on it is false at all points but the roots of one polynomial. -/
theorem start_gap (hB : B.Ok p 2) (hs : S.slots ≤ 2 ^ S.n) (h : ¬ S.Opens z) : ∃ Φ : G[X], Φ ≠ 0 ∧ Φ.natDegree ≤ 4095 ∧ ∀ ρ,
    Φ.eval ρ = ∑ v ∈ range 4096, ρ ^ v * (algebraMap _ G (S.shown 0 v) + B.x * algebraMap _ G (S.shown 1 v)) -
      cube (onPlaces S.n (S.factor B ρ) (digits G S z)) S.n 0 := by
  let δ (h : Fin 2) (v : ℕ) : ZMod p := S.shown h v + err S z h v - conv S z h v
  refine ⟨∑ v ∈ range 4096, monomial v (algebraMap _ G (δ 0 v) + B.x * algebraMap _ G (δ 1 v)), fun e => h fun k v hv => ?_,
    natDegree_sum_le_of_forall_le _ _ fun v hv => (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (mem_range.1 hv)),
    fun ρ => ?_⟩
  · have key (N : ℕ) (a : ℕ → G) (e : ∑ v ∈ range N, monomial v (a v) = 0) (hv : v < N) : a v = 0 := by
      have c := congrArg (coeff · v) e
      simpa only [finsetSum_coeff, coeff_monomial, sum_ite_eq', mem_range, hv, if_true, coeff_zero] using c
    have c := key _ _ e hv
    have := indep hB (fun t => if t = 0 then δ 0 v else δ 1 v) (by
      rw [sum_range_succ, sum_range_one]; simpa [mul_comm] using c)
    refine sub_eq_zero.1 (?_ : δ k v = 0)
    fin_cases k
    · simpa using this 0 (by norm_num)
    · simpa using this 1 (by norm_num)
  · rw [start_eq B S z hs, eval_finsetSum]
    exact sum_congr rfl fun v _ => eval_monomial

end Aggregate.Flat.DigestRing
