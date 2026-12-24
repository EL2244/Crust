import Aggregate.Inner.Proof.Verifier.Switch
import Aggregate.Inner.Statement.OpeningWords
import Aggregate.Outer.Proof.Constraints.Aff
import Aggregate.Outer.Statement.Basis

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop.Front
open scoped Classical

namespace Aggregate.Iop.Inner.Open

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [CharP E 2]

theorem eqv_split (m n : ℕ) (p : ℕ → E) {l : ℕ} (hl : l < 2 ^ m) (h : ℕ) :
    eqv (m + n) p (2 ^ m * h + l) = eqv m p l * eqv n (drop m p) h := by
  unfold eqv
  rw [prod_range_add]
  congr 1
  · refine prod_congr rfl fun b hb => ?_
    simp only [Nat.testBit_two_pow_mul_add h hl, if_pos (mem_range.1 hb)]
  · refine prod_congr rfl fun b _ => ?_
    simp only [Nat.testBit_two_pow_mul_add h hl, show ¬ (m + b < m) by omega, if_false,
      Nat.add_sub_cancel_left, drop]

theorem sum_split {V : Type} [AddCommMonoid V] (m n : ℕ) (F : ℕ → V) :
    ∑ u ∈ range (2 ^ (m + n)), F u = ∑ h ∈ range (2 ^ n), ∑ l ∈ range (2 ^ m), F (2 ^ m * h + l) := by
  rw [pow_add, sum_mul_range]

theorem bitsOf_lt {k u : ℕ} (hu : u < 2 ^ k) : (bitsOf u k : E) = 0 := by
  simp [bitsOf, Nat.testBit_lt_two_pow hu]

theorem bitsOf_high {k u : ℕ} (hu : u < 2 ^ k) : (bitsOf (2 ^ k + u) k : E) = 1 := by
  simp [bitsOf, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hu]

theorem bitsOf_high_lt {k u b : ℕ} (hb : b < k) : (bitsOf (2 ^ k + u) b : E) = bitsOf u b := by
  simp [bitsOf, Nat.testBit_two_pow_add_gt hb]

theorem mix_update_lt {k b : ℕ} (hb : b < k) (p pt : ℕ → E) (r : E) :
    mix k (Function.update p b r) pt = Function.update (mix k p pt) b r := by
  funext i
  simp only [mix, Function.update_apply]
  split_ifs <;> first | rfl | omega

theorem mix_update_ge {k b : ℕ} (hb : k ≤ b) (p pt : ℕ → E) (r : E) :
    mix k (Function.update p b r) pt = mix k p pt := by
  funext i
  simp only [mix, Function.update_apply]
  split_ifs <;> first | rfl | omega

theorem mix_mix_update (k : ℕ) (x pt : ℕ → E) (y : E) (hx : x k = 0) :
    mix k x (Function.update pt k y) = Function.update (mix (k + 1) x pt) k y := by
  funext i
  simp only [mix, Function.update_apply]
  split_ifs <;> first | rfl | omega | (subst_vars; simp_all)

theorem aff_mix {s : Set ℕ} {w : (ℕ → E) → E} (hw : AffOn s w) (k : ℕ) (pt : ℕ → E) :
    AffOn (Set.Iio k) (fun r => w (mix k r pt)) := by
  refine ⟨fun p b => ?_, fun p p' h => ?_⟩
  · by_cases hb : b < k
    · obtain ⟨a, c, h⟩ := hw.aff (mix k p pt) b
      exact ⟨a, c, fun r => by rw [mix_update_lt hb, h]⟩
    · exact ⟨w (mix k p pt), 0, fun r => by rw [mix_update_ge (not_lt.1 hb), zero_mul, add_zero]⟩
  · congr 1
    funext i
    simp only [mix]
    split_ifs with hi
    · exact h i hi
    · rfl

theorem val_mix {n : ℕ} {w : (ℕ → E) → E} (hw : AffOn (Set.Iio n) w) (pt T : ℕ → E) :
    val n (fun r => w (mix n r pt)) T = val n w T := by
  refine sum_congr rfl fun u _ => ?_
  show w (mix n (bitsOf u) pt) * T u = w (bitsOf u) * T u
  rw [hw.reads (mix n (bitsOf u) pt) (bitsOf u) fun b hb => by simp [mix, Set.mem_Iio.1 hb]]

theorem val_zero (w : (ℕ → E) → E) (pt T : ℕ → E) :
    val 0 (fun r => w (mix 0 r pt)) T = w pt * ext 0 T pt := by
  have : mix 0 (bitsOf 0) pt = pt := by funext i; simp [mix]
  simp [val, ext, eqv, this]

theorem ext_foldT (k : ℕ) (T p : ℕ → E) : ext k (foldT k (p k) T) p = ext (k + 1) T p := by
  rw [ext, ext, sum_pow_succ]
  refine sum_congr rfl fun u hu => ?_
  have hu' := mem_range.1 hu
  rw [foldT, if_pos hu', eqv_low hu', eqv_high hu', add_comm u]
  ring

theorem ext_foldW (m : ℕ) (F : ℕ → ℕ → E) (x : ℕ) (p : ℕ → E) :
    ext m (foldW m (p m) F x) p = ext (m + 1) (F x) p := by
  rw [ext, ext, sum_pow_succ]
  refine sum_congr rfl fun u hu => ?_
  have hu' := mem_range.1 hu
  rw [foldW, eqv_low hu', eqv_high hu', add_comm u]
  ring

theorem val_join {n : ℕ} {w₀ w₁ : (ℕ → E) → E} (h₀ : AffOn (Set.Iio n) w₀)
    (h₁ : AffOn (Set.Iio n) w₁) (T : ℕ → E) :
    val (n + 1) (fun r => (1 + r n) * w₀ r + r n * w₁ r) T =
      val n w₀ T + val n w₁ (fun u => T (u + 2 ^ n)) := by
  rw [val, sum_pow_succ, sum_add_distrib, val, val]
  congr 1
  · refine sum_congr rfl fun u hu => ?_
    rw [bitsOf_lt (mem_range.1 hu)]; ring
  · refine sum_congr rfl fun u hu => ?_
    have hu' := mem_range.1 hu
    rw [bitsOf_high hu', h₁.reads (bitsOf (2 ^ n + u)) (bitsOf u)
      fun b hb => bitsOf_high_lt (Set.mem_Iio.1 hb), add_comm u]
    have h2 : (1 : E) + 1 = 0 := CharTwo.add_self_eq_zero 1
    rw [h2]; ring

theorem val_round {s : Set ℕ} {w : (ℕ → E) → E} (hw : AffOn s w) (k : ℕ) (pt : ℕ → E) (T : ℕ → E) :
    ∃ p : E[X], p.natDegree ≤ 2 ∧
      (∀ y, p.eval y = val k (fun r => w (mix k r (Function.update pt k y))) (foldT k y T)) ∧
      p.eval 0 + p.eval 1 = val (k + 1) (fun r => w (mix (k + 1) r pt)) T := by
  choose a c hac using fun u => hw.aff (mix (k + 1) (bitsOf u) pt) k
  have hW : ∀ u ∈ range (2 ^ k), ∀ y,
      w (mix k (bitsOf u) (Function.update pt k y)) = a u + c u * y := fun u hu y => by
    rw [mix_mix_update k _ pt y (bitsOf_lt (mem_range.1 hu)), hac]
  set t₀ := fun u => T u
  set t₁ := fun u => T (u + 2 ^ k)
  refine ⟨C (∑ u ∈ range (2 ^ k), c u * (t₀ u + t₁ u)) * X ^ 2 +
    C (∑ u ∈ range (2 ^ k), (a u * (t₀ u + t₁ u) + c u * t₀ u)) * X +
    C (∑ u ∈ range (2 ^ k), a u * t₀ u), natDegree_quadratic_le, fun y => ?_, ?_⟩
  · simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, val, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun u hu => ?_
    rw [hW u hu y, foldT, if_pos (mem_range.1 hu)]
    ring
  · rw [val, sum_pow_succ]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, zero_pow two_ne_zero, mul_zero,
      zero_add, one_pow, mul_one, ← sum_add_distrib]
    refine sum_congr rfl fun u hu => ?_
    have hu' := mem_range.1 hu
    have e0 : w (mix (k + 1) (bitsOf u) pt) = a u := by
      have := hac u 0
      rw [mul_zero, add_zero] at this
      rw [← this]; congr 1; funext i
      simp only [mix, Function.update_apply]
      split_ifs with h1 h2 <;> first | rfl | (subst h2; exact bitsOf_lt hu') | omega
    have e1 : w (mix (k + 1) (bitsOf (2 ^ k + u)) pt) = a u + c u := by
      have := hac u 1
      rw [mul_one] at this
      rw [← this]; congr 1; funext i
      simp only [mix, Function.update_apply]
      split_ifs with h1 h2 <;> first | rfl | omega | (subst h2; exact bitsOf_high hu') |
        exact bitsOf_high_lt (by omega)
    rw [e0, e1, add_comm (2 ^ k) u]
    have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
    simp only [t₀, t₁]
    linear_combination (a u * T u + c u * T u) * h2

theorem bits_low {m : ℕ} (h : ℕ) {z : ℕ} (hz : z < 2 ^ m) {b : ℕ} (hb : b < m) :
    (bitsOf (2 ^ m * h + z) b : E) = bitsOf z b := by
  simp [bitsOf, Nat.testBit_two_pow_mul_add h hz, hb]

theorem bits_high {m : ℕ} (h : ℕ) {z : ℕ} (hz : z < 2 ^ m) (b : ℕ) :
    (bitsOf (2 ^ m * h + z) (m + b) : E) = bitsOf h b := by
  simp [bitsOf, Nat.testBit_two_pow_mul_add h hz]

theorem split_div {m h z : ℕ} (hz : z < 2 ^ m) : (2 ^ m * h + z) / 2 ^ m = h := by
  rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hz, add_zero]

theorem split_mod {m h z : ℕ} (hz : z < 2 ^ m) : (2 ^ m * h + z) % 2 ^ m = z := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hz]

theorem xi_eq_leaf (ch : E × E) : ∀ i, Open.xi ch i = Inner.xi ch i
  | 0 => rfl
  | i + 1 => by
    simp only [Open.xi, Inner.xi, xi_eq_leaf ch i]
    have h : (i < 32) ↔ (i / 32 = 0) := by omega
    simp only [h]

theorem aff_extTab (n : ℕ) (w : ℕ → E) : AffOn (Set.Iio n) (fun p => ext n w p) :=
  AffOn.sum _ fun j _ => (AffOn.eqv n j).mul_const (w j)

theorem ext_wordE {kappa : ℕ} {ids : Finset ℕ} (h : ids ⊆ range (2 ^ kappa)) (f : Tab K) (x : ℕ)
    (p : ℕ → E) : ext kappa (wordE E ids f x) p =
      ∑ col ∈ ids, eqv kappa p col * algebraMap K E (f x col) := by
  simp only [ext, wordE, mul_ite, mul_zero]
  rw [sum_ite_mem, inter_eq_right.2 h]

theorem point_holds (β : Module.Basis (Fin 64) (ZMod 2) K) (g : Group) (c : PointClaim E)
    (a : Tab K) : c.Holds β g a ↔
      ∑ b : Fin 64, eqv 6 c.pbit b * slices β g.logMsg g.kappa c.prow c.pcol a b = c.val := by
  have e : (∑ col ∈ range (2 ^ g.kappa), ∑ b : Fin 64, ∑ k ∈ range (2 ^ g.logMsg),
      eqv g.kappa c.pcol col * eqv 6 c.pbit b * eqv g.logMsg c.prow k * bitE β (a col k) b) =
      ∑ b : Fin 64, eqv 6 c.pbit b * slices β g.logMsg g.kappa c.prow c.pcol a b := by
    simp only [slices, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun col _ => sum_congr rfl fun k _ => by ring
  unfold PointClaim.Holds Claim.Holds
  dsimp only
  rw [e]

theorem aff_ringWeight (m : ℕ) (ch : E × E) (rp : ℕ → E) :
    AffOn (Set.Iio m) (ringWeight m ch rp) :=
  AffOn.sum _ fun i _ => (AffOn.eqPt_right m _).const_mul _

theorem aff_rowsTerm (cm : ℕ → K) (c : Code) (t q₀ : ℕ) (fld : ℕ → ℕ) (gq : E) :
    AffOn (Set.Iio c.n) (rowsTerm cm c t q₀ fld gq) :=
  AffOn.sum _ fun i _ => (AffOn.prod_range c.n fun b =>
    ((AffOn.const {b} 1).add (AffOn.coord b)).add ((AffOn.coord b).mul_const _)).const_mul _

theorem aff_oodTerm (tot : ℕ) (zd gq : E) : AffOn (Set.Iio tot) (oodTerm tot zd gq) :=
  (AffOn.prod_range tot fun b =>
    ((AffOn.const {b} 1).add (AffOn.coord b)).add ((AffOn.coord b).mul_const _)).const_mul gq

theorem aff_alignW (g : Group) (cs : Fin 9 → Claim E) (u : E) :
    AffOn (Set.Iio (6 + g.kappa + g.logMsg)) (alignW g cs u) := by
  refine AffOn.sum _ fun t _ => ?_
  have hA := ((AffOn.eqPt_right g.logMsg (cs t).prow).drop (6 + g.kappa)).const_mul (u ^ (t : ℕ))
  have hB := (aff_extTab g.kappa (cs t).wcol).drop 6
  have hC := aff_extTab 6 (cs t).wbit
  refine ((hA.mul hB ?_).mul hC ?_).mono ?_
  · exact Set.disjoint_left.2 fun b h1 h2 => by simp only [Set.mem_Ico] at h1 h2; omega
  · exact Set.disjoint_left.2 fun b h1 h2 => by
      simp only [Set.mem_union, Set.mem_Ico, Set.mem_Iio] at h1 h2; omega
  · intro b hb
    simp only [Set.mem_union, Set.mem_Ico, Set.mem_Iio] at hb ⊢; omega

theorem aff_afterQueries (cm : ℕ → K) (R : Run E) (G : Option (Run E)) (zj : E) (fld : ℕ → ℕ)
    (gq : E) (hR : AffOn (Set.Iio R.code.n) R.w) (hG : ∀ g ∈ G, AffOn (Set.Iio g.code.n) g.w) :
    AffOn (Set.Iio (total R G)) (afterQueries cm R (joining R G) zj fld gq).2 := by
  rcases hJ : joining R G with _ | g
  · have : total R G = R.code.n := by simp [total, hJ]
    rw [this]
    exact hR.add (aff_rowsTerm cm R.code _ 0 fld gq)
  · have hg : g ∈ G ∧ g.code.n = R.code.n := by
      cases G with
      | none => simp [joining] at hJ
      | some g' =>
        simp only [joining, Option.filter] at hJ
        split_ifs at hJ with h
        · cases hJ; exact ⟨rfl, by simpa using h⟩
    have : total R G = R.code.n + 1 := by simp [total, hJ]
    rw [this]
    have h0 := hR.add (aff_rowsTerm cm R.code (R.code.queries + g.code.queries) 0 fld gq)
    have h1 := ((hG g hg.1).const_mul zj).add
      (aff_rowsTerm cm g.code (R.code.queries + g.code.queries) R.code.queries fld gq)
    rw [hg.2] at h1
    have hd : Disjoint ({R.code.n} : Set ℕ) (Set.Iio R.code.n) :=
      Set.disjoint_left.2 fun b h1 h2 => by simp only [Set.mem_singleton_iff, Set.mem_Iio] at h1 h2; omega
    refine ((((AffOn.const {R.code.n} 1).add (AffOn.coord R.code.n)).mul h0 hd).add
      ((AffOn.coord R.code.n).mul h1 hd)).mono ?_
    intro b hb
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Iio] at hb ⊢; omega

theorem val_row {cm : ℕ → K} (hc : Cantor cm) {x : ℕ} (hx : x < 2 ^ 32) (n : ℕ) (T : ℕ → E) :
    val n (fun r => ∏ b ∈ range n, (1 + r b + r b * algebraMap K E (cm (x >>> b)))) T =
      enc n T (pts E cm x) := by
  rw [val, enc]
  refine sum_congr rfl fun u hu => ?_
  rw [mul_comm (T u)]
  congr 1
  rw [bas, OpBasis.prod_bitIndices _ n u (mem_range.1 hu)]
  refine prod_congr rfl fun b _ => ?_
  have hs : sb (pts E cm x) b = algebraMap K E (cm (x >>> b)) := by
    rw [pts, OpBasis.sb_map (algebraMap K E), hc.2 x hx b]
  rw [hs]
  by_cases h : u.testBit b
  · have h2 : (1 : E) + 1 = 0 := CharTwo.add_self_eq_zero 1
    simp [bitsOf, h, h2]
  · simp [bitsOf, h]

theorem ringClaim_slices (β : Module.Basis (Fin 64) (ZMod 2) K) (lm kappa : ℕ) (ch : E × E)
    (pr pc : ℕ → E) (a : Tab K) :
    ringClaim β ch (slices β lm kappa pr pc a) =
      val (lm + kappa) (ringWeight (lm + kappa) ch (mix lm pr fun b => pc (b - lm)))
        (flat E lm kappa a) := by
  set rp : ℕ → E := mix lm pr fun b => pc (b - lm)
  set W : ℕ → K := fun y => a (y / 2 ^ lm) (y % 2 ^ lm)
  have hT := value_eq_target β (lm + kappa) W rp ch
  have hs : slices β lm kappa pr pc a = trueSlice β (lm + kappa) W rp := by
    funext z
    rw [slices, trueSlice, sum_split lm kappa]
    refine sum_congr rfl fun col _ => sum_congr rfl fun k hk => ?_
    have hk' := mem_range.1 hk
    rw [eqv_split lm kappa rp hk' col]
    have e1 : eqv lm rp k = eqv lm pr k := eqv_congr (fun b hb => by simp [rp, mix, hb]) k
    have e2 : eqv kappa (drop lm rp) col = eqv kappa pc col :=
      eqv_congr (fun b _ => by simp [rp, mix, drop]) col
    rw [e1, e2]
    simp only [W, split_div hk', split_mod hk', bitE]
    ring
  have hR : ringClaim β ch (trueSlice β (lm + kappa) W rp) =
      switchTarget β ch (trueSlice β (lm + kappa) W rp) := by
    simp only [ringClaim, switchTarget, xi_eq_leaf]
  rw [hs, hR, ← hT, val]
  refine sum_congr rfl fun y hy => ?_
  have hy' := mem_range.1 hy
  simp only [flat, if_pos hy', ringWeight, switchWeight, eqPt, xi_eq_leaf, W]

theorem sum_three (kappa lm : ℕ) (F : ℕ → E) :
    ∑ u ∈ range (2 ^ (6 + kappa + lm)), F u = ∑ l ∈ range (2 ^ 6), ∑ col ∈ range (2 ^ kappa),
      ∑ k ∈ range (2 ^ lm), F (2 ^ 6 * (2 ^ kappa * k + col) + l) := by
  rw [show 6 + kappa + lm = 6 + (kappa + lm) by ring, sum_split 6 (kappa + lm),
    sum_split kappa lm (fun h => ∑ l ∈ range (2 ^ 6), F (2 ^ 6 * h + l))]
  calc ∑ k ∈ range (2 ^ lm), ∑ col ∈ range (2 ^ kappa), ∑ l ∈ range (2 ^ 6),
        F (2 ^ 6 * (2 ^ kappa * k + col) + l)
      = ∑ col ∈ range (2 ^ kappa), ∑ k ∈ range (2 ^ lm), ∑ l ∈ range (2 ^ 6),
        F (2 ^ 6 * (2 ^ kappa * k + col) + l) := Finset.sum_comm
    _ = ∑ col ∈ range (2 ^ kappa), ∑ l ∈ range (2 ^ 6), ∑ k ∈ range (2 ^ lm),
        F (2 ^ 6 * (2 ^ kappa * k + col) + l) := sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem eqv_three (kappa lm : ℕ) (p : ℕ → E) {l col : ℕ} (hl : l < 2 ^ 6) (hcol : col < 2 ^ kappa)
    (k : ℕ) : eqv (6 + kappa + lm) p (2 ^ 6 * (2 ^ kappa * k + col) + l) =
      eqv 6 p l * eqv kappa (drop 6 p) col * eqv lm (drop (6 + kappa) p) k := by
  rw [show 6 + kappa + lm = 6 + (kappa + lm) by ring, eqv_split 6 (kappa + lm) p hl,
    eqv_split kappa lm (drop 6 p) hcol]
  have : drop kappa (drop 6 p) = drop (6 + kappa) p := funext fun b => by simp [drop, add_assoc]
  rw [this, mul_assoc]

theorem bitsTab_at (β : Module.Basis (Fin 64) (ZMod 2) K) (kappa : ℕ) (T : Tab K) {l col : ℕ}
    (hl : l < 2 ^ 6) (hcol : col < 2 ^ kappa) (k : ℕ) :
    bitsTab E β kappa T (2 ^ 6 * (2 ^ kappa * k + col) + l) = bitE β (T col k) ⟨l, by omega⟩ := by
  have h1 : (2 ^ 6 * (2 ^ kappa * k + col) + l) / 64 = 2 ^ kappa * k + col := by
    rw [show (64 : ℕ) = 2 ^ 6 by norm_num]; exact split_div hl
  have h2 : (2 ^ 6 * (2 ^ kappa * k + col) + l) % 64 = l := by
    rw [show (64 : ℕ) = 2 ^ 6 by norm_num]; exact split_mod hl
  unfold bitsTab
  rw [h1, split_div hcol, split_mod hcol]
  congr 1
  exact Fin.ext h2

theorem ext_bitsTab (β : Module.Basis (Fin 64) (ZMod 2) K) (g : Group) (T : Tab K) (pt : ℕ → E) :
    ext (6 + g.kappa + g.logMsg) (bitsTab E β g.kappa T) pt = ∑ b : Fin 64, eqv 6 pt b *
      slices β g.logMsg g.kappa (drop (6 + g.kappa) pt) (drop 6 pt) T b := by
  rw [ext, sum_three, Finset.sum_fin_eq_sum_range, show range (2 ^ 6) = range 64 by norm_num]
  refine sum_congr rfl fun l hl => ?_
  have hl' : l < 2 ^ 6 := by simpa using mem_range.1 hl
  rw [dif_pos (mem_range.1 hl), slices, mul_sum]
  refine sum_congr rfl fun col hcol => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [eqv_three g.kappa g.logMsg pt hl' (mem_range.1 hcol), bitsTab_at β g.kappa T hl' (mem_range.1 hcol)]
  ring

theorem alignW_at (g : Group) (cs : Fin 9 → Claim E) (u : E) {l col : ℕ} (hl : l < 2 ^ 6)
    (hcol : col < 2 ^ g.kappa) {k : ℕ} (hk : k < 2 ^ g.logMsg) :
    alignW g cs u (bitsOf (2 ^ 6 * (2 ^ g.kappa * k + col) + l)) =
      ∑ t : Fin 9, u ^ (t : ℕ) * eqv g.logMsg (cs t).prow k * (cs t).wcol col * (cs t).wbit l := by
  have d1 : drop (6 + g.kappa) (bitsOf (2 ^ 6 * (2 ^ g.kappa * k + col) + l) : ℕ → E) = bitsOf k := by
    funext b
    simp only [drop]
    rw [show 6 + g.kappa + b = 6 + (g.kappa + b) by ring, bits_high _ hl, bits_high _ hcol]
  have d2 : ∀ b < g.kappa,
      drop 6 (bitsOf (2 ^ 6 * (2 ^ g.kappa * k + col) + l) : ℕ → E) b = bitsOf col b := by
    intro b hb
    simp only [drop]
    rw [bits_high _ hl, bits_low _ hcol hb]
  have d3 : ∀ b < 6, (bitsOf (2 ^ 6 * (2 ^ g.kappa * k + col) + l) b : E) = bitsOf l b :=
    fun b hb => bits_low _ hl hb
  refine sum_congr rfl fun t _ => ?_
  rw [d1, eqPt_bits, ext, ext]
  have e2 : ∑ j ∈ range (2 ^ g.kappa),
      eqv g.kappa (drop 6 (bitsOf (2 ^ 6 * (2 ^ g.kappa * k + col) + l))) j * (cs t).wcol j =
      (cs t).wcol col := by
    rw [← sum_eqv_bits hcol (cs t).wcol]
    exact sum_congr rfl fun j _ => by rw [eqv_congr d2]
  have e3 : ∑ j ∈ range (2 ^ 6), eqv 6 (bitsOf (2 ^ 6 * (2 ^ g.kappa * k + col) + l)) j *
      (cs t).wbit j = (cs t).wbit l := by
    rw [← sum_eqv_bits hl (cs t).wbit]
    exact sum_congr rfl fun j _ => by rw [eqv_congr d3]
  rw [e2, e3]

theorem val_align (β : Module.Basis (Fin 64) (ZMod 2) K) (g : Group) (cs : Fin 9 → Claim E) (u : E)
    (T : Tab K) : val (6 + g.kappa + g.logMsg) (alignW g cs u) (bitsTab E β g.kappa T) =
      ∑ t : Fin 9, u ^ (t : ℕ) * claimVal β g (cs t) T := by
  rw [val, sum_three]
  simp only [claimVal, mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => arg 2; ext col; rw [Finset.sum_comm]
  conv_rhs => arg 2; ext col; arg 2; ext b; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_fin_eq_sum_range, show range (2 ^ 6) = range 64 by norm_num]
  refine sum_congr rfl fun l hl => ?_
  have hl' : l < 2 ^ 6 := by simpa using mem_range.1 hl
  rw [dif_pos (mem_range.1 hl)]
  refine sum_congr rfl fun col hcol => sum_congr rfl fun k hk => ?_
  rw [alignW_at g cs u hl' (mem_range.1 hcol) (mem_range.1 hk),
    bitsTab_at β g.kappa T hl' (mem_range.1 hcol), sum_mul]
  refine sum_congr rfl fun t _ => ?_
  ring

end Aggregate.Iop.Inner.Open
