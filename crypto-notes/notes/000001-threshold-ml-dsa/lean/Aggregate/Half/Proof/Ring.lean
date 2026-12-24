import Aggregate.Flat.Proof.Digest.Ring
import Aggregate.Half.Statement.Rounds
open Aggregate.Iop Aggregate.Iop.Inner.FrontProof

/-! # The half aggregate: the rounds over the two primes -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Aggregate.Half
open Classical Finset Polynomial Aggregate.Circuit Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Iop.Inner.FrontProof Aggregate.Iop.StreamProof Aggregate.Iop.OpFrame
open Aggregate.Flat Aggregate.Flat.DigestRing
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Circuit.Compact (W)

variable {F G : Type} [Field F] [Field G] [Algebra (ZMod 8380417) F] [Algebra (ZMod p) G] {A : Flat.Ext F} {B : Flat.Ext G}
  (H : Data) (z : ℕ → ℕ → W)

/-- All sums of each row are those of the table. -/
def Summed (A : Flat.Ext F) (B : Flat.Ext G) (o : Sums F G) : Prop := ∀ y < 2 ^ H.r, ∀ t < A.d + B.d,
  o.V y t = ∑ j ∈ range (2 ^ H.wide), ∑ l ∈ range 64, if H.data z j y l then H.power A B o (64 * j + l) t else 0

theorem plane_low (z : ℕ → W) {π u : ℕ} (hu : u < 256) :
    Decode.plane (Decode.blk (low z)) π u = if π < 100 then Decode.plane (Decode.blk z) π u else 0 := by
  unfold Decode.plane Decode.blk low
  by_cases h : π < 100
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]; simp [Compact.bit]

theorem parts_sum (L : ℕ → W) (u : ℕ) (g : ℕ → F) :
    ∑ π ∈ range 256, (Decode.plane L π u : F) * (if π < 220 then (place (π / 20) (π % 20) : F) * g (π / 20) else 0) =
      ∑ m ∈ range 11, g m * (seg L m u : F) := by
  rw [← sum_subset (range_subset_range.2 (show 20 * 11 ≤ 256 by norm_num)) fun π _ h => by
    rw [if_neg (by simpa using h), mul_zero], sum_split]
  refine sum_congr rfl fun m hm => ?_
  have hm := mem_range.1 hm
  rw [seg, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun e he => ?_
  have he := mem_range.1 he
  rw [if_pos (by omega), show (e + 20 * m) / 20 = m by omega, show (e + 20 * m) % 20 = e by omega, add_comm e]
  push_cast; ring

/-- The extension of a table over slots and coefficients. -/
def ext2 (n : ℕ) (T : ℕ → ℕ → F) (xs xu : ℕ → F) : F :=
  ∑ j ∈ range (2 ^ n), eqZ n xs j * ∑ u ∈ range 256, eqZ 8 xu u * T j u
/-- The segments of the slots in use, and a table that is zero past the signers. -/
def used (m j u : ℕ) : F := if j < H.all.used then (seg (Decode.blk (z j)) m u : F) else 0
@[inherit_doc used]
def set (f : ℕ → ℕ → F) (j u : ℕ) : F := if j < H.s then f j u else 0
/-- What the weight of segment m of the whole form multiplies here. -/
def tab (m j u : ℕ) : F :=
  if m < 5 then used H z m j u - set H (fun _ _ => 524091) j u else if m = 5 then set H (fun j u => (H.c j u : F)) j u
  else 32 * (used H z (m - 1) j u + set H (fun j u => 523776 * (H.w₁ j (m - 6) u : F) - 523777) j u)
/-- The true claim after all rounds. -/
def last (A : Flat.Ext F) (ρ xs xu : ℕ → F) : F := ∑ m ∈ range 12, H.weight A ρ xs xu m * ext2 H.n (tab H z m) xs xu

variable {H z}
theorem summed_left {o : Sums F G} (hA : A.Ok 8380417 6) (h4 : 4 ≤ H.r) (hn : H.r ≤ H.n + 4) (h : Summed H z A B o) :
    ∑ y ∈ range (2 ^ H.r), eqR H.r (cat 4 (fun k => o.xu (4 + k)) o.xs) y * A.of (o.V y) =
      ∑ m ∈ range 11, o.weight m * ext2 H.n (used H z m) o.xs o.xu := by
  rw [sum_congr rfl fun y hy => by rw [of_sums A fun t ht => h y (mem_range.1 hy) t (ht.trans_le (Nat.le_add_right _ _))]]
  refine (regrouped H.toPub ((H.slots + 2 ^ (H.r - 4) - 1) / 2 ^ (H.r - 4)) h4 hn z o.xs o.xu
    (fun π => if π < 220 then (place (π / 20) (π % 20) : F) * o.weight (π / 20) else 0)
    (fun l => A.of (H.power A B o l)) fun l => ?_).trans ?_
  · by_cases hx : l / 4 % 2 ^ (H.high + 4) < 16 * ((H.slots + 2 ^ (H.r - 4) - 1) / 2 ^ (H.r - 4))
    · rw [if_pos hx]
      by_cases e : l % 4 + 4 * (l / 2 ^ H.wide) < 220
      · refine (of_scaled A (hA.2.2.1 _) _ fun t ht => by
          simp only [Data.power, if_pos hx, if_pos ht, if_pos e]; rfl).trans ?_
        simp only [if_pos e, eqR, eqZ]; ring
      · exact (of_zero A fun t ht => by simp only [Data.power, if_pos hx, if_pos ht, if_neg e]).trans (by simp [e])
    · rw [if_neg hx]; exact of_zero A fun t _ => by simp only [Data.power, if_neg hx]
  · simp only [ext2, mul_sum, parts_sum]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    show _ = _ * if j < H.all.used then _ else _
    unfold used
    split_ifs
    · rw [mul_sum]; exact sum_congr rfl fun m _ => by ring
    · simp

theorem summed_right {o : Sums F G} (hB : B.Ok p 2) (h4 : 4 ≤ H.r) (hn : H.r ≤ H.n + 4) (h : Summed H z A B o) :
    ∑ y ∈ range (2 ^ H.r), eqR H.r (cat 4 (fun k => o.yu (4 + k)) o.ys) y * B.of (fun t => o.V y (A.d + t)) =
      ext3 H.n (digits G H.toDigested fun j => low (z j)) o.ys o.yu o.yg := by
  rw [sum_congr rfl fun y hy => by rw [of_sums B (f := fun j l t => H.power A B o (64 * j + l) (A.d + t))
    fun t ht => h y (mem_range.1 hy) _ (Nat.add_lt_add_left ht _)]]
  refine (regrouped H.toPub ((H.slots + 2 ^ (H.r - 4) - 1) / 2 ^ (H.r - 4)) h4 hn z o.ys o.yu
    (fun π => if π < 100 then ((2 ^ (π % 7) : ℕ) : G) * eqZ 4 o.yg (π / 7) else 0)
    (fun l => B.of fun t => H.power A B o l (A.d + t)) fun l => ?_).trans ?_
  · have no (t : ℕ) : ¬ A.d + t < A.d := (Nat.le_add_right _ _).not_gt
    by_cases hx : l / 4 % 2 ^ (H.high + 4) < 16 * ((H.slots + 2 ^ (H.r - 4) - 1) / 2 ^ (H.r - 4))
    · rw [if_pos hx]
      by_cases e : l % 4 + 4 * (l / 2 ^ H.wide) < 100
      · refine (of_scaled B (hB.2.2.1 _) _ fun t _ => by
          simp only [Data.power, if_pos hx, if_neg (no t), if_pos e, Nat.add_sub_cancel_left]; rfl).trans ?_
        simp only [if_pos e, eqR, eqZ]; ring
      · exact (of_zero B fun t _ => by simp only [Data.power, if_pos hx, if_neg (no t), if_neg e]).trans (by simp [e])
    · rw [if_neg hx]; exact of_zero B fun t _ => by simp only [Data.power, if_neg hx]
  · have found : ∀ π < 100, ((List.range 108).find? fun i => planeAt i = π) = some π := by decide +kernel
    refine sum_congr rfl fun j _ => sum_congr rfl fun u hu => ?_
    show _ * (if j < H.all.used then _ else _) = _
    simp only [digits]
    split_ifs
    · rw [show ∑ π ∈ range 256, _ = _ from (sum_congr rfl fun π _ => ?_).trans
        (digits_sum (Decode.blk (low (z j))) u (eqZ 4 o.yg)), mul_sum]
      · exact sum_congr rfl fun g _ => by ring
      · rw [plane_low _ (mem_range.1 hu)]
        split_ifs with e
        · rw [found π e]; rfl
        · simp
    · simp

theorem ext2_set (hs : H.s ≤ 2 ^ H.n) (f : ℕ → ℕ → F) (xs xu : ℕ → F) : ext2 H.n (set H f) xs xu =
    ∑ j ∈ range H.s, eqR H.n xs j * ∑ u ∈ range 256, eqR 8 xu u * f j u := by
  rw [ext2, ← sum_subset (range_subset_range.2 hs) fun j _ hj => by simp [set, mt mem_range.2 hj]]
  exact sum_congr rfl fun j hj => by simp only [set, if_pos (mem_range.1 hj)]; rfl
theorem sum_one (xu : ℕ → F) : ∑ u ∈ range 256, eqR 8 xu u = 1 := by
  have := pw_eq_sum (1 : F) xu 8
  simp only [one_pow, mul_one, pw, sub_add_cancel, prod_const_one] at this
  exact this.symm

theorem last_eq (hs : H.s ≤ 2 ^ H.n) (ρ xs xu : ℕ → F) : let w₀ := H.weight A ρ xs xu
    let w (m : ℕ) := if m < 5 then w₀ m else 32 * w₀ (m + 1)
    let set := ∑ j ∈ range H.s, eqR H.n xs j
    let shown (f : ℕ → ℕ → ℤ) : F := ∑ j ∈ range H.s, eqR H.n xs j * ∑ u ∈ range 256, eqR 8 xu u * f j u
    last H z A ρ xs xu = ∑ m ∈ range 11, w m * ext2 H.n (used H z m) xs xu - 524091 * set * ∑ m ∈ range 5, w m +
      (w₀ 5 * shown H.c + ∑ k ∈ range 6, w (5 + k) * (523776 * shown (H.w₁ · k) - 523777 * set)) := by
  intro w₀ w set shown
  have lin (a b : F) (T T' : ℕ → ℕ → F) : ext2 H.n (fun j u => a * T j u + b * T' j u) xs xu =
      a * ext2 H.n T xs xu + b * ext2 H.n T' xs xu := by
    simp only [ext2, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => sum_congr rfl fun u _ => by ring
  have one (c : F) : ext2 H.n (Half.set H fun _ _ => c) xs xu = c * set := by
    rw [ext2_set hs, sum_congr rfl fun j _ => by rw [← sum_mul, sum_one, one_mul], ← sum_mul, mul_comm]
  have lo (m) (h : m < 5) : ext2 H.n (tab H z m) xs xu = ext2 H.n (used H z m) xs xu - 524091 * set := by
    rw [← one, show tab H z m = fun j u => 1 * used H z m j u + -1 * Half.set H (fun _ _ => (524091 : F)) j u from
      funext₂ fun j u => by rw [tab, if_pos h]; ring, lin]; ring
  have mid : ext2 H.n (tab H z 5) xs xu = shown H.c := ext2_set hs _ _ _
  have hi (k) : ext2 H.n (tab H z (6 + k)) xs xu =
      32 * (ext2 H.n (used H z (5 + k)) xs xu + (523776 * shown (H.w₁ · k) - 523777 * set)) := by
    have e : ext2 H.n (Half.set H fun j u => 523776 * (H.w₁ j k u : F) - 523777) xs xu =
        523776 * shown (H.w₁ · k) - 523777 * set := by
      rw [← one, show shown (H.w₁ · k) = _ from (ext2_set hs _ _ _).symm, sub_eq_add_neg, ← neg_one_mul, ← lin]
      exact congrArg (ext2 H.n · xs xu) (funext₂ fun j u => by unfold Half.set; split_ifs <;> ring)
    rw [← e, mul_add, ← lin]
    exact congrArg (ext2 H.n · xs xu) (funext₂ fun j u => by
      rw [tab, if_neg (by omega), if_neg (by omega), show 6 + k - 1 = 5 + k by omega, Nat.add_sub_cancel_left, mul_add])
  rw [last, show 12 = 5 + 1 + 6 from rfl, sum_range_add, sum_range_succ, mid, sum_congr rfl fun m h => by rw [lo m (mem_range.1 h)],
    sum_congr (s₁ := range 6) rfl fun k _ => by rw [hi k], show 11 = 5 + 6 from rfl, sum_range_add]
  simp only [w, sum_range_succ, sum_range_zero, Nat.reduceAdd, Nat.reduceLT, if_true, if_false]
  ring

/-- The six rows of slot j at place i, as one element. -/
def rows (A : Flat.Ext F) (H : Data) (z : ℕ → ℕ → W) (j : ℕ) (i : Fin 256) : F :=
  ∑ u ∈ range 256, algebraMap _ F (zeta i) ^ u * ∑ m ∈ range 12, fac A H.toDigested j i m * tab H z m j u
theorem last_bool (hs : H.s ≤ 2 ^ H.n) (ρ : ℕ → F) {j : ℕ} (hj : j < 2 ^ H.n) :
    cube (last H z A ρ (FrontProof.mix H.n j 0)) 8 0 = ∑ i : Fin 256, eqR 8 ρ i * rows A H z j i := by
  simp only [rows, mul_sum (s := range 256)]
  rw [sum_comm, cube]
  refine sum_congr rfl fun u hu => ?_
  have hu : u < 256 := mem_range.1 hu
  have ext (m : ℕ) : ext2 H.n (tab H z m) (FrontProof.mix H.n j 0) (FrontProof.mix 8 u 0) = (tab H z m j u : F) := by
    rw [ext2, sum_eqZ_mix hj]
    exact sum_eqZ_mix (n := 8) hu _ _
  simp only [last, ext, weight_bool A H.toDigested ρ hs hj hu, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun m _ => by ring

/-- The gap of row k of slot j at place i. -/
def gap (H : Data) (z : ℕ → ℕ → W) (j : ℕ) (i : Fin 256) (k : ℕ) : ZMod 8380417 := let L := Decode.blk (z j)
  if hk : k < 6 then ∑ m : Fin 5, H.A j ⟨k, hk⟩ m i * transform (fun u => seg L m u - 524091) i -
    H.t j ⟨k, hk⟩ i * transform (H.c j) i - transform (fun u => 523776 * H.w₁ j k u + (seg L (5 + k) u - 523777)) i else 0
theorem rows_eq {j : ℕ} (hj : j < H.s) (i : Fin 256) :
    rows A H z j i = ∑ k ∈ range 6, algebraMap _ F (gap H z j i k) * A.x ^ k := by
  let L := Decode.blk (z j)
  have inv : algebraMap (ZMod 8380417) F 32⁻¹ * 32 = 1 := by
    rw [← map_ofNat (algebraMap (ZMod 8380417) F), ← map_mul, inv_mul_cancel₀ (by decide), map_one]
  have tr (f : ℕ → ℤ) : algebraMap _ F (transform f i) = ∑ u ∈ range 256, algebraMap _ F (zeta i) ^ u * (f u : F) := by
    simp only [Flat.transform_form, map_mul, map_sum, map_pow, map_intCast]
    exact sum_congr rfl fun u _ => by ring
  have one (k : ℕ) (hk : k < 6) : algebraMap _ F (gap H z j i k) * A.x ^ k =
      ∑ u ∈ range 256, algebraMap _ F (zeta i) ^ u * ((∑ m : Fin 5, algebraMap _ F (H.A j ⟨k, hk⟩ m i) *
        ((seg L m u : F) - 524091) - algebraMap _ F (H.t j ⟨k, hk⟩ i) * (H.c j u : F) -
        (523776 * (H.w₁ j k u : F) + ((seg L (5 + k) u : F) - 523777))) * A.x ^ k) := by
    simp only [gap, dif_pos hk, map_sub, map_sum, map_mul, tr, mul_sum]
    rw [sum_comm, ← sum_sub_distrib, ← sum_sub_distrib, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    simp only [Fin.sum_univ_five, L]
    push_cast
    ring
  rw [sum_range (n := 6), sum_congr rfl fun (k : Fin 6) _ => one k k.2, sum_comm, rows]
  refine sum_congr rfl fun u _ => ?_
  rw [← mul_sum]
  congr 1
  have hu : j < H.all.used := hj.trans_le ((Nat.le_add_right _ _).trans H.all.le_used)
  have top (k : ℕ) (x : F) : -algebraMap (ZMod 8380417) F 32⁻¹ * A.x ^ k * (32 * x) = -(A.x ^ k * x) := by
    linear_combination (-(A.x ^ k * x)) * inv
  simp only [if_pos hj, if_pos hu, sum_range_succ, sum_range_zero, fac, tab, used, set, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, dif_pos, dif_neg, if_true, if_false,
    not_false_eq_true, Fin.val_zero, Fin.val_succ, top, L]
  simp
  ring
theorem rows_ne (hA : A.Ok 8380417 6) {j : ℕ} (hj : j < H.s) (h : ¬ H.Ring j (z j)) : ∃ i, rows A H z j i ≠ 0 := by
  by_contra hn
  refine h fun k i => ?_
  have := indep hA _ (rows_eq (A := A) (z := z) hj i ▸ not_not.1 fun hh => hn ⟨i, hh⟩) k k.2
  simp only [gap, dif_pos k.2] at this
  exact sub_eq_zero.1 this

theorem deg_xu (ρ xs : ℕ → F) : Deg 2 (last H z A ρ xs) := Deg.sum _ fun m _ => (deg_weight_xu A H.toDigested ρ xs m).mul
  (Deg.sum _ fun _ _ => (Deg.sum _ fun u _ => (Deg.eqZ 8 u).mul_const _).const_mul _)
theorem deg_xs (ρ xu : ℕ → F) : Deg 2 fun xs => last H z A ρ xs xu := Deg.sum _ fun m _ =>
  (deg_weight_xs A H.toDigested ρ xu m).mul (Deg.sum _ fun j _ => (Deg.eqZ _ j).mul_const _)

variable {κ : ℚ}
theorem rounds_left (hA : A.Ok 8380417 6) (hS : H.Ok) (hκ : 2 * A.ε ≤ κ) (t r : ℕ → F) (ρ : G)
    (h : ∑ j ∈ range (2 ^ H.n), eqZ H.n t j * ∑ i : Fin 256, eqR 8 r i * rows A H z j i ≠ 0) :
    Doomed (ENNReal.ofReal κ) (fun o => (∀ y t, o.V y t < 2 ^ 64) → Summed H z A B o) (H.rounds A B t r ρ) := by
  obtain ⟨-, h4, hn, hs⟩ := sizes hS
  have hΦ : Deg 2 fun xs => cube (last H z A r xs) 8 0 := Deg.sum _ fun u _ => deg_xs r _
  have hκ' : 2 * A.ε * passing none ≤ κ := (mul_one _).trans_le hκ
  refine Doomed.bind (fun a ha => Doomed.bind (fun b hb => Doomed.bind (fun c _ v => ?_) (doomed_of_false _ _))
    (both_left hA (by simp) hκ' (fits_plain (deg_xu (A := A) (H := H) (z := z) r a.1.2)) 8 _ fun e => ha ?_))
    (both_left hA (by simp) hκ' (fits_slots hΦ t) H.n _ fun e => h ?_)
  · refine doomed_check.2 fun hc => doomed_check.2 fun _ => doomed_ret.2 fun hR => hb ?_
    have := summed_left hA h4 hn (hR fun y t => Fin.is_lt _)
    dsimp only at this
    rw [cube_zero, last_eq hs, ← this, hc]
    ring
  · rw [cube_zero, both, prod_range_zero, one_mul]
    exact e
  · refine Eq.trans ?_ e.symm
    simp only [cube, both_mix]
    exact sum_congr rfl fun j hj => congrArg _ (last_bool hs r (mem_range.1 hj)).symm

theorem rounds_right (hB : B.Ok p 2) (hS : H.Ok) (hκ : 2 * B.ε ≤ κ) (t r : ℕ → F) (ρ : G)
    (h : ∑ v ∈ range 4096, ρ ^ v * (algebraMap _ G (H.shown 0 v) + B.x * algebraMap _ G (H.shown 1 v)) ≠
      cube (onPlaces H.n (H.factor B ρ) (digits G H.toDigested fun j => low (z j))) H.n 0) :
    Doomed (ENNReal.ofReal κ) (fun o => (∀ y t, o.V y t < 2 ^ 64) → Summed H z A B o) (H.rounds A B t r ρ) := by
  obtain ⟨-, h4, hn, -⟩ := sizes hS
  unfold Data.rounds
  generalize (∑ v ∈ range 4096, ρ ^ v * (algebraMap _ G (H.shown 0 v) + B.x * algebraMap _ G (H.shown 1 v))) = c₀ at h ⊢
  generalize hD : (digits G H.toDigested fun j => low (z j)) = D at h
  refine Doomed.bind (fun a ha => Doomed.bind (fun b hb => Doomed.bind (fun c hc v => ?_)
    (digits_doomed hB hκ (fits_plain ((deg_yg (n := H.n) (T := H.factor B ρ) a.2.2 b.2.2).mul
      (deg_yg (n := H.n) (T := D) a.2.2 b.2.2))) 4 _ fun e => hb (by rw [cube_zero]; exact e)))
    (both_right hB (by simp) hκ _ (fits_plain (deg_onDigits (n := H.n) (T := H.factor B ρ) (T' := D) a.2.2)) 8 _
      fun e => ha (by rw [cube_zero]; exact e)))
    (both_right hB (by simp) hκ _ (fits_plain (deg_onPlaces (n := H.n) (T := H.factor B ρ) (T' := D))) H.n ((0, 0), c₀, 0) h)
  refine doomed_check.2 fun _ => doomed_check.2 fun e => doomed_ret.2 fun hR => hc ?_
  have := summed_right hB h4 hn (hR fun y t => Fin.is_lt _)
  dsimp only at this
  rw [cube_zero, ← hD, ← this, ← e]
  rfl

/-- If the slots are no witness, the rounds leave false sums. -/
theorem ring_sound (hA : A.Ok 8380417 6) (hB : B.Ok p 2) (hS : H.Ok) (l₁ : 2 * A.ε ≤ κ) (l₂ : 2 * B.ε ≤ κ)
    (c₁ : 18 * A.ε * Iop.pass 11 ≤ κ) (c₃ : 4095 * B.ε * Iop.pass 11 ≤ κ) (hbad : ¬ H.Witness z) :
    Doomed (ENNReal.ofReal κ) (fun o => (∀ y t, o.V y t < 2 ^ 64) → Summed H z A B o)
      (ground 11 ((Fin H.n → Fin A.draws → Word) × (Fin 8 → Fin A.draws → Word) × (Fin B.draws → Word)) fun d =>
        H.rounds A B (point (A.draw ∘ d.1)) (point (A.draw ∘ d.2.1)) (B.draw d.2.2)) := by
  obtain ⟨hn, -, -, hs⟩ := sizes hS
  have a0 : 0 ≤ A.ε := (chance_nonneg _).trans (hA.2.2.2.2 0)
  have b0 : 0 ≤ B.ε := (chance_nonneg _).trans (hB.2.2.2.2 0)
  rcases not_and_or.1 hbad with hbad | hbad
  · obtain ⟨j, hj, hbad⟩ : ∃ j < H.s, ¬ H.Ring j (z j) := by simpa using hbad
    obtain ⟨i₀, hi⟩ := rows_ne hA hj hbad
    have first := (chance_ext hA.2.2.2.2 (fun j => rows A H z j i₀) (hj.trans_le hs) hi).trans
      (mul_le_mul_of_nonneg_right (show (H.n : ℚ) ≤ 10 by exact_mod_cast hn) a0)
    let f (tf : Fin H.n → Fin A.draws → Word) (i : ℕ) : F := if h : i < 256 then
      ∑ j ∈ range (2 ^ H.n), eqZ H.n (point (A.draw ∘ tf)) j * rows A H z j ⟨i, h⟩ else 0
    have second (tf) (h : ∑ j ∈ range (2 ^ H.n), eqZ H.n (point (A.draw ∘ tf)) j * rows A H z j i₀ ≠ 0) :=
      chance_ext hA.2.2.2.2 (n := 8) (f tf) i₀.2 (by simp only [f, dif_pos i₀.2]; exact h)
    have joint := chance_fst_or_snd_le _ (fun tf => {d : (Fin 8 → Fin A.draws → Word) × (Fin B.draws → Word) |
      d.1 ∈ {ρ | ∑ i ∈ range (2 ^ 8), eqZ 8 (point (A.draw ∘ ρ)) i * f tf i = 0}}) first (by positivity : 0 ≤ 8 * A.ε)
      fun tf htf => (chance_fst {ρ : Fin 8 → Fin A.draws → Word |
        ∑ i ∈ range (2 ^ 8), eqZ 8 (point (A.draw ∘ ρ)) i * f tf i = 0}).trans_le ((second tf htf).trans_eq (by norm_num))
    refine doomed_ground_of (by norm_num) _ joint (by linarith) fun d hd => rounds_left hA hS l₁ _ _ _ fun e => hd (.inr ?_)
    show ∑ i ∈ range 256, _ = _
    rw [sum_range, ← e]
    simp only [f, Fin.is_lt, dif_pos, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _
  · obtain ⟨Φ, Φ0, Φd, hΦ⟩ := start_gap B H.toDigested _ hB hS.2.2 hbad
    have roots := (chance_roots_mass B.draw hB.2.2.2.2 Φ Φ0).trans
      (mul_le_mul_of_nonneg_right (show (Φ.natDegree : ℚ) ≤ 4095 by exact_mod_cast Φd) b0)
    have two {C : Type} [Fintype C] : Compressed.chance {d : C × (Fin B.draws → Word) | d.2 ∈ {w | Φ.eval (B.draw w) = 0}} ≤ 4095 * B.ε :=
      chance_snd_le (fun _ => _) (by positivity) fun _ => roots
    exact doomed_ground_of (by norm_num) _ (chance_snd_le (fun _ => _) (by positivity) fun _ => two) c₃ fun d hd =>
      rounds_right hB hS l₂ _ _ _ fun e => hd (show Φ.eval _ = 0 by rw [hΦ, e, sub_self])

theorem follows_rounds (A : Flat.Ext F) (B : Flat.Ext G) (H : Data) (t r ρ) : Follows (H.rounds A B t r ρ) (H.roundSteps A B none) := by
  rw [Digested.roundSteps, List.range_add, List.flatMap_append, List.flatMap_map, List.append_assoc, List.append_assoc]
  exact follows_bind (fun _ => follows_bind (fun _ => follows_bind (fun _ => follows_send
    (Keeps.surjective (pi_uniform _ (pi_uniform _ word_uniform))) fun _ => follows_check (follows_check (follows_ret _)))
    (follows_digits B _ _ (by simp))) (follows_both A B none _ _ _ (by simp))) (follows_both A B none _ _ _ (by simp))

end Aggregate.Half
