import Aggregate.Flat.Proof.RingSum
import Aggregate.Flat.Statement.DigestRing
import Aggregate.Inner.Proof.RingCheckBase.Lib
open Compressed

/-! # True sums of the link rows give the extensions over both fields -/

noncomputable section
namespace Aggregate.Flat.DigestRing
open Classical Finset Polynomial Aggregate.Circuit Aggregate.Iop Aggregate.Iop.Inner Aggregate.Iop.Inner.FrontProof
open Aggregate.Circuit.Compact (W)

/-- A table with a nonzero entry has the extension zero with a chance of `n ε` at most. -/
theorem chance_ext {F Ω : Type} [Field F] [Fintype Ω] [Nonempty Ω] {c : Ω → F} {ε : ℚ}
    (hc : ∀ v, chance {ω | c ω = v} ≤ ε) {n j₀ : ℕ} (g : ℕ → F) (hj : j₀ < 2 ^ n) (hg : g j₀ ≠ 0) :
    chance {ω : Fin n → Ω | ∑ j ∈ range (2 ^ n), eqZ n (point (c ∘ ω)) j * g j = 0} ≤ n * ε := by
  let Φ : MvPolynomial (Fin n) F := ∑ j ∈ range (2 ^ n),
    (∏ b : Fin n, if j.testBit b then MvPolynomial.X b else 1 - MvPolynomial.X b) * MvPolynomial.C (g j)
  have ev (x : ℕ → F) : MvPolynomial.eval (fun b : Fin n => x b) Φ = ∑ j ∈ range (2 ^ n), eqZ n x j * g j := by
    simp only [Φ, map_sum, map_mul, map_prod, MvPolynomial.eval_C, eqZ, prod_range]
    refine sum_congr rfl fun j _ => congrArg (· * _) (prod_congr rfl fun b _ => ?_)
    split_ifs <;> simp
  have h0 : Φ ≠ 0 := fun e => hg (by rw [← sum_eqZ_mix hj 0 g, ← ev, e, map_zero])
  have hd : Φ.totalDegree ≤ n := by
    refine MvPolynomial.totalDegree_finsetSum_le fun j _ => (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, add_zero]
    refine (MvPolynomial.totalDegree_finset_prod _ _).trans ((sum_le_card_nsmul _ _ 1 fun b _ => ?_).trans (by simp))
    split_ifs
    · exact (MvPolynomial.totalDegree_X b).le
    · exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)
  refine le_trans (le_of_eq ?_) ((chance_zero_mass c hc n Φ h0).trans ?_)
  · congr 1
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← ev]
    simp only [point, Fin.is_lt, dif_pos, Function.comp]
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) ((chance_nonneg _).trans (hc 0))

set_option maxRecDepth 4000 in
theorem parts_sum {F : Type} [CommRing F] (L : ℕ → W) (u : ℕ) (g : ℕ → F) :
    ∑ π ∈ range 256, (Decode.plane L π u : F) * (part π).elim 0 (fun p => (p.2 : F) * g p.1) =
      ∑ m ∈ range 12, g m * (seg L m u : F) := by
  simp only [sum_range_succ, sum_range_zero, part, seg, Decode.Z, Decode.yv, Decode.bits, Nat.reduceLT, Nat.reduceMod,
    Nat.reduceDiv, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, Nat.reduceEqDiff, if_true, if_false,
    Option.elim_some, Option.elim_none]
  push_cast
  ring

theorem regrouped {R : Type} [CommRing R] (P : Pub) (c : ℕ) (h4 : 4 ≤ P.r) (hn : P.r ≤ P.n + 4) (z : ℕ → ℕ → W)
    (xs xu w val : ℕ → R) (hval : ∀ l, val l = if l / 4 % 2 ^ (P.high + 4) < 16 * c then
      eqZ (P.high + 4) (cat 4 xu fun k => xs (P.r - 4 + k)) (l / 4 % 2 ^ (P.high + 4)) * w (l % 4 + 4 * (l / 2 ^ P.wide))
      else 0) :
    ∑ y ∈ range (2 ^ P.r), eqZ P.r (cat 4 (fun k => xu (4 + k)) xs) y *
      (∑ j ∈ range (2 ^ P.wide), ∑ l ∈ range 64, if P.data z j y l then val (64 * j + l) else 0) =
    ∑ j ∈ range (2 ^ P.n), ∑ u ∈ range 256, eqZ P.n xs j * eqZ 8 xu u *
      if j < 2 ^ (P.r - 4) * c then ∑ π ∈ range 256, (Decode.plane (Decode.blk (z j)) π u : R) * w π else 0 := by
  obtain ⟨a, ha⟩ : ∃ a, P.r = 4 + a := ⟨P.r - 4, by omega⟩
  have ea : P.r - 4 = a := by omega
  have en : P.n = a + P.high := by unfold Pub.high; omega
  rw [ea]
  rw [ha, pow_add, sum_split,
    show 2 ^ P.n = 2 ^ a * 2 ^ P.high by rw [← pow_add, ← en], sum_split, sum_comm (s := range (2 ^ P.high))]
  refine sum_congr rfl fun jl hjl => ?_
  rw [sum_congr (s₁ := range (2 ^ P.high)) rfl fun jh _ => (sum_split 16 16 _ : ∑ u ∈ range 256, _ = _),
    sum_comm (s := range (2 ^ P.high))]
  refine sum_congr rfl fun uh huh => ?_
  rw [show 2 ^ P.wide = 2 ^ P.high * 64 by rw [Pub.wide, pow_add]; rfl, sum_split, sum_comm, mul_sum]
  refine sum_congr rfl fun jh hjh => ?_
  rw [sum_congr (s₁ := range 64) rfl fun b _ => (sum_split 4 16 _ : ∑ l ∈ range 64, _ = _), sum_comm, mul_sum]
  refine sum_congr rfl fun ul hul => ?_
  have hjl := mem_range.1 hjl
  have huh := mem_range.1 huh
  have hjh := mem_range.1 hjh
  have hul := mem_range.1 hul
  have e1 : eqZ (4 + a) (cat 4 (fun k => xu (4 + k)) xs) (uh + 2 ^ 4 * jl) =
      eqZ 4 (fun k => xu (4 + k)) uh * eqZ a xs jl := eqZ_cat 4 a _ _ jl huh
  have e2 : eqZ P.n xs (jl + 2 ^ a * jh) = eqZ a xs jl * eqZ P.high (fun k => xs (a + k)) jh := by
    rw [en]; exact eqZ_two _ _ _ _ hjl
  have e3 : eqZ 8 xu (ul + 16 * uh) = eqZ 4 xu ul * eqZ 4 (fun k => xu (4 + k)) uh := eqZ_two 4 4 _ uh hul
  have e4 : eqZ (P.high + 4) (cat 4 xu fun k => xs (a + k)) (ul + 16 * jh) =
      eqZ 4 xu ul * eqZ P.high (fun k => xs (a + k)) jh := by
    rw [add_comm P.high]; exact eqZ_cat 4 _ _ _ jh hul
  have e5 : jl + 2 ^ a * jh < 2 ^ a * c ↔ ul + 16 * jh < 16 * c := by
    constructor
    · intro h'
      have : jh < c := lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.le_add_left _ _) h') (Nat.zero_le _)
      omega
    · intro h'
      have : 2 ^ a * (jh + 1) ≤ 2 ^ a * c := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at this; omega
  have term : ∀ b < 64, ∀ d < 4, (if P.data z (jh + 2 ^ P.high * b) (uh + 2 ^ 4 * jl) (d + 4 * ul) then
      val (64 * (jh + 2 ^ P.high * b) + (d + 4 * ul)) else 0) =
      if ul + 16 * jh < 16 * c then eqZ 4 xu ul * eqZ P.high (fun k => xs (a + k)) jh *
        ((Decode.plane (Decode.blk (z (jl + 2 ^ a * jh))) (d + 4 * b) (ul + 16 * uh) : R) * w (d + 4 * b)) else 0 := fun b hb d hd => by
    have hH : 0 < 2 ^ P.high := by positivity
    have x1 : (64 * (jh + 2 ^ P.high * b) + (d + 4 * ul)) / 4 % 2 ^ (P.high + 4) = ul + 16 * jh := by
      rw [show (64 * (jh + 2 ^ P.high * b) + (d + 4 * ul)) / 4 = ul + 16 * jh + 2 ^ (P.high + 4) * b by
        rw [pow_add, mul_right_comm]; omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by rw [pow_add]; omega)]
    have x2 : (64 * (jh + 2 ^ P.high * b) + (d + 4 * ul)) / 2 ^ P.wide = b := by
      rw [show 64 * (jh + 2 ^ P.high * b) + (d + 4 * ul) = 64 * jh + (d + 4 * ul) + 2 ^ P.wide * b by
        rw [Pub.wide, pow_add, mul_right_comm]; omega, Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt (by rw [Pub.wide, pow_add]; omega), zero_add]
    have x3 : (64 * (jh + 2 ^ P.high * b) + (d + 4 * ul)) % 4 = d := by omega
    have x4 : P.data z (jh + 2 ^ P.high * b) (uh + 2 ^ 4 * jl) (d + 4 * ul) =
        (Decode.blk (z (jl + 2 ^ a * jh)) (16 * ((d + 4 * b) / 4) + (ul + 16 * uh) / 16)).getLsbD
          (4 * ((ul + 16 * uh) % 16) + (d + 4 * b) % 4) := by
      rw [Pub.data, ea, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hjh, Nat.add_mul_div_left _ _ hH, Nat.div_eq_of_lt hjh,
        Decode.blk, show (uh + 2 ^ 4 * jl) / 16 = jl by omega, show (uh + 2 ^ 4 * jl) % 16 = uh by omega,
        show (d + 4 * b) / 4 = b by omega, show (ul + 16 * uh) / 16 = uh by omega, show (ul + 16 * uh) % 16 = ul by omega,
        show (d + 4 * b) % 4 = d by omega, zero_add, add_assoc, add_comm d]
    rw [hval, x1, x2, x3, x4, ea, e4, Decode.plane]
    generalize (Decode.blk _ _).getLsbD _ = β
    cases β <;> simp [bit]
  rw [sum_congr rfl fun b hb => sum_congr rfl fun d hd => term b (mem_range.1 hb) d (mem_range.1 hd), e1, e2, e3]
  rw [(sum_split 4 64 _ : ∑ π ∈ range 256, _ = _)]
  simp only [e5]
  split_ifs
  · simp only [← mul_sum]; ring
  · simp

theorem planes_sum {R : Type} [CommRing R] (a f : ℕ → R) : ∑ π ∈ range 256, a π *
    ((List.range 108).find? fun i => planeAt i = π).elim 0 f = ∑ i ∈ range 108, a (planeAt i) * f i := by
  have found : ∀ i < 108, ((List.range 108).find? fun k => planeAt k = planeAt i) = some i ∧ planeAt i < 256 := by
    decide +kernel
  have inj : Set.InjOn planeAt (range 108 : Finset ℕ) := fun i hi k hk h => Option.some.inj
    ((found i (mem_range.1 hi)).1.symm.trans (h ▸ (found k (mem_range.1 hk)).1))
  rw [← sum_subset (s₁ := (range 108).image planeAt) (fun π hπ => by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hπ; exact mem_range.2 (found i (mem_range.1 hi)).2) fun π _ hπ => by
      rw [List.find?_eq_none.2 fun i hi h => hπ (mem_image.2 ⟨i, mem_range.2 (List.mem_range.1 hi), of_decide_eq_true h⟩)]
      simp, sum_image inj, sum_congr rfl fun i hi => by rw [(found i (mem_range.1 hi)).1, Option.elim_some]]
theorem digits_sum {R : Type} [CommRing R] (L : ℕ → W) (u : ℕ) (e : ℕ → R) :
    ∑ π ∈ range 256, (Decode.plane L π u : R) * ((List.range 108).find? fun i => planeAt i = π).elim 0
      (fun i => ((2 ^ (i % 7) : ℕ) : R) * e (i / 7)) = ∑ g ∈ range 16, e g * (digit7 L (16 * u + g) : R) := by
  rw [planes_sum fun π => (Decode.plane L π u : R)]
  have cut (f : ℕ → R) : ∑ i ∈ range 108, f i = ∑ i ∈ range (7 * 16), if i < 108 then f i else 0 := by
    rw [← sum_filter]; congr 1
  rw [cut, sum_split]
  refine sum_congr rfl fun g hg => ?_
  have hg := mem_range.1 hg
  rw [digit7, show (16 * u + g) % 16 = g by omega, show (16 * u + g) / 16 = u by omega, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun l hl => ?_
  have hl := mem_range.1 hl
  rw [add_comm l, show (7 * g + l) % 7 = l by omega, show (7 * g + l) / 7 = g by omega]
  split_ifs <;> push_cast <;> ring

variable {F G : Type} [Field F] [Field G] [Algebra (ZMod 8380417) F] [Algebra (ZMod p) G] {A : Ext F} {B : Ext G}

theorem of_sums {R : Type} [CommRing R] (A : Ext R) {a b : Finset ℕ} {on : ℕ → ℕ → Bool} {V : ℕ → ℕ} {f : ℕ → ℕ → ℕ → ℕ}
    (h : ∀ t < A.d, V t = ∑ j ∈ a, ∑ l ∈ b, if on j l then f j l t else 0) :
    A.of V = ∑ j ∈ a, ∑ l ∈ b, if on j l then A.of (f j l) else 0 := by
  rw [Ext.of, sum_congr rfl fun t ht => by rw [h t (mem_range.1 ht)]]
  simp only [Nat.cast_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  split_ifs <;> simp [Ext.of]
theorem of_scaled {R : Type} [CommRing R] (A : Ext R) {f : R} (h : A.of (A.coord f) = f) (a : ℕ) {V : ℕ → ℕ}
    (hV : ∀ t < A.d, V t = a * A.coord f t) : A.of V = a * f := by
  conv_rhs => rw [← h]
  rw [Ext.of, Ext.of, mul_sum]
  exact sum_congr rfl fun t ht => by rw [hV t (mem_range.1 ht), Nat.cast_mul, mul_assoc]
theorem of_zero {R : Type} [CommRing R] (A : Ext R) {V : ℕ → ℕ} (hV : ∀ t < A.d, V t = 0) : A.of V = 0 :=
  sum_eq_zero fun t ht => by rw [hV t (mem_range.1 ht), Nat.cast_zero, zero_mul]
/-- The first powers of the generator are independent. -/
theorem indep {m k : ℕ} {R : Type} [CommRing R] [Algebra (ZMod m) R] {A : Ext R} (hA : A.Ok m k) (v : ℕ → ZMod m)
    (h : ∑ t ∈ range k, algebraMap _ R (v t) * A.x ^ t = 0) : ∀ t < k, v t = 0 := fun t ht => by
  have := hA.2.2.2.1 (fun t => if t < k then v t else 0) (by
    rw [← h, ← sum_subset (range_subset_range.2 hA.1) fun t _ ht => by rw [if_neg (mt mem_range.2 ht), map_zero, zero_mul]]
    exact sum_congr rfl fun t ht => by rw [if_pos (mem_range.1 ht)]) t (ht.trans_le hA.1)
  rwa [if_pos ht] at this

/-- The extension of segment `m` over slots and coefficients. -/
def segExt (S : Digested) (z : ℕ → ℕ → W) (m : ℕ) (xs xu : ℕ → F) : F := ∑ j ∈ range (2 ^ S.n), eqZ S.n xs j *
  ∑ u ∈ range 256, eqZ 8 xu u * if j < S.all.used then (seg (Decode.blk (z j)) m u : F) else 0
/-- The extension of a table over slots, coefficients and digits. -/
def ext3 (n : ℕ) (T : ℕ → ℕ → ℕ → G) (ys yu yg : ℕ → G) : G :=
  ∑ j ∈ range (2 ^ n), ∑ u ∈ range 256, ∑ g ∈ range 16, eqZ n ys j * eqZ 8 yu u * eqZ 4 yg g * T j u g
/-- The digits of the slots in use. -/
def digits (G : Type) [Field G] (S : Digested) (z : ℕ → ℕ → W) (j u g : ℕ) : G :=
  if j < S.all.used then (digit7 (Decode.blk (z j)) (16 * u + g) : G) else 0

variable {S : Digested} {o : Sums F G} {z : ℕ → ℕ → W}
theorem summed_left (hA : A.Ok 8380417 6) (h4 : 4 ≤ S.r) (hn : S.r ≤ S.n + 4) (h : S.Summed A B o z) :
    ∑ y ∈ range (2 ^ S.r), eqR S.r (cat 4 (fun k => o.xu (4 + k)) o.xs) y * A.of (o.V y) =
      ∑ m ∈ range 12, o.weight m * segExt S z m o.xs o.xu := by
  rw [sum_congr rfl fun y hy => by rw [of_sums A fun t ht => h y (mem_range.1 hy) t (ht.trans_le (Nat.le_add_right _ _))]]
  refine (regrouped S.toPub ((S.slots + 2 ^ (S.r - 4) - 1) / 2 ^ (S.r - 4)) h4 hn z o.xs o.xu
    (fun π => (part π).elim 0 fun a => (a.2 : F) * o.weight a.1) (fun l => A.of (S.power A B o l)) fun l => ?_).trans ?_
  · split_ifs with hx
    · cases e : part (l % 4 + 4 * (l / 2 ^ S.wide)) with
      | none => exact (of_zero A fun t ht => by simp only [Digested.power, if_pos hx, if_pos ht, e, Option.elim_none]).trans (by simp)
      | some a =>
        refine (of_scaled A (hA.2.2.1 _) a.2 fun t ht => by
          simp only [Digested.power, if_pos hx, if_pos ht, e, Option.elim_some]; rfl).trans ?_
        simp only [Option.elim_some, eqR, eqZ]; ring
    · exact of_zero A fun t _ => by simp only [Digested.power, if_neg hx]
  · simp only [segExt, mul_sum, parts_sum]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    show _ = _ * if j < S.all.used then _ else _
    split_ifs
    · rw [mul_sum]; exact sum_congr rfl fun m _ => by ring
    · simp
theorem summed_right (hB : B.Ok p 2) (h4 : 4 ≤ S.r) (hn : S.r ≤ S.n + 4) (h : S.Summed A B o z) :
    ∑ y ∈ range (2 ^ S.r), eqR S.r (cat 4 (fun k => o.yu (4 + k)) o.ys) y * B.of (fun t => o.V y (A.d + t)) =
      ext3 S.n (digits G S z) o.ys o.yu o.yg := by
  rw [sum_congr rfl fun y hy => by rw [of_sums B (f := fun j l t => S.power A B o (64 * j + l) (A.d + t))
    fun t ht => h y (mem_range.1 hy) _ (Nat.add_lt_add_left ht _)]]
  refine (regrouped S.toPub ((S.slots + 2 ^ (S.r - 4) - 1) / 2 ^ (S.r - 4)) h4 hn z o.ys o.yu
    (fun π => ((List.range 108).find? fun i => planeAt i = π).elim 0 fun i => ((2 ^ (i % 7) : ℕ) : G) * eqZ 4 o.yg (i / 7))
    (fun l => B.of fun t => S.power A B o l (A.d + t)) fun l => ?_).trans ?_
  · have no (t : ℕ) : ¬ A.d + t < A.d := (Nat.le_add_right _ _).not_gt
    split_ifs with hx
    · cases e : (List.range 108).find? fun i => planeAt i = l % 4 + 4 * (l / 2 ^ S.wide) with
      | none => exact (of_zero B fun t _ => by simp only [Digested.power, if_pos hx, if_neg (no t), e, Option.elim_none]).trans (by simp)
      | some i =>
        refine (of_scaled B (hB.2.2.1 _) (2 ^ (i % 7)) fun t _ => by
          simp only [Digested.power, if_pos hx, if_neg (no t), e, Option.elim_some, Nat.add_sub_cancel_left]; rfl).trans ?_
        simp only [Option.elim_some, eqR, eqZ]; ring
    · exact of_zero B fun t _ => by simp only [Digested.power, if_neg hx]
  · refine sum_congr rfl fun j _ => sum_congr rfl fun u _ => ?_
    show _ * (if j < S.all.used then _ else _) = _
    simp only [digits, digits_sum]
    split_ifs
    · rw [mul_sum]; exact sum_congr rfl fun g _ => by ring
    · simp

end Aggregate.Flat.DigestRing
