import Aggregate.Registered.Proof.RoundsRing
open Aggregate.Flat Aggregate.Iop.Inner.FrontProof

/-! # The true claims on the digest and on its matrices -/

set_option linter.unusedSectionVars false

noncomputable section
namespace Aggregate.Registered
open Classical Finset Polynomial Aggregate.Iop Aggregate.Iop.Inner Aggregate.Iop.Inner.FrontProof Aggregate.Flat Aggregate.Flat.DigestRing
open Aggregate.Circuit.Compact (W)

theorem cut_facts (P : Pub) : let c := P.cut; c.lc ≤ 1 ∧ 0 < c.bd ∧ 108 ≤ c.bd * 2 ^ (4 + c.lc) ∧ 0 < c.fr ∧
    c.fr ≤ 2 ^ (4 + c.lc) ∧ c.errors ≤ c.fr * c.es ∧ ∀ f < c.errors, c.cipher f < 2 ^ c.lc := by
  unfold Pub.cut cutOf
  split_ifs <;> decide +kernel

theorem digits_sum {R : Type} [CommRing R] (c : Cut) {N : ℕ} (h0 : 0 < c.bd) (hN : 108 ≤ c.bd * N) (Z : ℕ → W) (u : ℕ) (e : ℕ → R) :
    ∑ π ∈ range 256, (Decode.plane Z π u : R) * ((List.range 108).find? fun i => planeAt i = π).elim 0
      (fun i => ((2 ^ (i % c.bd) : ℕ) : R) * e (i / c.bd)) = ∑ g ∈ range N, e g * (c.digit Z g u : R) := by
  rw [planes_sum fun π => (Decode.plane Z π u : R)]
  have cut (f : ℕ → R) : ∑ i ∈ range 108, f i = ∑ i ∈ range (c.bd * N), if i < 108 then f i else 0 := by
    rw [← sum_filter]; congr 1; ext; simp; omega
  rw [cut, sum_split]
  refine sum_congr rfl fun g _ => ?_
  rw [Cut.digit, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun l hl => ?_
  have hl := mem_range.1 hl
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl, Nat.add_mul_div_left _ _ h0, Nat.div_eq_of_lt hl, zero_add, add_comm l]
  split_ifs <;> push_cast <;> ring

variable {G : Type} [Field G] {n d : ℕ} {T T' : ℕ → ℕ → ℕ → G}
/-- The extension of a table over slots, coefficients and `2^d` digits. -/
def ext3 (n d : ℕ) (T : ℕ → ℕ → ℕ → G) (ys yu yg : ℕ → G) : G :=
  ∑ j ∈ range (2 ^ n), ∑ u ∈ range 256, ∑ g ∈ range (2 ^ d), eqZ n ys j * eqZ 8 yu u * eqZ d yg g * T j u g
theorem deg_ys (yu yg) : Deg 1 fun y => ext3 n d T y yu yg :=
  Deg.sum _ fun j _ => Deg.sum _ fun _ _ => Deg.sum _ fun _ _ => (((Deg.eqZ n j).mul_const _).mul_const _).mul_const _
theorem deg_yu (ys yg) : Deg 1 fun y => ext3 n d T ys y yg :=
  Deg.sum _ fun _ _ => Deg.sum _ fun u _ => Deg.sum _ fun _ _ => (((Deg.eqZ 8 u).const_mul _).mul_const _).mul_const _
theorem deg_yg (ys yu) : Deg 1 fun y => ext3 n d T ys yu y :=
  Deg.sum _ fun _ _ => Deg.sum _ fun _ _ => Deg.sum _ fun g _ => ((Deg.eqZ d g).const_mul _).mul_const _
theorem ext3_mix {j u g : ℕ} (hj : j < 2 ^ n) (hu : u < 2 ^ 8) (hg : g < 2 ^ d) :
    ext3 n d T (FrontProof.mix n j 0) (FrontProof.mix 8 u 0) (FrontProof.mix d g 0) = T j u g := by
  simp only [ext3, mul_assoc, ← mul_sum]
  rw [sum_eqZ_mix hj, show 256 = 2 ^ 8 from rfl, sum_eqZ_mix hu, sum_eqZ_mix hg]
/-- The true claims before the rounds on digits, and before those on coefficients. -/
def onDigits (n d : ℕ) (T T' : ℕ → ℕ → ℕ → G) (ys yu : ℕ → G) : G :=
  cube (fun y => ext3 n d T ys yu y * ext3 n d T' ys yu y) d 0
@[inherit_doc onDigits]
def onPlaces (n d : ℕ) (T T' : ℕ → ℕ → ℕ → G) (ys : ℕ → G) : G := cube (onDigits n d T T' ys) 8 0
theorem deg_onDigits (ys) : Deg 2 (onDigits n d T T' ys) := by
  unfold onDigits cube
  exact Deg.sum _ fun _ _ => (deg_yu _ _).mul (deg_yu _ _)
theorem deg_onPlaces : Deg 2 (onPlaces n d T T') := by
  unfold onPlaces onDigits cube
  exact Deg.sum _ fun _ _ => Deg.sum _ fun _ _ => (deg_ys _ _).mul (deg_ys _ _)
theorem cube_onPlaces : cube (onPlaces n d T T') n 0 =
    ∑ j ∈ range (2 ^ n), ∑ u ∈ range 256, ∑ g ∈ range (2 ^ d), T j u g * T' j u g := by
  unfold onPlaces onDigits cube
  refine sum_congr rfl fun j hj => sum_congr rfl fun u hu => sum_congr rfl fun g hg => ?_
  beta_reduce
  rw [ext3_mix (mem_range.1 hj) (mem_range.1 hu) (mem_range.1 hg), ext3_mix (mem_range.1 hj) (mem_range.1 hu) (mem_range.1 hg)]

variable {F : Type} [Field F] [Algebra (ZMod 8380417) F] [Algebra (ZMod p) G] (A : Flat.Ext F) (B : Flat.Ext G) (P : Pub) (L : Keys)
  (z : ℕ → ℕ → W) (ρ : G)
/-- The digits of the slots in use, a matrix as one polynomial, and what a digit adds to the digest at the point `ρ`. -/
def digits (j u g : ℕ) : G := P.cut.digit (Decode.blk (live P z j)) g u
@[inherit_doc digits]
def pair (i t : ℕ) : G := algebraMap _ G (L.mat 0 i t) + B.x * algebraMap _ G (L.mat 1 i t)
@[inherit_doc digits]
def lost (f : ℕ) : G := (P.cut.dropped f).2 * B.x ^ ((P.cut.dropped f).1.val + 2 * P.cut.cipher f) * ρ ^ (f % 16)
@[inherit_doc digits]
def factor (j u g : ℕ) : G :=
  (if j < P.s then B.x ^ (2 * (g / 16)) * ∑ t ∈ range 4096, pair B L (P.index j) t *
    if g % 16 + 16 * u + t < 4096 then ρ ^ (g % 16 + 16 * u + t) else -ρ ^ (g % 16 + 16 * u + t - 4096) else 0) -
  ∑ f ∈ range P.cut.errors, if P.rounded ∧ P.s + f / P.cut.fr = j ∧ f % P.cut.fr = g then ρ ^ (16 * u) * lost B P ρ f else 0
/-- The true value that the prover should send for the matrices. -/
def matOf (ys yu yg : ℕ → G) : G :=
  ∑ j ∈ range P.s, eqR P.n ys j * ∑ t ∈ range 4096, onShift ρ yu yg t * pair B L (P.index j) t

variable {A B P} in
theorem sums_right (hB : B.Ok p 4) (hP : P.Ok) (o : Mid F G) :
    ∑ y ∈ range (2 ^ (P.n + 2)), eqR (P.n + 2) (cat 4 (fun k => o.yu (4 + k)) o.ys) y *
      B.of (fun t => sums A B P L z o y (9 + t)) = ext3 P.n (4 + P.cut.lc) (digits P z) o.ys o.yu o.yg := by
  obtain ⟨-, c1, c2, -⟩ := cut_facts P
  rw [sum_congr rfl fun y _ => by rw [of_sums B (V := fun t => sums A B P L z o y (9 + t))
    (f := fun j l t => P.onSlots A B o (64 * j + l) (9 + t)) fun t _ => rfl]]
  refine (rows_sum P L z hP o.ys o.yu (fun π => ((List.range 108).find? fun i => planeAt i = π).elim 0 fun i =>
    ((2 ^ (i % P.cut.bd) : ℕ) : G) * eqZ (4 + P.cut.lc) o.yg (i / P.cut.bd))
    (fun l => B.of fun t => P.onSlots A B o l (9 + t)) fun l => ?_).trans ?_
  · have no (t : ℕ) : ¬ 9 + t < 9 := (Nat.le_add_right _ _).not_gt
    by_cases hx : l / 4 % 64 < 16 * groups P
    · rw [if_pos hx]
      unfold groups at hx
      cases e : (List.range 108).find? fun i => planeAt i = l % 4 + 4 * (l / 256) with
      | none => exact (of_zero B fun t _ => by simp only [Pub.onSlots, if_pos hx, if_neg (no t), e, Option.elim_none]).trans (by simp)
      | some i =>
        refine (of_scaled B (hB.2.2.1 _) (2 ^ (i % P.cut.bd)) fun t _ => by
          simp only [Pub.onSlots, if_pos hx, if_neg (no t), e, Option.elim_some, Nat.add_sub_cancel_left]; rfl).trans ?_
        simp only [Option.elim_some, eqR, eqZ]; ring
    · rw [if_neg hx]; exact of_zero B fun t _ => if_neg hx
  · refine sum_congr rfl fun j _ => sum_congr rfl fun u _ => ?_
    rw [digits_sum P.cut c1 c2, mul_sum]
    exact sum_congr rfl fun g _ => (mul_assoc _ _ _).symm

variable {P} in
/-- A sum over all places picks each error digit once. -/
theorem errors_sum (hP : P.Ok) (w : ℕ → ℕ → ℕ → G) (a : ℕ → ℕ → G) :
    ∑ j ∈ range (2 ^ P.n), ∑ u ∈ range 256, ∑ g ∈ range (2 ^ (4 + P.cut.lc)), w j u g * ∑ f ∈ range P.cut.errors,
      (if P.rounded ∧ P.s + f / P.cut.fr = j ∧ f % P.cut.fr = g then a u f else 0) =
    ∑ u ∈ range 256, ∑ f ∈ range P.cut.errors, if P.rounded then w (P.s + f / P.cut.fr) u (f % P.cut.fr) * a u f else 0 := by
  obtain ⟨-, -, -, c3, c4, c5, -⟩ := cut_facts P
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  simp only [mul_sum]
  rw [sum_congr rfl fun j _ => sum_comm, sum_comm]
  refine sum_congr rfl fun f hf => ?_
  cases hr : P.rounded
  · simp
  have lt : f / P.cut.fr < P.cut.es := Nat.div_lt_of_lt_mul ((mem_range.1 hf).trans_le c5)
  have sl : P.s + P.cut.es ≤ 2 ^ P.n := by have := hP.2.2.1; rwa [Pub.slots, hr] at this
  rw [sum_eq_single (P.s + f / P.cut.fr) (fun j _ ne => by simp [ne.symm]) (fun h => (h (mem_range.2 (by omega))).elim),
    sum_eq_single (f % P.cut.fr) (fun g _ ne => by simp [ne.symm])
      fun h => (h (mem_range.2 ((Nat.mod_lt _ c3).trans_le c4))).elim]
  simp
variable {P} in
theorem signers_sum (hP : P.Ok) (w : ℕ → ℕ → ℕ → G) (a : ℕ → ℕ → ℕ → G) :
    ∑ j ∈ range (2 ^ P.n), ∑ u ∈ range 256, ∑ g ∈ range (2 ^ (4 + P.cut.lc)), w j u g * (if j < P.s then a j u g else 0) =
    ∑ ci ∈ range (2 ^ P.cut.lc), ∑ j ∈ range P.s, ∑ v ∈ range 4096,
      w j (v / 16) (v % 16 + 16 * ci) * a j (v / 16) (v % 16 + 16 * ci) := by
  rw [← sum_subset (range_subset_range.2 (sizes hP).2.2.2.2.2.2) fun j _ hj => by simp [mt mem_range.2 hj], sum_comm (s := range (2 ^ _))]
  refine sum_congr rfl fun j hj => ?_
  rw [show 2 ^ (4 + P.cut.lc) = 16 * 2 ^ P.cut.lc by ring, sum_congr rfl fun u _ => sum_split _ _ _, sum_comm]
  refine sum_congr rfl fun ci _ => ?_
  rw [show 4096 = 16 * 256 from rfl, sum_split]
  refine sum_congr rfl fun u _ => sum_congr rfl fun g hg => ?_
  have := mem_range.1 hg
  rw [if_pos (mem_range.1 hj), show (g + 16 * u) / 16 = u by omega, show (g + 16 * u) % 16 = g by omega]

variable {P} in
/-- With the true value for the matrices, the verifier's factor is the extension of the true factors. -/
theorem factor_ext (hP : P.Ok) (ys yu yg : ℕ → G) : ext3 P.n (4 + P.cut.lc) (factor B P L ρ) ys yu yg =
    (∑ ci ∈ range (2 ^ P.cut.lc), eqR P.cut.lc (fun k => yg (4 + k)) ci * B.x ^ (2 * ci)) * matOf B P L ρ ys yu yg -
    (∑ u ∈ range 256, eqR 8 yu u * ρ ^ (16 * u)) * ∑ f ∈ range P.cut.errors, if P.rounded then
      eqR P.n ys (P.s + f / P.cut.fr) * eqR (4 + P.cut.lc) yg (f % P.cut.fr) * (P.cut.dropped f).2 *
        B.x ^ ((P.cut.dropped f).1.val + 2 * P.cut.cipher f) * ρ ^ (f % 16) else 0 := by
  simp only [ext3, factor, mul_sub, sum_sub_distrib]
  rw [signers_sum hP, errors_sum hP, sum_mul, sum_mul]
  congr 1
  · refine sum_congr rfl fun ci _ => ?_
    rw [matOf, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [onShift, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => sum_congr rfl fun v hv => ?_
    have hv := mem_range.1 hv
    have e1 := eqZ_two 4 P.cut.lc yg ci (show v % 16 < 2 ^ 4 by omega)
    have e2 := eqZ_cat 4 8 yg yu (v / 16) (show v % 16 < 2 ^ 4 by omega)
    rw [show v % 16 + 2 ^ 4 * (v / 16) = v by omega] at e2
    rw [show (v % 16 + 16 * ci) / 16 = ci by omega, show (v % 16 + 16 * ci) % 16 + 16 * (v / 16) = v by omega,
      show eqZ (4 + P.cut.lc) yg (v % 16 + 16 * ci) = _ from e1, show eqR 12 (cat 4 yg yu) v = _ from e2]
    simp only [eqR, eqZ]; ring
  · refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun f _ => ?_
    split_ifs
    · simp only [lost, eqR, eqZ]; ring
    · simp

/-- The gap of the digest at coefficient `v` of half `h` of ciphertext `ci`. -/
def gap (ci : ℕ) (h : Fin 2) (v : ℕ) : ZMod p := P.shown ci h v + (∑ f ∈ range P.cut.errors,
    if P.rounded ∧ P.cut.cipher f = ci ∧ (P.cut.dropped f).1 = h ∧ f % 16 = v % 16 then
      (P.cut.dropped f).2 * P.cut.digit (Decode.blk (z (P.s + f / P.cut.fr))) (f % P.cut.fr) (v / 16) else 0 : ℤ) -
  ∑ j ∈ range P.s, ∑ t ∈ range 4096, L.mat h (P.index j) t *
    let d (a : ℕ) := P.cut.digit (Decode.blk (z j)) (a % 16 + 16 * ci) (a / 16)
    (if t ≤ v then d (v - t) else -d (v + 4096 - t) : ℤ)
variable {P} in
theorem start_eq (hP : P.Ok) : ∑ ci ∈ range (2 ^ P.cut.lc), B.x ^ (2 * ci) * ∑ v ∈ range 4096,
      ρ ^ v * (algebraMap _ G (P.shown ci 0 v) + B.x * algebraMap _ G (P.shown ci 1 v)) -
    cube (onPlaces P.n (4 + P.cut.lc) (factor B P L ρ) (digits P z)) P.n 0 = ∑ v ∈ range 4096, ρ ^ v *
      ∑ ci ∈ range (2 ^ P.cut.lc), B.x ^ (2 * ci) * (algebraMap _ G (gap P L z ci 0 v) + B.x * algebraMap _ G (gap P L z ci 1 v)) := by
  obtain ⟨-, -, -, -, -, c5, c6⟩ := cut_facts P
  have signers (ci : ℕ) : ∑ j ∈ range P.s, ∑ v ∈ range 4096, digits P z j (v / 16) (v % 16 + 16 * ci) *
      (B.x ^ (2 * ((v % 16 + 16 * ci) / 16)) * ∑ t ∈ range 4096, pair B L (P.index j) t *
        if (v % 16 + 16 * ci) % 16 + 16 * (v / 16) + t < 4096 then ρ ^ ((v % 16 + 16 * ci) % 16 + 16 * (v / 16) + t)
        else -ρ ^ ((v % 16 + 16 * ci) % 16 + 16 * (v / 16) + t - 4096)) =
      ∑ v ∈ range 4096, ρ ^ v * (B.x ^ (2 * ci) * ∑ j ∈ range P.s, ∑ t ∈ range 4096, pair B L (P.index j) t *
        let d (a : ℕ) := P.cut.digit (Decode.blk (z j)) (a % 16 + 16 * ci) (a / 16)
        ((if t ≤ v then d (v - t) else -d (v + 4096 - t) : ℤ) : G)) := by
    simp only [mul_sum]
    rw [sum_comm (s := range 4096)]
    refine sum_congr rfl fun j hj => ?_
    rw [sum_comm, sum_comm (s := range 4096) (t := range 4096) (f := fun v t => ρ ^ v * _)]
    refine sum_congr rfl fun t ht => ?_
    have := congrArg (B.x ^ (2 * ci) * pair B L (P.index j) t * ·) (rotate ρ (mem_range.1 ht) fun a =>
      (P.cut.digit (Decode.blk (z j)) (a % 16 + 16 * ci) (a / 16) : G))
    simp only [mul_sum] at this
    refine Eq.trans (sum_congr rfl fun v _ => ?_) (this.trans (sum_congr rfl fun v _ => ?_))
    · rw [digits, live_eq P z ((mem_range.1 hj).trans_le (Nat.le_add_right _ _)), show (v % 16 + 16 * ci) / 16 = ci by omega,
        show (v % 16 + 16 * ci) % 16 + 16 * (v / 16) = v by omega]; ring
    · split_ifs <;> push_cast <;> ring
  have spares : ∑ u ∈ range 256, ∑ f ∈ range P.cut.errors, (if P.rounded then digits P z (P.s + f / P.cut.fr) u (f % P.cut.fr) *
      (ρ ^ (16 * u) * lost B P ρ f) else 0) = ∑ v ∈ range 4096, ρ ^ v * ∑ ci ∈ range (2 ^ P.cut.lc), B.x ^ (2 * ci) *
        ∑ f ∈ range P.cut.errors, ∑ h : Fin 2, B.x ^ h.val * ((if P.rounded ∧ P.cut.cipher f = ci ∧ (P.cut.dropped f).1 = h ∧
          f % 16 = v % 16 then (P.cut.dropped f).2 * P.cut.digit (Decode.blk (z (P.s + f / P.cut.fr))) (f % P.cut.fr) (v / 16)
          else 0 : ℤ) : G) := by
    rw [show 4096 = 16 * 256 from rfl, sum_split]
    refine sum_congr rfl fun u _ => ?_
    simp only [mul_sum (s := range _)]
    rw [sum_congr (s₁ := range 16) rfl fun g _ => sum_comm, sum_comm (s := range 16)]
    refine sum_congr rfl fun f hf => ?_
    cases hr : P.rounded
    · simp
    have hf := mem_range.1 hf
    have lt : f / P.cut.fr < P.cut.es := Nat.div_lt_of_lt_mul (hf.trans_le c5)
    rw [sum_eq_single (f % 16) (fun g hg ne => by
        have := mem_range.1 hg
        simp [show ¬ f % 16 = g % 16 by omega]) (fun h => (h (mem_range.2 (by omega))).elim),
      sum_eq_single (s := range _) (P.cut.cipher f) (fun g _ ne => by simp [ne.symm]) (fun h => (h (mem_range.2 (c6 f hf))).elim),
      sum_eq_single (P.cut.dropped f).1 (fun g _ ne => by simp [ne.symm]) (by simp), digits,
      live_eq P z (by rw [Pub.slots, hr]; exact Nat.add_lt_add_left lt _), show (f % 16 + 16 * u) / 16 = u by omega,
      show (f % 16 + 16 * u) % 16 = f % 16 by omega]
    simp [lost]
    ring
  rw [cube_onPlaces]
  simp only [factor, mul_comm _ (digits P z _ _ _), mul_sub, sum_sub_distrib]
  rw [signers_sum hP, errors_sum hP, spares, sum_congr rfl fun ci _ => signers ci, sum_comm (f := fun ci v => ρ ^ v * _)]
  rw [sum_congr (s₁ := range (2 ^ _)) rfl fun ci _ => mul_sum _ _ _, sum_comm (s := range (2 ^ _)), ← sum_sub_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun ci _ => ?_
  simp only [gap, pair, map_sub, map_add, map_sum, map_mul, map_intCast, Int.cast_sum, Fin.sum_univ_two, sum_add_distrib,
    add_mul, mul_assoc, ← mul_sum, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul]
  ring
theorem opens_iff : P.Opens L z ↔ ∀ ci < 2 ^ P.cut.lc, ∀ h, ∀ v < 4096, gap P L z ci h v = 0 := by
  simp only [Pub.Opens, gap, sub_eq_zero]

/-- The true claim of the rounds on the high bits of a coefficient. -/
def onHalves (ys yu yg ph : ℕ → G) : G := ∑ j ∈ range P.s, eqR P.n ys j * ∑ l ∈ range 64,
  (∑ h ∈ range 64, eqR 6 ph h * onShift ρ yu yg (l + 64 * h)) * ∑ c ∈ range 64, eqR 6 ph c * pair B L (P.index j) (64 * c + l)
theorem deg_onHalves (ys yu yg : ℕ → G) : Deg 2 (onHalves B P L ρ ys yu yg) :=
  Deg.sum _ fun _ _ => (Deg.sum _ fun _ _ => (Deg.sum _ fun h _ => (Deg.eqZ 6 h).mul_const _).mul
    (Deg.sum _ fun c _ => (Deg.eqZ 6 c).mul_const _)).const_mul _
theorem cube_onHalves (ys yu yg : ℕ → G) : cube (onHalves B P L ρ ys yu yg) 6 0 = matOf B P L ρ ys yu yg := by
  rw [cube, matOf]
  simp only [onHalves]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum, show 4096 = 64 * 2 ^ 6 from rfl, sum_split]
  refine congrArg _ (sum_congr rfl fun h hh => sum_congr rfl fun l _ => ?_)
  rw [show ∑ k ∈ range 64, eqR 6 (FrontProof.mix 6 h 0) k * onShift ρ yu yg (l + 64 * k) = _ from sum_eqZ_mix (mem_range.1 hh) _ _,
    show ∑ k ∈ range 64, eqR 6 (FrontProof.mix 6 h 0) k * pair B L (P.index j) (64 * k + l) = _ from sum_eqZ_mix (mem_range.1 hh) _ _,
    add_comm l]

end Aggregate.Registered
