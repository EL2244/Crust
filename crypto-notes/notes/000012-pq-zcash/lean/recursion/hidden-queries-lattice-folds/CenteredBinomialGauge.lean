import Mathlib
/-! Lemmas 2 to 4: a random combination with centered binomial (CBD) coefficients keeps half the size
of a given term with probability at least 1/2; the chain of inequalities in a merge; the algebra of pointers.
A `coin` here is a challenge, and a `link` is a tie. -/
open Finset
namespace MergeNormChain

/-- A gauge: subadditive and even (no homogeneity: the centred norm mod q has none). -/
structure Gauge (G : Type*) [AddCommGroup G] where
  N : G → ℝ
  zero : N 0 = 0
  add_le : ∀ x y, N (x + y) ≤ N x + N y
  neg : ∀ x, N (-x) = N x

/-- CBD as a - a' for two fair bits: values -1,0,0,1. -/
def cbd (p : Bool × Bool) : ℤ := (if p.1 then 1 else 0) - (if p.2 then 1 else 0)

theorem cbd_law : (univ.filter fun p => cbd p = 0).card = 2 ∧
    (univ.filter fun p => cbd p = 1).card = 1 ∧ (univ.filter fun p => cbd p = -1).card = 1 := by
  decide

def flipFirst (p : Bool × Bool) : Bool × Bool := (!p.1, p.2)
theorem cbd_flip (p : Bool × Bool) : cbd (flipFirst p) = cbd p + 1 ∨ cbd p = cbd (flipFirst p) + 1 := by
  revert p; decide

variable {G : Type*} [AddCommGroup G] (g : Gauge G)

theorem not_both (y v : G) (h1 : g.N y < g.N v / 2) (h2 : g.N (y + v) < g.N v / 2) : False := by
  have h := g.add_le (y + v) (-y)
  rw [g.neg, show y + v + -y = v by abel] at h
  linarith

theorem flip_not_bad (x0 v : G) (p : Bool × Bool) (h1 : g.N (x0 + cbd p • v) < g.N v / 2)
    (h2 : g.N (x0 + cbd (flipFirst p) • v) < g.N v / 2) : False := by
  rcases cbd_flip p with h | h
  · rw [h, add_smul, one_smul, ← add_assoc] at h2; exact not_both g _ _ h1 h2
  · rw [h, add_smul, one_smul, ← add_assoc] at h1; exact not_both g _ _ h2 h1

theorem half_of_invol {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] (σ : Ω → Ω)
    (hσ : Function.Injective σ) (h : ∀ ω, P ω → ¬ P (σ ω)) :
    2 * (univ.filter P).card ≤ Fintype.card Ω := by
  have h1 : (univ.filter P).card ≤ (univ.filter fun ω => ¬ P ω).card :=
    card_le_card_of_injOn σ (fun ω hω => by
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hω ⊢; exact h ω hω) hσ.injOn
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset Ω)) P
  rw [card_univ] at h2; omega

theorem flipFirst_inv : Function.Involutive flipFirst := by intro p; simp [flipFirst]

open Classical in
/-- One CBD row over a window of items v_h with any offset; h0 the tracked item. -/
theorem cbd_halve_row {W : Type*} [Fintype W] (x0 : G) (v : W → G) (h0 : W) :
    2 * (univ.filter fun r : W → Bool × Bool =>
      g.N (x0 + ∑ h, cbd (r h) • v h) < g.N (v h0) / 2).card ≤ 4 ^ Fintype.card W := by
  have key : ∀ r : W → Bool × Bool, x0 + ∑ h, cbd (r h) • v h =
      (x0 + ∑ h ∈ univ.erase h0, cbd (r h) • v h) + cbd (r h0) • v h0 := by
    intro r; rw [add_assoc, sum_erase_add _ _ (mem_univ h0)]
  have inv : Function.Involutive
      (fun r : W → Bool × Bool => Function.update r h0 (flipFirst (r h0))) := by
    intro r; simp [flipFirst_inv (r h0)]
  have := half_of_invol (fun r : W → Bool × Bool =>
      g.N (x0 + ∑ h, cbd (r h) • v h) < g.N (v h0) / 2) _ inv.injective (fun r h1 h2 => by
    rw [key] at h1 h2
    have e : ∑ h ∈ univ.erase h0, cbd (Function.update r h0 (flipFirst (r h0)) h) • v h
        = ∑ h ∈ univ.erase h0, cbd (r h) • v h :=
      sum_congr rfl fun h hh => by rw [Function.update_of_ne (ne_of_mem_erase hh)]
    rw [e, Function.update_self] at h2
    exact flip_not_bad g _ _ _ h1 h2)
  simpa using this

open Classical in
/-- t lanes: Psi uniform in CBD^{t x W}; all lanes lose half of |v_h0| with mass at most 2^-t. -/
theorem cbd_halve_lanes {W : Type*} [Fintype W] (t : ℕ) (x0 : Fin t → G) (v : W → G) (h0 : W) :
    2 ^ t * (univ.filter fun Ψ : Fin t → W → Bool × Bool =>
      ∀ l, g.N (x0 l + ∑ h, cbd (Ψ l h) • v h) < g.N (v h0) / 2).card
      ≤ Fintype.card (Fin t → W → Bool × Bool) := by
  have e : (univ.filter fun Ψ : Fin t → W → Bool × Bool =>
      ∀ l, g.N (x0 l + ∑ h, cbd (Ψ l h) • v h) < g.N (v h0) / 2) =
      Fintype.piFinset fun l => univ.filter fun r : W → Bool × Bool =>
        g.N (x0 l + ∑ h, cbd (r h) • v h) < g.N (v h0) / 2 := by
    ext Ψ; simp [Fintype.mem_piFinset]
  rw [e, Fintype.card_piFinset]
  calc _ = ∏ l : Fin t, 2 * (univ.filter fun r : W → Bool × Bool =>
        g.N (x0 l + ∑ h, cbd (r h) • v h) < g.N (v h0) / 2).card := by
        rw [prod_mul_distrib]; simp
    _ ≤ ∏ _l : Fin t, 4 ^ Fintype.card W :=
        prod_le_prod' fun l _ => cbd_halve_row g (x0 l) v h0
    _ = _ := by simp

/-! the centred norm mod q -/
def cn {q : ℕ} {ι : Type*} [Fintype ι] (x : ι → ZMod q) : ℕ :=
  univ.sup fun i => (x i).valMinAbs.natAbs

theorem cn_add {q : ℕ} {ι : Type*} [Fintype ι] (x y : ι → ZMod q) : cn (x + y) ≤ cn x + cn y := by
  apply Finset.sup_le; intro i _
  have h1 : (x i).valMinAbs.natAbs ≤ cn x :=
    le_sup (f := fun i => (x i).valMinAbs.natAbs) (mem_univ i)
  have h2 : (y i).valMinAbs.natAbs ≤ cn y :=
    le_sup (f := fun i => (y i).valMinAbs.natAbs) (mem_univ i)
  have h3 := ZMod.natAbs_valMinAbs_add_le (x i) (y i)
  have h4 := Int.natAbs_add_le (x i).valMinAbs (y i).valMinAbs
  simp only [Pi.add_apply]; omega

/-- largest centred coefficient mod q, any modulus q, any finite set of coefficients. -/
def centred (q : ℕ) (ι : Type*) [Fintype ι] : Gauge (ι → ZMod q) where
  N x := cn x
  zero := by simp [cn]
  add_le x y := by exact_mod_cast cn_add x y
  neg x := by simp [cn, ZMod.natAbs_valMinAbs_neg]

theorem cn_le_half {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι] (x : ι → ZMod q) : 2 * cn x ≤ q := by
  have : cn x ≤ q / 2 := Finset.sup_le fun i _ => ZMod.natAbs_valMinAbs_le (x i)
  omega

theorem natAbs_cast {q : ℕ} [NeZero q] (z : ℤ) (h : 2 * z.natAbs ≤ q) :
    ((z : ZMod q)).valMinAbs.natAbs = z.natAbs := by
  have pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  rcases Int.natAbs_eq z with e | e
  · have : (z : ZMod q).valMinAbs = z := by
      rw [ZMod.valMinAbs_spec]; refine ⟨rfl, ?_, ?_⟩ <;> omega
    rw [this]
  · have : ((-z : ℤ) : ZMod q).valMinAbs = -z := by
      rw [ZMod.valMinAbs_spec]; refine ⟨rfl, ?_, ?_⟩ <;> omega
    rw [← ZMod.natAbs_valMinAbs_neg, ← Int.cast_neg, this, Int.natAbs_neg]

/-- no wrap: |k x| = k |x| when 2 k |x| ≤ q. -/
theorem cn_nsmul {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι] (x : ι → ZMod q) (k : ℕ)
    (h : 2 * (k * cn x) ≤ q) : cn (k • x) = k * cn x := by
  have e : ∀ i, ((k • x) i).valMinAbs.natAbs = k * (x i).valMinAbs.natAbs := by
    intro i
    have h1 : (x i).valMinAbs.natAbs ≤ cn x :=
      le_sup (f := fun i => (x i).valMinAbs.natAbs) (mem_univ i)
    have h2 := Nat.mul_le_mul_left k h1
    have h3 : (k • x) i = (((k : ℤ) * (x i).valMinAbs : ℤ) : ZMod q) := by simp
    have h4 : ((k : ℤ) * (x i).valMinAbs).natAbs = k * (x i).valMinAbs.natAbs := by
      simp [Int.natAbs_mul]
    rw [h3, natAbs_cast _ (by omega), h4]
  unfold cn
  simp only [e]
  exact (Finset.mul_sup₀ _ _ _).symm

/-- Planting scale: ka = floor(q/2|x|) ≥ 1 and X = |ka x| = ka |x| > q/4. -/
theorem kappa_scale {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι] (x : ι → ZMod q) (hx : 0 < cn x) :
    1 ≤ q / (2 * cn x) ∧ cn ((q / (2 * cn x)) • x) = q / (2 * cn x) * cn x ∧
      q < 4 * (q / (2 * cn x) * cn x) := by
  have h1 : 1 ≤ q / (2 * cn x) := Nat.div_pos (cn_le_half x) (by omega)
  have h2 := Nat.div_mul_le_self q (2 * cn x)
  have h3 := Nat.lt_mul_div_succ q (show 0 < 2 * cn x by omega)
  refine ⟨h1, cn_nsmul x _ (by nlinarith), by nlinarith⟩

/-! ## Doomed stays doomed: deterministic part -/
theorem Gauge.nonneg (x : G) : 0 ≤ g.N x := by
  have h := g.add_le x (-x); rw [add_neg_cancel, g.zero, g.neg] at h; linarith
theorem Gauge.sub_ge (x y : G) : g.N x ≤ g.N (x - y) + g.N y := by
  have h := g.add_le (x - y) y; rwa [sub_add_cancel] at h
theorem Gauge.sum_le {ι : Type*} (s : Finset ι) (f : ι → G) :
    g.N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g.N (f i) :=
  le_sum_of_subadditive g.N g.zero.le g.add_le s f
theorem Gauge.nsmul_le (n : ℕ) (x : G) : g.N (n • x) ≤ n * g.N x := by
  have := g.sum_le (range n) fun _ => x
  simpa using this

/-- parameters of the merge. -/
structure Par where
  (b k a μd μ : ℕ)
  (Λ Y : ℝ)
  ha : 2 ≤ a
  hk : 1 ≤ k
  hΛ : 0 ≤ Λ
  hY : 0 ≤ Y

def Par.bh (P : Par) : ℝ := ∑ i ∈ range P.k, (P.b : ℝ) ^ i
def Par.bt (P : Par) : ℝ := 2 ^ (P.μ + 2) * P.bh * P.Y
theorem Par.bh_ge (P : Par) : 1 ≤ P.bh := by
  have := single_le_sum (f := fun i => (P.b : ℝ) ^ i) (s := range P.k) (fun i _ => by positivity)
    (mem_range.2 P.hk)
  simpa [Par.bh] using this

theorem recomp (P : Par) (φ : ℕ → G) (B : ℝ) (h : ∀ i < P.k, g.N (φ i) ≤ B) :
    g.N (∑ i ∈ range P.k, P.b ^ i • φ i) ≤ P.bh * B := by
  unfold Par.bh; rw [sum_mul]
  refine (g.sum_le _ _).trans (sum_le_sum fun i hi => (g.nsmul_le _ _).trans ?_)
  push_cast
  exact mul_le_mul_of_nonneg_left (h i (mem_range.1 hi)) (by positivity)

/-- x recomposes from the digit-column phases of an unbroken link. -/
def Unbroken (P : Par) (x : G) : Prop :=
  ∃ φ : ℕ → G, x = ∑ i ∈ range P.k, P.b ^ i • φ i ∧ ∀ i < P.k, g.N (φ i) ≤ P.Λ
theorem Unbroken.le {P : Par} {x : G} (h : Unbroken g P x) : g.N x ≤ P.bh * P.Λ := by
  obtain ⟨φ, rfl, h⟩ := h; exact recomp g P φ _ h

/-- D -> (D-s)/a for n steps ends at least at D/a^n - s(1-a^-n), a ≥ 2. -/
theorem recur (D : ℕ → ℝ) (a s : ℝ) (ha : 2 ≤ a) (hs : 0 ≤ s) (n : ℕ)
    (h : ∀ i < n, D i ≤ s + a * D (i + 1)) : D 0 + s ≤ a ^ n * (D n + s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih fun i hi => h i (by omega)
    have h2 := h n (by omega)
    have h3 : D n + s ≤ a * (D (n + 1) + s) := by nlinarith
    have h4 : (0:ℝ) ≤ a ^ n := by positivity
    calc _ ≤ a ^ n * (D n + s) := h1
      _ ≤ a ^ n * (a * (D (n + 1) + s)) := mul_le_mul_of_nonneg_left h3 h4
      _ = _ := by ring

/-- A false-row run from defect De with no link broken and no coin in the bad set of Lemma 2 (cbd_halve_row).
All readings are arbitrary group elements. Step i down has the parts in used i, at most a of them. -/
structure RunFalseRow (P : Par) (De : G) where
  (d u r : ℕ → G)
  part : ℕ → Fin P.a → G
  used : ℕ → Finset (Fin P.a)
  start : d 0 = De
  downLink : ∀ i < P.μd, Unbroken g P (d i - ∑ j ∈ used i, part i j)
  keepMax : ∀ i < P.μd, ∀ j ∈ used i, g.N (part i j) ≤ g.N (d (i + 1))
  turn : u 0 = d P.μd
  reask : ∀ i < P.μ, Unbroken g P (u i - r i)
  coin : ∀ i < P.μ, g.N (r i) / 2 ≤ g.N (u (i + 1))
  last : Unbroken g P (u P.μ)

/-- A long-cell run from reading ξ; e i is the scaled size of the error restricted to the current set. -/
structure RunLongCell (P : Par) (ξ : G) (e0 : ℝ) where
  (col d u r : ℕ → G)
  part : ℕ → Fin P.a → G
  used : ℕ → Finset (Fin P.a)
  e : ℕ → ℝ
  epart : ℕ → Fin P.a → ℝ
  thY : G
  digits : ξ = ∑ i ∈ range P.k, P.b ^ i • col i
  pick : ∀ i < P.k, g.N (col i) ≤ g.N (d 0)
  estart : e 0 ≤ e0
  eadd : ∀ i < P.μd, ∑ j ∈ used i, epart i j ≤ e i
  downLink : ∀ i < P.μd, g.N (d i - ∑ j ∈ used i, part i j) ≤ P.Λ
  keepMax : ∀ i < P.μd, ∀ j ∈ used i, g.N (part i j) - epart i j * (2 ^ P.μ * P.Y)
    ≤ g.N (d (i + 1)) - e (i + 1) * (2 ^ P.μ * P.Y)
  turn : u 0 = d P.μd
  reask : ∀ i < P.μ, g.N (u i - r i) ≤ P.Λ
  coin : ∀ i < P.μ, g.N (r i) / 2 ≤ g.N (u (i + 1))
  check : g.N thY ≤ e P.μd * P.Y
  last : g.N (u P.μ - thY) ≤ P.Λ

lemma parts_le {a : ℕ} (s : Finset (Fin a)) (x : ℝ) : ∑ _j ∈ s, x ≤ a * max x 0 := by
  have : (s.card : ℝ) ≤ a := by exact_mod_cast (card_le_univ s).trans (Fintype.card_fin a).le
  rw [sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (le_max_left x 0) (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right this (le_max_right _ _))

theorem false_row_bound (P : Par) (De : G) (R : RunFalseRow g P De) :
    g.N De ≤ 2 ^ (P.μ + 1) * P.bh * (P.a : ℝ) ^ P.μd * P.Λ := by
  have hs : 0 ≤ P.bh * P.Λ := mul_nonneg (by linarith [P.bh_ge]) P.hΛ
  have ha : (2:ℝ) ≤ P.a := by exact_mod_cast P.ha
  have h1 := recur (fun i => g.N (R.d i)) P.a _ ha hs P.μd fun i hi => by
    have a1 := g.sub_ge (R.d i) (∑ j ∈ R.used i, R.part i j)
    have a2 := (R.downLink i hi).le
    have a3 := (g.sum_le (R.used i) (R.part i)).trans (sum_le_sum (R.keepMax i hi))
    have a4 := parts_le (R.used i) (g.N (R.d (i + 1)))
    rw [max_eq_left (g.nonneg _)] at a4
    linarith
  have h2 := recur (fun i => g.N (R.u i)) 2 _ le_rfl hs P.μ fun i hi => by
    have a1 := g.sub_ge (R.u i) (R.r i)
    have a2 := (R.reask i hi).le
    have a3 := R.coin i hi
    linarith
  have h3 := R.last.le
  simp only [R.start, R.turn] at h1 h2
  have h4 : g.N (R.d P.μd) + P.bh * P.Λ ≤ 2 ^ P.μ * (2 * (P.bh * P.Λ)) :=
    h2.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have h5 := h1.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
  have : (P.a:ℝ) ^ P.μd * (2 ^ P.μ * (2 * (P.bh * P.Λ)))
    = 2 ^ (P.μ + 1) * P.bh * (P.a : ℝ) ^ P.μd * P.Λ := by ring
  linarith

theorem long_cell_bound (P : Par) (ξ : G) (e0 : ℝ) (R : RunLongCell g P ξ e0) :
    g.N ξ ≤ e0 * P.bt / 4 + 2 ^ (P.μ + 1) * P.bh * (P.a : ℝ) ^ P.μd * P.Λ := by
  have hb := P.bh_ge
  have hΛ := P.hΛ
  have hY := P.hY
  have hZ : (0:ℝ) ≤ 2 ^ P.μ * P.Y := by positivity
  have ha : (2:ℝ) ≤ P.a := by exact_mod_cast P.ha
  have h0 : g.N ξ ≤ P.bh * g.N (R.d 0) := by
    have := recomp g P R.col _ R.pick
    rwa [← R.digits] at this
  have h1 := recur (fun i => max (g.N (R.d i) - R.e i * (2 ^ P.μ * P.Y)) 0) P.a _ ha hΛ P.μd fun i hi => by
    have a1 := g.sub_ge (R.d i) (∑ j ∈ R.used i, R.part i j)
    have a2 := R.downLink i hi
    have a3 := g.sum_le (R.used i) (R.part i)
    have a4 := (sum_le_sum (R.keepMax i hi)).trans (parts_le _ _)
    have a5 := mul_le_mul_of_nonneg_right (R.eadd i hi) hZ
    rw [sum_sub_distrib, ← sum_mul] at a4
    exact max_le (by linarith) (by positivity)
  have h2 := recur (fun i => g.N (R.u i)) 2 _ le_rfl hΛ P.μ fun i hi => by
    have a1 := g.sub_ge (R.u i) (R.r i)
    have a2 := R.reask i hi
    have a3 := R.coin i hi
    linarith
  have h3 : g.N (R.u P.μ) + P.Λ ≤ 2 * P.Λ + R.e P.μd * P.Y := by
    have := g.sub_ge (R.u P.μ) R.thY
    linarith [R.last, R.check]
  simp only [R.turn] at h1 h2
  have h4 : max (g.N (R.d P.μd) - R.e P.μd * (2 ^ P.μ * P.Y)) 0 + P.Λ ≤ 2 ^ P.μ * (2 * P.Λ) := by
    have := h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    have : (1:ℝ) ≤ 2 ^ P.μ := one_le_pow₀ (by norm_num)
    rw [← le_sub_iff_add_le]
    exact max_le (by nlinarith) (by nlinarith)
  have h5 := h1.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
  have h6 := mul_le_mul_of_nonneg_right R.estart hZ
  have h7 : g.N (R.d 0) ≤ e0 * (2 ^ P.μ * P.Y) + (P.a:ℝ) ^ P.μd * (2 ^ P.μ * (2 * P.Λ)) := by
    linarith [le_max_left (g.N (R.d 0) - R.e 0 * (2 ^ P.μ * P.Y)) 0]
  refine (h0.trans (mul_le_mul_of_nonneg_left h7 (by linarith))).trans (le_of_eq ?_)
  unfold Par.bt; ring

/-- Modulo q: x is the phase of a doomed child (|x| > N' bt), ka = floor(q/2|x|).
Under q ≥ 2^(μ+5) bh a^μd Λ there is no run without a broken link or a
bad coin, in either case. -/
theorem fold_no_break {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι] (P : Par) (N' : ℝ) (hN : 0 ≤ N')
    (x De : ι → ZMod q) (bad : N' * P.bt < cn x)
    (nowrap : 2 ^ (P.μ + 5) * P.bh * (P.a : ℝ) ^ P.μd * P.Λ ≤ q) :
    let ka := q / (2 * cn x)
    let X : ℝ := cn (ka • x)
    (X / 2 < cn De → IsEmpty (RunFalseRow (centred q ι) P De)) ∧
    (¬ X / 2 < cn De → IsEmpty (RunLongCell (centred q ι) P (De + ka • x) (ka * N'))) := by
  intro ka X
  have hb := P.bh_ge
  have hΛ := P.hΛ
  have hY := P.hY
  have hbt : 0 ≤ P.bt := by unfold Par.bt; positivity
  have hx : 0 < cn x := by
    have : (0:ℝ) < cn x := lt_of_le_of_lt (mul_nonneg hN hbt) bad
    exact_mod_cast this
  obtain ⟨k1, k2, k3⟩ := kappa_scale x hx
  have hX : X = ka * (cn x : ℝ) := by simp only [X, ka, k2]; push_cast; rfl
  have hq : (q:ℝ) < 4 * X := by rw [hX]; exact_mod_cast k3
  have hk : (1:ℝ) ≤ ka := by exact_mod_cast k1
  have e : (2:ℝ) ^ (P.μ + 5) * P.bh * (P.a : ℝ) ^ P.μd * P.Λ
      = 16 * (2 ^ (P.μ + 1) * P.bh * (P.a : ℝ) ^ P.μd * P.Λ) := by ring
  have p : (0:ℝ) ≤ 2 ^ (P.μ + 1) * P.bh * (P.a : ℝ) ^ P.μd * P.Λ := by positivity
  refine ⟨fun h => ⟨fun R => ?_⟩, fun h => ⟨fun R => ?_⟩⟩
  · have := false_row_bound _ P De R
    change (cn De : ℝ) ≤ _ at this
    linarith
  · have h1 := long_cell_bound _ P _ _ R
    have h2 := (centred q ι).add_le (De + ka • x) (-De)
    rw [Gauge.neg, show De + ka • x + -De = ka • x by abel] at h2
    change X ≤ _ + (cn De : ℝ) at h2
    have h3 : (ka:ℝ) * (N' * P.bt) < ka * (cn x : ℝ) := mul_lt_mul_of_pos_left bad (by linarith)
    have h4 : (ka:ℝ) * N' * P.bt = ka * (N' * P.bt) := by ring
    push Not at h
    linarith

/-- Runs exist, and a lie can lose the factor a at each step down and 2 at each step up: from any x of size at
most Λ there are runs that start at a^μd 2^μ x. So the factor a^μd 2^μ Λ in the no-wrap condition is needed. -/
theorem runFalseRow_exists (P : Par) (x : G) (hx : g.N x ≤ P.Λ) :
    Nonempty (RunFalseRow g P ((P.a ^ P.μd * 2 ^ P.μ) • x)) := by
  have z : ∀ y, g.N y ≤ P.Λ → Unbroken g P y := fun y hy =>
    ⟨fun i => if i = 0 then y else 0, by
      rw [sum_eq_single 0 (fun i _ h => by simp [h]) (fun h => absurd (mem_range.2 P.hk) h)]; simp,
      fun i _ => by by_cases h : i = 0 <;> simp [h, hy, g.zero, P.hΛ]⟩
  have z0 : Unbroken g P 0 := z 0 (by rw [g.zero]; exact P.hΛ)
  refine ⟨⟨fun i => (P.a ^ (P.μd - i) * 2 ^ P.μ) • x, fun i => 2 ^ (P.μ - i) • x, fun i => 2 ^ (P.μ - i) • x,
    fun i _ => (P.a ^ (P.μd - (i + 1)) * 2 ^ P.μ) • x, fun _ => univ, rfl, fun i hi => ?_,
    fun _ _ _ _ => le_rfl, by simp, fun _ _ => by simpa using z0, fun i hi => ?_, by simpa using z x hx⟩⟩
  · rw [sum_const, card_univ, Fintype.card_fin, smul_smul, ← mul_assoc, ← pow_succ',
      show P.μd - (i + 1) + 1 = P.μd - i by omega, sub_self]
    exact z0
  · have := g.nsmul_le 2 (2 ^ (P.μ - (i + 1)) • x)
    rw [smul_smul, ← pow_succ', show P.μ - (i + 1) + 1 = P.μ - i by omega] at this
    push_cast at this; linarith

theorem runLongCell_exists (P : Par) (x : G) (hx : g.N x ≤ P.Λ) :
    Nonempty (RunLongCell g P ((P.a ^ P.μd * 2 ^ P.μ) • x) 0) := by
  refine ⟨⟨fun i => if i = 0 then (P.a ^ P.μd * 2 ^ P.μ) • x else 0,
    fun i => (P.a ^ (P.μd - i) * 2 ^ P.μ) • x, fun i => 2 ^ (P.μ - i) • x, fun i => 2 ^ (P.μ - i) • x,
    fun i _ => (P.a ^ (P.μd - (i + 1)) * 2 ^ P.μ) • x, fun _ => univ, fun _ => 0, fun _ _ => 0, 0,
    ?_, fun i _ => ?_, le_rfl, by simp, fun i hi => ?_, fun _ _ _ _ => le_rfl, by simp,
    fun _ _ => by simp [g.zero, P.hΛ], fun i hi => ?_, by simp [g.zero], by simpa using hx⟩⟩
  · rw [sum_eq_single 0 (fun i _ h => by simp [h]) (fun h => absurd (mem_range.2 P.hk) h)]; simp
  · by_cases h : i = 0
    · simp [h]
    · simp only [h, if_false, g.zero]; exact g.nonneg _
  · rw [sum_const, card_univ, Fintype.card_fin, smul_smul, ← mul_assoc, ← pow_succ',
      show P.μd - (i + 1) + 1 = P.μd - i by omega, sub_self, g.zero]
    exact P.hΛ
  · have := g.nsmul_le 2 (2 ^ (P.μ - (i + 1)) • x)
    rw [smul_smul, ← pow_succ', show P.μ - (i + 1) + 1 = P.μ - i by omega] at this
    push_cast at this; linarith

/-- The first parameter set of Section 9 (2^20 cells), with Y and η rounded up to 5838 and 20587084. -/
noncomputable def par20 : Par where
  b := 98
  k := 2
  a := 2
  μd := 13
  μ := 1
  Y := 5838
  Λ := 901 * (2 * 20587084 * (2 ^ 3 * 99 * 5838))
  ha := le_rfl
  hk := by norm_num
  hΛ := by norm_num
  hY := by norm_num

/-- At q = 2^83 the hypotheses of fold_no_break hold together, for N' = α η and a phase of size q/4. -/
theorem par20_instance :
    (901 * 20587084 : ℝ) * par20.bt < cn (fun _ : Unit => ((2 ^ 81 : ℤ) : ZMod (2 ^ 83))) ∧
      2 ^ (par20.μ + 5) * par20.bh * (par20.a : ℝ) ^ par20.μd * par20.Λ ≤ (2 ^ 83 : ℕ) := by
  have : cn (fun _ : Unit => ((2 ^ 81 : ℤ) : ZMod (2 ^ 83))) = 2 ^ 81 := by
    rw [cn, univ_unique, sup_singleton, natAbs_cast _ (by norm_num)]; norm_num
  rw [this]
  constructor <;> norm_num [par20, Par.bt, Par.bh, sum_range_succ]

/-- At q = 2^83 and the same parameters, runs of both kinds start from a lie of size 2^71, more than 2^13 Λ. -/
theorem par20_runs : ∃ De : Unit → ZMod (2 ^ 83), cn De = 2 ^ 71 ∧ 2 ^ 13 * par20.Λ < cn De ∧
    Nonempty (RunFalseRow (centred (2 ^ 83) Unit) par20 De) ∧
    Nonempty (RunLongCell (centred (2 ^ 83) Unit) par20 De 0) := by
  have e : cn (fun _ : Unit => ((2 ^ 57 : ℤ) : ZMod (2 ^ 83))) = 2 ^ 57 := by
    rw [cn, univ_unique, sup_singleton, natAbs_cast _ (by norm_num)]; norm_num
  have hx : (centred (2 ^ 83) Unit).N (fun _ => ((2 ^ 57 : ℤ) : ZMod (2 ^ 83))) ≤ par20.Λ := by
    show ((cn _ : ℕ) : ℝ) ≤ _
    rw [e]; norm_num [par20]
  have s : cn ((par20.a ^ par20.μd * 2 ^ par20.μ) • fun _ : Unit => ((2 ^ 57 : ℤ) : ZMod (2 ^ 83))) = 2 ^ 71 := by
    rw [cn_nsmul _ _ (by rw [e]; norm_num [par20]), e]; norm_num [par20]
  exact ⟨_, s, by rw [s]; norm_num [par20], runFalseRow_exists _ _ _ hx, runLongCell_exists _ _ _ hx⟩

open Classical in
/-- Last step: if one column has phase above 2B, then all t lanes stay at most B
with mass at most 2^-t over C. -/
theorem fold_lane_bound {W : Type*} [Fintype W] (t : ℕ) (φ : W → G) (h0 : W) (B : ℝ)
    (h : 2 * B < g.N (φ h0)) :
    2 ^ t * (univ.filter fun C : Fin t → W → Bool × Bool =>
      ¬ ∃ l, B < g.N (∑ c, cbd (C l c) • φ c)).card ≤ Fintype.card (Fin t → W → Bool × Bool) := by
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card fun C hC => ?_))
    (cbd_halve_lanes g t (fun _ => 0) φ h0)
  simp only [mem_filter, mem_univ, true_and, not_exists, not_lt, zero_add] at hC ⊢
  intro l; linarith [hC l]

/-! pointer algebra over any commutative ring (R_q) -/
section
open Matrix
variable {R : Type*} [CommRing R] {n m ν : Type*} [Fintype n] [Fintype m] [Fintype ν]

/-- For a valid z the phase is <E,z>. -/
theorem phase_valid (A : Matrix n m R) (M : Matrix ν m R) (σ : ν → R) (s : n → R) (E z : m → R)
    (h : σ ᵥ* M - s ᵥ* A = E) : σ ⬝ᵥ (M *ᵥ z) - s ⬝ᵥ (A *ᵥ z) = E ⬝ᵥ z := by
  rw [dotProduct_mulVec, dotProduct_mulVec, ← sub_dotProduct, h]

omit [Fintype m] in
/-- The query with vector ka σ^T M equals the query with ka E under secret s' + ka s. -/
theorem ask_twice (A : Matrix n m R) (M : Matrix ν m R) (σ : ν → R) (s s' : n → R) (E e : m → R)
    (ka : R) (h : σ ᵥ* M - s ᵥ* A = E) :
    s' ᵥ* A + e + ka • (σ ᵥ* M) = (s' + ka • s) ᵥ* A + e + ka • E := by
  rw [← h, add_vecMul, smul_vecMul, smul_sub]; abel

/-- and its reading is De + ka x. -/
theorem reading_long_cell (σ T : ν → R) (s s' U : n → R) (val ka : R) :
    val - (s' + ka • s) ⬝ᵥ U = ((val - s' ⬝ᵥ U) - ka * (σ ⬝ᵥ T)) + ka * (σ ⬝ᵥ T - s ⬝ᵥ U) := by
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul]; ring

omit [Fintype m] in
/-- a link Σ a_i f_i = th π is a pointer with noise Σ a_i e_i. -/
theorem link_pointer {I : Type*} [Fintype I] (A : Matrix n m R) (s : I → n → R) (e f : I → m → R)
    (a : I → R) (th : R) (π : m → R) (h : ∑ i, a i • f i = th • π) :
    (∑ i, a i • (s i ᵥ* A + e i + f i) - th • π) - (∑ i, a i • s i) ᵥ* A = ∑ i, a i • e i := by
  rw [← h, sum_vecMul]
  simp only [smul_add, sum_add_distrib, smul_vecMul]; abel
end

/-- Lemma 3(a), for one lane: with a pointer (σ, s, E, N') and a column z of size at most β whose commitment is u
and whose values are v, the phase has size at most N' β. -/
theorem phase_small {q : ℕ} [NeZero q] {n m ν : Type*} [Fintype n] [Fintype m] [Fintype ν]
    (A : Matrix n m (ZMod q)) (M : Matrix ν m (ZMod q)) (σ : ν → ZMod q) (s : n → ZMod q) (E z : m → ℤ)
    (N' β : ℝ) (hβ : 0 ≤ β) (h : Matrix.vecMul σ M - Matrix.vecMul s A = fun i => (E i : ZMod q))
    (hE : ∑ i, ((E i).natAbs : ℝ) ≤ N') (hz : ∀ i, ((z i).natAbs : ℝ) ≤ β)
    (u : n → ZMod q) (v : ν → ZMod q)
    (hu : A.mulVec (fun i => (z i : ZMod q)) = u) (hv : M.mulVec (fun i => (z i : ZMod q)) = v) :
    ((σ ⬝ᵥ v - s ⬝ᵥ u).valMinAbs.natAbs : ℝ) ≤ N' * β := by
  rw [← hu, ← hv, phase_valid A M σ s _ _ h]
  have e : (fun i => (E i : ZMod q)) ⬝ᵥ (fun i => (z i : ZMod q)) = ((∑ i, E i * z i : ℤ) : ZMod q) := by
    simp [dotProduct]
  rw [e]
  have h1 := (ZMod.natAbs_min_of_le_div_two q _ (∑ i, E i * z i) (ZMod.coe_valMinAbs _)
    (ZMod.natAbs_valMinAbs_le _)).trans (Int.natAbs_sum_le _ _)
  calc _ ≤ ((∑ i, (E i * z i).natAbs : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ ∑ i, ((E i).natAbs : ℝ) * β := by
      rw [Nat.cast_sum]
      refine sum_le_sum fun i _ => ?_
      rw [Int.natAbs_mul, Nat.cast_mul]; exact mul_le_mul_of_nonneg_left (hz i) (Nat.cast_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hE hβ

end MergeNormChain
#print axioms MergeNormChain.cbd_law
#print axioms MergeNormChain.cbd_halve_lanes
#print axioms MergeNormChain.centred
#print axioms MergeNormChain.phase_small
#print axioms MergeNormChain.link_pointer
#print axioms MergeNormChain.fold_lane_bound
#print axioms MergeNormChain.kappa_scale
#print axioms MergeNormChain.ask_twice
#print axioms MergeNormChain.reading_long_cell
#print axioms MergeNormChain.fold_no_break
#print axioms MergeNormChain.runFalseRow_exists
#print axioms MergeNormChain.runLongCell_exists
#print axioms MergeNormChain.par20_instance
#print axioms MergeNormChain.par20_runs
