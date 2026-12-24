import Mathlib
/-! The bad events as counting lemmas. -/
namespace InheritedNames.SealEventCounts

section Line
variable {ι C : Type*} [Fintype ι] [DecidableEq ι] [Fintype C]

open Classical in
/-- mass of an event under the product law w^ι -/
noncomputable def mass (w : C → ℝ) (B : (ι → C) → Prop) : ℝ :=
  ∑ c : ι → C, if B c then ∏ i, w (c i) else 0

open Classical in
/-- If every j-line meets B in mass at most m, then B has mass at most m. -/
theorem line_mass (w : C → ℝ) (hw : ∀ a, 0 ≤ w a) (h1 : ∑ a, w a = 1) (B : (ι → C) → Prop) (j : ι)
    (m : ℝ) (hl : ∀ c : ι → C, (∑ a, if B (Function.update c j a) then w a else 0) ≤ m) :
    mass w B ≤ m := by
  have tot : ∑ c : ι → C, ∏ i, w (c i) = 1 := by
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]; simp [h1]
  let f : (ι → C) × C → ℝ := fun p => if B p.1 then (∏ i, w (p.1 i)) * w p.2 else 0
  let sw : (ι → C) × C → (ι → C) × C := fun p => (Function.update p.1 j p.2, p.1 j)
  have inv : Function.Involutive sw := by
    rintro ⟨c, a⟩; simp [sw]
  have e1 : mass w B = ∑ p, f p := by
    rw [Fintype.sum_prod_type, mass]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : B c
    · simp [f, h, ← Finset.mul_sum, h1]
    · simp [f, h]
  have e2 : ∑ p, f p = ∑ p, f (sw p) := (Equiv.sum_comp inv.toPerm f).symm
  have e3 : ∀ c a, f (sw (c, a)) =
      (∏ i, w (c i)) * (if B (Function.update c j a) then w a else 0) := by
    intro c a
    by_cases h : B (Function.update c j a)
    · simp only [f, sw, h, ite_true]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase _ (fun i => w (c i)) (Finset.mem_univ j)]
      have : ∏ i ∈ Finset.univ.erase j, w (Function.update c j a i)
          = ∏ i ∈ Finset.univ.erase j, w (c i) :=
        Finset.prod_congr rfl fun i hi => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [this]; simp; ring
    · simp [f, sw, h]
  rw [e1, e2, Fintype.sum_prod_type]
  calc ∑ c, ∑ a, f (sw (c, a)) = ∑ c : ι → C, (∏ i, w (c i)) *
          ∑ a, (if B (Function.update c j a) then w a else 0) := by
        simp only [e3, Finset.mul_sum]
    _ ≤ ∑ c : ι → C, (∏ i, w (c i)) * m :=
        Finset.sum_le_sum fun c _ =>
          mul_le_mul_of_nonneg_left (hl c) (Finset.prod_nonneg fun i _ => hw _)
    _ = m := by rw [← Finset.sum_mul, tot, one_mul]

lemma mass_mono (w : C → ℝ) (hw : ∀ a, 0 ≤ w a) {B B' : (ι → C) → Prop} (h : ∀ c, B c → B' c) :
    mass w B ≤ mass w B' := by
  unfold mass
  refine Finset.sum_le_sum fun c _ => ?_
  by_cases hb : B c
  · simp [hb, h c hb]
  · simp only [hb, ite_false]; split_ifs
    · exact Finset.prod_nonneg fun i _ => hw _
    · exact le_rfl

omit [Fintype C] in
lemma sum_update {F V : Type*} [Ring F] [AddCommGroup V] [Module F V] (rd : C → F) (H : ι → V)
    (c : ι → C) (j : ι) (a a' : C) :
    ∑ i, rd (Function.update c j a i) • H i - ∑ i, rd (Function.update c j a' i) • H i
      = (rd a - rd a') • H j := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · simp [sub_smul]
  · intro i _ hi; simp [Function.update_of_ne hi]
  · simp

open Classical in
/-- One component. H0, H_i fixed before the challenges, one H_j outside the subspace P: the folded vector lies
in P with mass at most the largest class mass of rd. -/
theorem fold_in_subspace {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (w : C → ℝ) (hw : ∀ a, 0 ≤ w a) (h1 : ∑ a, w a = 1) (rd : C → F) (m : ℝ)
    (hm : ∀ t, (∑ a, if rd a = t then w a else 0) ≤ m)
    (P : Submodule F V) (H0 : V) (H : ι → V) (j : ι) (hj : H j ∉ P) :
    mass w (fun c : ι → C => H0 + ∑ i, rd (c i) • H i ∈ P) ≤ m := by
  refine line_mass w hw h1 _ j m fun c => ?_
  by_cases hex : ∃ a0, H0 + ∑ i, rd (Function.update c j a0 i) • H i ∈ P
  · obtain ⟨a0, h0⟩ := hex
    refine le_trans (Finset.sum_le_sum fun a _ => ?_) (hm (rd a0))
    by_cases ha : H0 + ∑ i, rd (Function.update c j a i) • H i ∈ P
    · have hd := P.sub_mem ha h0
      rw [add_sub_add_left_eq_sub, sum_update] at hd
      have : rd a = rd a0 := by
        by_contra hne
        exact hj ((P.smul_mem_iff (sub_ne_zero.2 hne)).1 hd)
      simp [ha, this]
    · simp only [ha, ite_false]; split_ifs
      · exact hw _
      · exact le_rfl
  · push Not at hex
    simp only [hex, ite_false, Finset.sum_const_zero]
    refine le_trans (Finset.sum_nonneg fun a _ => ?_) (hm 0)
    split_ifs
    · exact hw _
    · exact le_rfl

/-- uniform law on the challenge set -/
noncomputable def unif (C : Type*) [Fintype C] : C → ℝ := fun _ => (Fintype.card C : ℝ)⁻¹
lemma unif_nonneg (a : C) : 0 ≤ unif C a := by unfold unif; positivity
lemma unif_sum [Nonempty C] : ∑ a, unif C a = 1 := by
  simp [unif]
open Classical in
lemma unif_class {F : Type*} (rd : C → F) (h : Function.Injective rd) (t : F) :
    (∑ a, if rd a = t then unif C a else 0) ≤ (Fintype.card C : ℝ)⁻¹ := by
  by_cases hex : ∃ a, rd a = t
  · obtain ⟨a0, rfl⟩ := hex
    simp [h.eq_iff, unif]
  · push Not at hex; simp [hex]
end Line

section Rec
variable {F : Type*} [Field F]
open Polynomial

/-- F[Y] inside F(Y) -/
noncomputable abbrev am (a : F[X]) : RatFunc F := algebraMap F[X] (RatFunc F) a
lemma am_ne {a : F[X]} (h : a ≠ 0) : am a ≠ 0 := by simpa using h
lemma am_inj {a b : F[X]} (h : am a = am b) : a = b := IsFractionRing.injective F[X] (RatFunc F) h
lemma smul_eq (c : F) (r : RatFunc F) : c • r = am (C c) * r := by
  rw [RatFunc.smul_eq_C_mul]; simp

lemma clear {ι : Type*} (s : Finset ι) (c : ι → F) (a b : ι → F[X]) (D : ι → ℕ)
    (hb : ∀ j, b j ≠ 0) (da : ∀ j, (a j).natDegree ≤ D j) (db : ∀ j, (b j).natDegree ≤ D j) :
    ∃ A B : F[X], B ≠ 0 ∧ A.natDegree ≤ ∑ j ∈ s, D j ∧ B.natDegree ≤ ∑ j ∈ s, D j ∧
      ∑ j ∈ s, c j • (am (a j) / am (b j)) = am A / am B ∧
      ∀ x, (∀ j, (b j).eval x ≠ 0) → B.eval x ≠ 0 ∧
        ∑ j ∈ s, c j * ((a j).eval x / (b j).eval x) = A.eval x / B.eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, one_ne_zero, by simp, by simp, by simp, by simp⟩
  | insert j s hj ih =>
    obtain ⟨A, B, hB, dA, dB, h1, h2⟩ := ih
    refine ⟨C (c j) * a j * B + A * b j, b j * B, mul_ne_zero (hb j) hB, ?_, ?_, ?_, ?_⟩
    · rw [Finset.sum_insert hj]
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · have := natDegree_mul_le (p := C (c j) * a j) (q := B)
        have := natDegree_C_mul_le (c j) (a j)
        have := da j
        omega
      · have := natDegree_mul_le (p := A) (q := b j)
        have := db j
        omega
    · rw [Finset.sum_insert hj]
      have := natDegree_mul_le (p := b j) (q := B)
      have := db j
      omega
    · rw [Finset.sum_insert hj, h1, smul_eq]
      have := am_ne hB
      have := am_ne (hb j)
      simp only [am, map_add, map_mul] at *
      field_simp
    · intro x hx
      obtain ⟨h3, h4⟩ := h2 x hx
      have := hx j
      refine ⟨by simp [h3, this], ?_⟩
      rw [Finset.sum_insert hj, h4]
      simp only [eval_add, eval_mul, eval_C]
      field_simp

/-- Cleared form: a false identity f = sum c_j a_j/b_j in F(Y) holds at at most D0 + sum D_j points. -/
theorem false_identity_core {ι : Type*} [Fintype ι] (c : ι → F) (a b : ι → F[X]) (f : F[X]) (D : ι → ℕ) (D0 : ℕ)
    (hb : ∀ j, b j ≠ 0) (da : ∀ j, (a j).natDegree ≤ D j) (db : ∀ j, (b j).natDegree ≤ D j)
    (df : f.natDegree ≤ D0) (hne : am f ≠ ∑ j, c j • (am (a j) / am (b j)))
    (Z : Finset F) (hZ : ∀ x ∈ Z, (∀ j, (b j).eval x ≠ 0) ∧
      f.eval x = ∑ j, c j * ((a j).eval x / (b j).eval x)) :
    Z.card ≤ D0 + ∑ j, D j := by
  obtain ⟨A, B, hB, dA, dB, h1, h2⟩ := clear Finset.univ c a b D hb da db
  have hp : f * B - A ≠ 0 := by
    intro h
    apply hne
    rw [h1, eq_div_iff (am_ne hB), ← sub_eq_zero.1 h]; simp
  have hd : (f * B - A).natDegree ≤ D0 + ∑ j, D j := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by omega))
    have := natDegree_mul_le (p := f) (q := B)
    omega
  refine le_trans (card_le_degree_of_subset_roots fun x hx => ?_) hd
  obtain ⟨h3, h4⟩ := hZ x hx
  obtain ⟨h5, h6⟩ := h2 x h3
  rw [mem_roots hp, IsRoot.def, eval_sub, eval_mul, h4, h6]; field_simp; ring

/-- History of a node, opened down to imports. ev is one term (r-v)/(Y-z) of the quotient column Qt; add, scal build Qt. -/
inductive Rec (κ F : Type*) | imp (k : κ) | sing (i : F) | un (l r : Rec κ F) | quot (l r : Rec κ F)
  | ev (r : Rec κ F) (z v : F) | add (l r : Rec κ F) | scal (g : F) (r : Rec κ F)

variable {κ : Type*}
/-- unreduced numerator and denominator of the TRUE value; h k = true polynomial of import k -/
noncomputable def nd (h : κ → F[X]) : Rec κ F → F[X] × F[X]
  | .imp k => (h k, 1)
  | .sing i => (1 - C i * X, 1)
  | .un l r => ((nd h l).1 * (nd h r).1, (nd h l).2 * (nd h r).2)
  | .quot l r => ((nd h l).1 * (nd h r).2, (nd h l).2 * (nd h r).1)
  | .ev r z v => ((nd h r).1 - C v * (nd h r).2, (nd h r).2 * (X - C z))
  | .add l r => ((nd h l).1 * (nd h r).2 + (nd h r).1 * (nd h l).2, (nd h l).2 * (nd h r).2)
  | .scal g r => (C g * (nd h r).1, (nd h r).2)
/-- the degree counter: n at imports, 1 at Sing, sums at Un AND Quot -/
def deg (n : ℕ) : Rec κ F → ℕ
  | .imp _ => n | .sing _ => 1 | .un l r => deg n l + deg n r | .quot l r => deg n l + deg n r
  | .ev r _ _ => deg n r + 1 | .add l r => deg n l + deg n r | .scal _ r => deg n r
/-- the verifier's run at a point x from import values y -/
def run (y : κ → F) (x : F) : Rec κ F → F
  | .imp k => y k | .sing i => 1 - i * x | .un l r => run y x l * run y x r
  | .quot l r => run y x l / run y x r | .ev r z v => (run y x r - v) / (x - z)
  | .add l r => run y x l + run y x r | .scal g r => g * run y x r
/-- the verifier's divisor checks -/
def ok (y : κ → F) (x : F) : Rec κ F → Prop
  | .imp _ => True | .sing _ => True | .un l r => ok y x l ∧ ok y x r
  | .quot l r => ok y x l ∧ ok y x r ∧ run y x r ≠ 0 | .ev r z _ => ok y x r ∧ x ≠ z
  | .add l r => ok y x l ∧ ok y x r | .scal _ r => ok y x r
/-- true value in F(Y), defined directly -/
noncomputable def val (h : κ → F[X]) : Rec κ F → RatFunc F
  | .imp k => am (h k) | .sing i => am (1 - C i * X) | .un l r => val h l * val h r
  | .quot l r => val h l / val h r | .ev r z v => (val h r - am (C v)) / am (X - C z)
  | .add l r => val h l + val h r | .scal g r => g • val h r

theorem nd_deg (h : κ → F[X]) (n : ℕ) (hn : ∀ k, (h k).natDegree ≤ n) (r : Rec κ F) :
    (nd h r).1.natDegree ≤ deg n r ∧ (nd h r).2.natDegree ≤ deg n r := by
  induction r with
  | imp k => simp [nd, deg, hn]
  | sing i => simp only [nd, deg]; exact ⟨by compute_degree, by simp⟩
  | un l r a b => exact ⟨natDegree_mul_le.trans (add_le_add a.1 b.1), natDegree_mul_le.trans (add_le_add a.2 b.2)⟩
  | quot l r a b => exact ⟨natDegree_mul_le.trans (add_le_add a.1 b.2), natDegree_mul_le.trans (add_le_add a.2 b.1)⟩
  | ev r z v a =>
    refine ⟨(natDegree_sub_le _ _).trans (max_le (a.1.trans (Nat.le_succ _))
      (((natDegree_C_mul_le _ _).trans a.2).trans (Nat.le_succ _))),
      natDegree_mul_le.trans (add_le_add a.2 (by simp))⟩
  | add l r a b =>
    refine ⟨(natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (add_le_add a.1 b.2))
      (natDegree_mul_le.trans ((add_le_add b.1 a.2).trans (le_of_eq (add_comm _ _))))),
      natDegree_mul_le.trans (add_le_add a.2 b.2)⟩
  | scal g r a => exact ⟨(natDegree_C_mul_le _ _).trans a.1, a.2⟩

/-- Forcing: true import values and nonzero divisors force every value of the run. -/
theorem forced (h : κ → F[X]) (x : F) (r : Rec κ F) (hok : ok (fun k => (h k).eval x) x r) :
    (nd h r).2.eval x ≠ 0 ∧
      run (fun k => (h k).eval x) x r = (nd h r).1.eval x / (nd h r).2.eval x := by
  induction r with
  | imp k => simp [nd, run]
  | sing i => simp [nd, run]
  | un l r a b =>
    obtain ⟨a1, a2⟩ := a hok.1; obtain ⟨b1, b2⟩ := b hok.2
    simp only [nd, run, eval_mul, a2, b2]; exact ⟨mul_ne_zero a1 b1, by field_simp⟩
  | quot l r a b =>
    obtain ⟨a1, a2⟩ := a hok.1; obtain ⟨b1, b2⟩ := b hok.2.1
    have h3 := hok.2.2
    rw [b2] at h3
    have b3 : (nd h r).1.eval x ≠ 0 := fun h0 => h3 (by simp [h0])
    simp only [nd, run, eval_mul, a2, b2]; exact ⟨mul_ne_zero a1 b3, by field_simp⟩
  | ev r z v a =>
    obtain ⟨a1, a2⟩ := a hok.1
    have h3 := sub_ne_zero.2 hok.2
    simp only [nd, run, eval_mul, eval_sub, eval_C, eval_X, a2]
    exact ⟨mul_ne_zero a1 h3, by field_simp⟩
  | add l r a b =>
    obtain ⟨a1, a2⟩ := a hok.1; obtain ⟨b1, b2⟩ := b hok.2
    simp only [nd, run, eval_mul, eval_add, a2, b2]; exact ⟨mul_ne_zero a1 b1, by field_simp⟩
  | scal g r a =>
    obtain ⟨a1, a2⟩ := a hok
    simp only [nd, run, eval_mul, eval_C, a2]; exact ⟨a1, by field_simp⟩

/-- a history that passes the divisor checks at one point has val = num/den -/
theorem val_nd (h : κ → F[X]) (x : F) (r : Rec κ F) (hok : ok (fun k => (h k).eval x) x r) :
    val h r = am (nd h r).1 / am (nd h r).2 := by
  have ne : ∀ r : Rec κ F, ok (fun k => (h k).eval x) x r → am (nd h r).2 ≠ 0 := fun r hr =>
    am_ne fun h0 => (forced h x r hr).1 (by simp [h0])
  induction r with
  | imp k => simp [nd, val]
  | sing i => simp [nd, val]
  | un l r a b => simp only [nd, val, a hok.1, b hok.2, am, map_mul]; rw [div_mul_div_comm]
  | quot l r a b => simp only [nd, val, a hok.1, b hok.2.1, am, map_mul]; rw [div_div_div_eq]
  | ev r z v a =>
    have := ne r hok.1
    have h2 : am (X - C z : F[X]) ≠ 0 := am_ne (X_sub_C_ne_zero z)
    simp only [nd, val, a hok.1, am, map_mul] at *
    rw [map_sub _ (nd h r).1, map_mul]; field_simp
  | add l r a b =>
    have := ne l hok.1; have := ne r hok.2
    simp only [nd, val, a hok.1, b hok.2, am, map_mul, map_add] at *; field_simp
  | scal g r a => simp only [nd, val, a hok, smul_eq, am, map_mul]; ring

/-- component X=s of H(Y^2), H = h_e + X h_o, from u = r(Y), u' = r(-Y) -/
def slot {K : Type*} [Field K] (s y u u' : K) : K := (u + u') / 2 + s * (u - u') / (2 * y)

/-- r(-Y) -/
noncomputable def valNeg (h : κ → F[X]) (r : Rec κ F) : RatFunc F :=
  am ((nd h r).1.comp (-X)) / am ((nd h r).2.comp (-X))
/-- the true reading of a node in component s, as an element of F(Y) (W = Y^2) -/
noncomputable def Hs (h : κ → F[X]) (s : F) (r : Rec κ F) : RatFunc F :=
  slot (am (C s)) (am X) (val h r) (valNeg h r)

/-- the verifier's output check at zeta in component s, run from TRUE import values at +zeta and -zeta -/
def Check {ι : Type*} [Fintype ι] (h : κ → F[X]) (col : ι → Rec κ F) (s : F) (c : ι → F) (f : F[X])
    (ζ : F) : Prop :=
  ζ ≠ 0 ∧ (∀ j, ok (fun k => (h k).eval ζ) ζ (col j) ∧ ok (fun k => (h k).eval (-ζ)) (-ζ) (col j)) ∧
  f.eval (ζ ^ 2) = ∑ j, c j * slot s ζ (run (fun k => (h k).eval ζ) ζ (col j))
      (run (fun k => (h k).eval (-ζ)) (-ζ) (col j))

/-- false_identity_core glued to the records: rd z (component polynomial f, deg <= m) differs from sum rd(c_j) H_j, all fixed
before zeta; then at most 2m + sum_j (2D_j+1) points pass. -/
theorem false_identity_points {ι : Type*} [Fintype ι] (h2 : (2 : F) ≠ 0) (h : κ → F[X]) (n : ℕ) (D : ι → ℕ) (m : ℕ)
    (hn : ∀ k, (h k).natDegree ≤ n) (col : ι → Rec κ F) (hD : ∀ j, deg n (col j) ≤ D j)
    (s : F) (c : ι → F) (f : F[X]) (df : f.natDegree ≤ m)
    (hne : am (f.comp (X ^ 2)) ≠ ∑ j, c j • Hs h s (col j))
    (Z : Finset F) (hZ : ∀ ζ ∈ Z, Check h col s c f ζ) :
    Z.card ≤ 2 * m + ∑ j, (2 * D j + 1) := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨ζ0, h0⟩
  · simp
  obtain ⟨-, ok0, -⟩ := hZ ζ0 h0
  set a := fun j => (nd h (col j)).1 with ha
  set b := fun j => (nd h (col j)).2 with hb
  have da : ∀ j, (a j).natDegree ≤ D j := fun j => (nd_deg h n hn _).1.trans (hD j)
  have db : ∀ j, (b j).natDegree ≤ D j := fun j => (nd_deg h n hn _).2.trans (hD j)
  have dc : ∀ (p : F[X]) {D : ℕ}, p.natDegree ≤ D → (p.comp (-X)).natDegree ≤ D := fun p _ hp =>
    natDegree_comp_le.trans (by simpa using hp)
  have b0 : ∀ j, b j ≠ 0 := fun j e => (forced h ζ0 _ (ok0 j).1).1 (by
    have : (nd h (col j)).2 = 0 := e
    simp [this])
  have b0' : ∀ j, (b j).comp (-X) ≠ 0 := fun j e => (forced h (-ζ0) _ (ok0 j).2).1 (by
    have := congrArg (eval ζ0) e
    simpa [eval_comp] using this)
  have d1 : ∀ j, (a j * (b j).comp (-X)).natDegree ≤ 2 * D j := fun j =>
    natDegree_mul_le.trans (by have := da j; have := dc _ (db j); omega)
  have d2 : ∀ j, ((a j).comp (-X) * b j).natDegree ≤ 2 * D j := fun j =>
    natDegree_mul_le.trans (by have := db j; have := dc _ (da j); omega)
  have c2 : (C (2:F)) ≠ 0 := by simpa using h2
  refine false_identity_core c
    (fun j => X * (a j * (b j).comp (-X) + (a j).comp (-X) * b j)
      + C s * (a j * (b j).comp (-X) - (a j).comp (-X) * b j))
    (fun j => C 2 * (X * (b j * (b j).comp (-X)))) (f.comp (X ^ 2)) (fun j => 2 * D j + 1) (2 * m)
    (fun j => mul_ne_zero c2 (mul_ne_zero X_ne_zero (mul_ne_zero (b0 j) (b0' j)))) ?_ ?_ ?_ ?_ Z ?_
  · intro j
    refine (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans ?_) ?_)
    · have := (natDegree_add_le _ _).trans (max_le (d1 j) (d2 j))
      rw [natDegree_X]; omega
    · have := (natDegree_sub_le _ _).trans (max_le (d1 j) (d2 j))
      exact (natDegree_C_mul_le _ _).trans (by omega)
  · intro j
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    have := natDegree_mul_le (p := b j) (q := (b j).comp (-X))
    have := db j; have := dc _ (db j)
    rw [natDegree_X]; omega
  · exact natDegree_comp_le.trans (by rw [natDegree_X_pow]; omega)
  · intro e
    apply hne
    rw [e]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have e1 := am_ne (b0 j); have e2 := am_ne (b0' j)
    have e3 : am (X : F[X]) ≠ 0 := am_ne X_ne_zero
    have e4 : am (C (2:F)) = 2 := by rw [am, ← one_add_one_eq_two, C_add, map_add]; simp [one_add_one_eq_two]
    have e5 : (2 : RatFunc F) ≠ 0 := e4 ▸ am_ne c2
    rw [Hs, slot, val_nd h ζ0 _ (ok0 j).1, valNeg]
    simp only [am, map_mul, map_add, map_sub, ha, hb] at *
    rw [e4]; field_simp
  · intro ζ hζ
    obtain ⟨z0, okz, e⟩ := hZ ζ hζ
    refine ⟨fun j => ?_, ?_⟩
    · have := (forced h ζ _ (okz j).1).1; have := (forced h (-ζ) _ (okz j).2).1
      simp [eval_comp, *]
    · rw [eval_comp, eval_pow, eval_X, e]
      refine Finset.sum_congr rfl fun j _ => ?_
      obtain ⟨p1, p2⟩ := forced h ζ _ (okz j).1
      obtain ⟨q1, q2⟩ := forced h (-ζ) _ (okz j).2
      rw [p2, q2, slot]
      simp only [eval_add, eval_mul, eval_sub, eval_comp, eval_neg, eval_X, eval_C, ha, hb]
      field_simp

/-- Completeness of the check: if rd z = sum rd(c_j) H_j holds in F(Y) and the divisor checks pass at +-zeta with
zeta nonzero, then Check holds at zeta. -/
theorem check_complete {ι : Type*} [Fintype ι] (h2 : (2 : F) ≠ 0) (h : κ → F[X]) (col : ι → Rec κ F)
    (s : F) (c : ι → F) (f : F[X]) (ζ : F) (hζ : ζ ≠ 0)
    (hok : ∀ j, ok (fun k => (h k).eval ζ) ζ (col j) ∧ ok (fun k => (h k).eval (-ζ)) (-ζ) (col j))
    (hid : am (f.comp (X ^ 2)) = ∑ j, c j • Hs h s (col j)) :
    Check h col s c f ζ := by
  refine ⟨hζ, hok, ?_⟩
  set a := fun j => (nd h (col j)).1 with ha
  set b := fun j => (nd h (col j)).2 with hb
  have b0 : ∀ j, b j ≠ 0 := fun j e => (forced h ζ _ (hok j).1).1 (by
    have : (nd h (col j)).2 = 0 := e
    simp [this])
  have b0' : ∀ j, (b j).comp (-X) ≠ 0 := fun j e => (forced h (-ζ) _ (hok j).2).1 (by
    have := congrArg (eval ζ) e
    simpa [eval_comp] using this)
  have c2 : (C (2:F)) ≠ 0 := by simpa using h2
  obtain ⟨N, hN⟩ : ∃ N : ι → F[X], N = fun j => X * (a j * (b j).comp (-X) + (a j).comp (-X) * b j)
      + C s * (a j * (b j).comp (-X) - (a j).comp (-X) * b j) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ι → F[X], B = fun j => C 2 * (X * (b j * (b j).comp (-X))) := ⟨_, rfl⟩
  have hBne : ∀ j, B j ≠ 0 := fun j => by
    rw [hB]; exact mul_ne_zero c2 (mul_ne_zero X_ne_zero (mul_ne_zero (b0 j) (b0' j)))
  have hH : ∀ j, am (N j) / am (B j) = Hs h s (col j) := by
    intro j
    have e1 := am_ne (b0 j); have e2 := am_ne (b0' j)
    have e3 : am (X : F[X]) ≠ 0 := am_ne X_ne_zero
    have e4 : am (C (2:F)) = 2 := by rw [am, ← one_add_one_eq_two, C_add, map_add]; simp [one_add_one_eq_two]
    have e5 : (2 : RatFunc F) ≠ 0 := e4 ▸ am_ne c2
    rw [hN, hB, Hs, slot, val_nd h ζ _ (hok j).1, valNeg]
    simp only [am, map_mul, map_add, map_sub, ha, hb] at *
    rw [e4]; field_simp
  obtain ⟨A, B0, hB0, -, -, k1, k2⟩ := clear Finset.univ c N B
    (fun j => max (N j).natDegree (B j).natDegree) hBne (fun j => le_max_left _ _) (fun j => le_max_right _ _)
  have hid' : am (f.comp (X ^ 2)) = am A / am B0 := by
    rw [hid, ← k1]
    exact Finset.sum_congr rfl fun j _ => congrArg (c j • ·) (hH j).symm
  rw [eq_div_iff (am_ne hB0)] at hid'
  have hpoly : f.comp (X ^ 2) * B0 = A := am_inj (by simp only [am, map_mul] at hid' ⊢; exact hid')
  have ev := congrArg (eval ζ) hpoly
  rw [eval_mul, eval_comp, eval_pow, eval_X] at ev
  have hx : ∀ j, (B j).eval ζ ≠ 0 := by
    intro j
    have p1 := (forced h ζ _ (hok j).1).1
    have q1 := (forced h (-ζ) _ (hok j).2).1
    rw [hB]
    simp [eval_comp, *]
  obtain ⟨hB0z, hsum⟩ := k2 ζ hx
  have hf : f.eval (ζ ^ 2) = A.eval ζ / B0.eval ζ := by rw [eq_div_iff hB0z]; exact ev
  rw [hf, ← hsum]
  symm
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨p1, p2⟩ := forced h ζ _ (hok j).1
  obtain ⟨q1, q2⟩ := forced h (-ζ) _ (hok j).2
  rw [p2, q2, slot]
  simp only [hN, hB, eval_add, eval_mul, eval_sub, eval_comp, eval_neg, eval_X, eval_C, ha, hb]
  field_simp

/-- {f(Y^2) : deg f < m} in F(Y) -/
noncomputable def Pe (F : Type*) [Field F] (m : ℕ) : Submodule F (RatFunc F) where
  carrier := {r | ∃ f : F[X], f.degree < m ∧ r = am (f.comp (X ^ 2))}
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, (degree_add_le _ _).trans_lt (max_lt hf hg), by simp⟩
  zero_mem' := ⟨0, by simp, by simp⟩
  smul_mem' := by
    rintro c _ ⟨f, hf, rfl⟩
    refine ⟨C c * f, ?_, by rw [smul_eq]; simp⟩
    rw [← smul_eq_C_mul]; exact (degree_smul_le _ _).trans_lt hf

/-- polynomials of degree < m inside F(Y) -/
noncomputable def Plt (F : Type*) [Field F] (m : ℕ) : Submodule F (RatFunc F) where
  carrier := {r | ∃ f : F[X], f.degree < m ∧ r = am f}
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, (degree_add_le _ _).trans_lt (max_lt hf hg), by simp⟩
  zero_mem' := ⟨0, by simp, by simp⟩
  smul_mem' := by
    rintro c _ ⟨f, hf, rfl⟩
    refine ⟨C c * f, ?_, by rw [smul_eq]; simp⟩
    rw [← smul_eq_C_mul]; exact (degree_smul_le _ _).trans_lt hf

/-- membership in Plt -/
lemma mem_Plt {m : ℕ} {r : RatFunc F} : r ∈ Plt F m ↔ ∃ f : F[X], f.degree < m ∧ r = am f := Iff.rfl

/-- both components X = +-beta in Pe(m) force a polynomial of degree < 2m -/
theorem slots_poly (h2 : (2 : F) ≠ 0) (β : F) (hβ : β ≠ 0) (m : ℕ) (u u' : RatFunc F)
    (hp : slot (am (C β)) (am X) u u' ∈ Pe F m) (hm : slot (am (C (-β))) (am X) u u' ∈ Pe F m) :
    ∃ g : F[X], g.degree < (2 * m : ℕ) ∧ u = am g := by
  obtain ⟨e, he, ee⟩ := (Pe F m).smul_mem (2⁻¹) ((Pe F m).add_mem hp hm)
  obtain ⟨o, ho, eo⟩ := (Pe F m).smul_mem ((2 * β)⁻¹) ((Pe F m).sub_mem hp hm)
  refine ⟨e.comp (X ^ 2) + X * o.comp (X ^ 2), ?_, ?_⟩
  · refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · by_cases e0 : e = 0
      · simp [e0]; exact WithBot.bot_lt_coe (2 * m)
      · have := (natDegree_lt_iff_degree_lt e0).2 he
        refine degree_le_natDegree.trans_lt (Nat.cast_lt.2 (natDegree_comp_le.trans_lt ?_))
        rw [natDegree_X_pow]; omega
    · by_cases e0 : o = 0
      · simp [e0]; exact WithBot.bot_lt_coe (2 * m)
      · have := (natDegree_lt_iff_degree_lt e0).2 ho
        refine degree_le_natDegree.trans_lt (Nat.cast_lt.2 (natDegree_mul_le.trans_lt ?_))
        have h3 := natDegree_comp_le (p := o) (q := X ^ 2)
        rw [natDegree_X_pow] at h3
        rw [natDegree_X]; omega
  · have e3 : am (X : F[X]) ≠ 0 := am_ne X_ne_zero
    have k : ∀ t : F, am (C t) = RatFunc.C t := fun t => by simp
    have e5 : (2 : RatFunc F) ≠ 0 := by
      have : RatFunc.C (2:F) ≠ 0 := by simpa using h2
      rwa [map_ofNat] at this
    have e6 : RatFunc.C β ≠ 0 := by simpa using hβ
    rw [am, map_add, map_mul]
    simp only [am] at ee eo
    rw [← ee, ← eo]
    simp only [smul_eq, slot, am] at *
    simp only [k, map_inv₀, map_mul, map_neg, map_ofNat]
    field_simp; ring
end Rec

section Events
open Polynomial
variable {F : Type*} [Field F] {ι Ch : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ch]

open Classical in
/-- S = F^components; a fixed nonzero error vector dy is killed by the challenges rho with mass at most the
class mass m of rho's law modulo one component prime. -/
theorem coin_kill_mass {σ : Type*} (w : Ch → ℝ) (hw : ∀ a, 0 ≤ w a) (h1 : ∑ a, w a = 1) (rd : Ch → σ → F) (m : ℝ)
    (hm : ∀ s t, (∑ a, if rd a s = t then w a else 0) ≤ m) (dy : ι → σ → F) (hne : dy ≠ 0) :
    mass w (fun c : ι → Ch => ∑ i, rd (c i) * dy i = 0) ≤ m := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  obtain ⟨s, hs⟩ := Function.ne_iff.1 hj
  refine le_trans (mass_mono w hw fun c hc => ?_)
    (fold_in_subspace w hw h1 (fun a => rd a s) m (hm s) (⊥ : Submodule F F) 0 (fun i => dy i s) j
      (by rw [Submodule.mem_bot]; exact hs))
  rw [Submodule.mem_bot]
  simpa [Finset.sum_apply] using congrFun hc s

omit [DecidableEq ι] in
/-- in-good and the verifier's input check give the relation that coin_kill_mass counts -/
theorem coin_kill_rel {S : Type*} [CommRing S] (ρ y : ι → S) (H : ι → S[X]) (zi : S[X]) (x : S)
    (good : zi = ∑ j, C (ρ j) * H j) (chk : zi.eval x = ∑ j, ρ j * y j) :
    ∑ j, ρ j * (y j - (H j).eval x) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← chk, good, eval_finsetSum, eval_mul, eval_C, sub_self]

/-- If one column's true value is no polynomial of degree < 2m (= n), then
sum rd(c_j) H_j is a polynomial of degree < m in both components for at most 1/|C| of the challenges. -/
theorem column_degree_coins {κ : Type*} [Nonempty Ch] (h2 : (2 : F) ≠ 0) (β : F) (hβ : β ≠ 0) (m : ℕ)
    (rp rm : Ch → F) (ip : Function.Injective rp) (im : Function.Injective rm)
    (h : κ → F[X]) (col : ι → Rec κ F) (j : ι)
    (hj : ¬ ∃ g : F[X], g.degree < (2 * m : ℕ) ∧ val h (col j) = am g) :
    mass (unif Ch) (fun c : ι → Ch => ∑ i, rp (c i) • Hs h β (col i) ∈ Pe F m ∧
      ∑ i, rm (c i) • Hs h (-β) (col i) ∈ Pe F m) ≤ (Fintype.card Ch : ℝ)⁻¹ := by
  classical
  by_cases hp : Hs h β (col j) ∈ Pe F m
  · have hm : Hs h (-β) (col j) ∉ Pe F m := fun hm => hj (slots_poly h2 β hβ m _ _ hp hm)
    refine le_trans (mass_mono _ unif_nonneg fun c hc => ?_)
      (fold_in_subspace _ unif_nonneg unif_sum rm _ (unif_class rm im) (Pe F m) 0
        (fun i => Hs h (-β) (col i)) j hm)
    simpa using hc.2
  · refine le_trans (mass_mono _ unif_nonneg fun c hc => ?_)
      (fold_in_subspace _ unif_nonneg unif_sum rp _ (unif_class rp ip) (Pe F m) 0
        (fun i => Hs h β (col i)) j hp)
    simpa using hc.1

omit [DecidableEq ι] in
/-- power batching with ONE exponent per term -/
theorem pow_batch {V : Type*} [AddCommGroup V] [Module F V] (P : Submodule F V) (T : ι → V)
    (e : ι → ℕ) (he : Function.Injective e) (ν : ℕ) (hν : ∀ i, e i ≤ ν) (j : ι) (hj : T j ∉ P)
    (Z : Finset F) (hZ : ∀ γ ∈ Z, ∑ i, γ ^ e i • T i ∈ P) : Z.card ≤ ν := by
  obtain ⟨φ, h0, hP⟩ := Submodule.exists_le_ker_of_notMem hj
  have hp : (∑ i, monomial (e i) (φ (T i)) : F[X]) ≠ 0 := by
    intro hz
    have := congrArg (coeff · (e j)) hz
    simp only [finsetSum_coeff, coeff_monomial, coeff_zero] at this
    rw [Finset.sum_eq_single j (fun i _ hi => ite_eq_right fun hh => hi (he hh)) (by simp)] at this
    exact h0 (by simpa using this)
  refine le_trans (card_le_degree_of_subset_roots fun γ hγ => ?_)
    (natDegree_sum_le_of_forall_le Finset.univ (fun i => (monomial (e i) (φ (T i)) : F[X]))
      fun i _ => (natDegree_monomial_le _).trans (hν i))
  have := hP (hZ γ hγ)
  rw [mem_roots hp, IsRoot.def, eval_finsetSum]
  simpa [map_sum, eval_monomial, mul_comm] using this

omit [DecidableEq ι] in
/-- Terms (r_i - v_i)/(Y - z_i) with distinct exponents <= nu. If one term is not a polynomial of degree < n,
the batched sum is a polynomial of degree < n for at most nu values of gamma. -/
theorem quotient_term_gamma (n : ℕ) (r : ι → RatFunc F) (z v : ι → F) (e : ι → ℕ)
    (he : Function.Injective e) (ν : ℕ) (hν : ∀ i, e i ≤ ν) (j : ι)
    (hj : ¬ ∃ g : F[X], g.degree < n ∧ (r j - am (C (v j))) / am (X - C (z j)) = am g)
    (Z : Finset F)
    (hZ : ∀ γ ∈ Z, ∃ q : F[X], q.degree < n ∧
      ∑ i, γ ^ e i • ((r i - am (C (v i))) / am (X - C (z i))) = am q) :
    Z.card ≤ ν := by
  refine pow_batch (Plt F n) (fun i => (r i - am (C (v i))) / am (X - C (z i))) e he ν hν j ?_ Z ?_
  · intro hh
    obtain ⟨g, hg, e'⟩ := mem_Plt.1 hh
    exact hj ⟨g, hg, e'⟩
  · intro γ hγ
    obtain ⟨q, hq, e'⟩ := hZ γ hγ
    exact mem_Plt.2 ⟨q, hq, e'⟩

lemma false_value_no_quotient (p : F[X]) (a z : F) (ha : p.eval z ≠ a) :
    ¬ ∃ q, (am p - am (C a)) / am (X - C z) = am q := by
  rintro ⟨q, hq⟩
  have hz := am_ne (X_sub_C_ne_zero z)
  rw [div_eq_iff hz] at hq
  have e : p - C a = q * (X - C z) :=
    am_inj (by simp only [am, map_sub, map_mul] at hq ⊢; exact hq)
  have := congrArg (eval z) e
  simp only [eval_sub, eval_C, eval_mul, eval_X, sub_self, mul_zero] at this
  exact ha (sub_eq_zero.1 this)

lemma quotients_add (p r q : F[X]) (a b z γ : F) (h : p - C a + (r - C b) = (X - C z) * q) :
    γ • ((am p - am (C a)) / am (X - C z)) + γ • ((am r - am (C b)) / am (X - C z))
      = am (C γ * q) := by
  have hz := am_ne (X_sub_C_ne_zero z)
  have k := congrArg am h
  rw [smul_eq, smul_eq, ← mul_add, ← add_div]
  simp only [am, map_add, map_sub, map_mul] at k hz ⊢
  rw [k, mul_div_cancel_left₀ _ hz]

/-- Without a count of degrees, a different polynomial agrees with g at every point but one. -/
theorem deg_needed [Fintype F] (g : F[X]) (hg : g ≠ 0) (i : F) (hi : i ≠ 0) :
    g * (1 - C i * X) ^ (Fintype.card F - 1) ≠ g ∧
      ∀ ζ, ζ ≠ i⁻¹ → (g * (1 - C i * X) ^ (Fintype.card F - 1)).eval ζ = g.eval ζ := by
  constructor
  · intro h
    have h1 : (1 - C i * X : F[X]) ^ (Fintype.card F - 1) = 1 := by
      have : g * (1 - C i * X) ^ (Fintype.card F - 1) = g * 1 := by rw [mul_one]; exact h
      exact mul_left_cancel₀ hg this
    have h2 := congrArg (eval i⁻¹) h1
    have hc : Fintype.card F - 1 ≠ 0 := by
      have := Fintype.one_lt_card (α := F)
      omega
    rw [eval_pow, eval_sub, eval_one, eval_mul, eval_C, eval_X, mul_inv_cancel₀ hi, sub_self,
      zero_pow hc] at h2
    exact zero_ne_one h2
  · intro ζ hζ
    have : 1 - i * ζ ≠ 0 := by
      intro h
      rw [sub_eq_zero] at h
      exact hζ (eq_inv_of_mul_eq_one_right h.symm)
    simp [FiniteField.pow_card_sub_one_eq_one _ this]

/-- With a shared exponent, two false values at one point cancel. -/
theorem quotient_term_shared_false (f g : F[X]) (z γ : F) :
    (¬ ∃ q, (am f - am (C (f.eval z + 1))) / am (X - C z) = am q) ∧
    (¬ ∃ q, (am g - am (C (g.eval z - 1))) / am (X - C z) = am q) ∧
    ∃ q, γ • ((am f - am (C (f.eval z + 1))) / am (X - C z)) +
      γ • ((am g - am (C (g.eval z - 1))) / am (X - C z)) = am q := by
  refine ⟨false_value_no_quotient f _ z ?_, false_value_no_quotient g _ z ?_, ?_⟩
  · intro h
    exact one_ne_zero (by linear_combination -h : (1:F) = 0)
  · intro h
    exact one_ne_zero (by linear_combination h : (1:F) = 0)
  · obtain ⟨q0, hq0⟩ := dvd_iff_isRoot.2
      (show IsRoot (f + g - C (f.eval z + g.eval z)) z by simp [IsRoot.def])
    refine ⟨C γ * q0, quotients_add f g q0 _ _ z γ ?_⟩
    rw [← hq0]
    simp only [map_add, map_sub, map_one]
    ring

/-- Eq records / written exports: a false r = g, checked at +zeta from true imports. -/
theorem Eq_count {κ : Type*} (h : κ → F[X]) (n D D0 : ℕ) (hn : ∀ k, (h k).natDegree ≤ n)
    (r : Rec κ F) (hD : deg n r ≤ D) (g : F[X]) (dg : g.natDegree ≤ D0) (hne : am g ≠ val h r)
    (Z : Finset F) (hZ : ∀ ζ ∈ Z, ok (fun k => (h k).eval ζ) ζ r ∧
      g.eval ζ = run (fun k => (h k).eval ζ) ζ r) : Z.card ≤ D0 + D := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨ζ0, h0⟩
  · simp
  have ok0 := (hZ ζ0 h0).1
  have := false_identity_core (ι := Unit) (fun _ => 1) (fun _ => (nd h r).1) (fun _ => (nd h r).2) g (fun _ => D) D0
    (fun _ e => (forced h ζ0 r ok0).1 (by simp [e])) (fun _ => (nd_deg h n hn r).1.trans hD)
    (fun _ => (nd_deg h n hn r).2.trans hD) dg (by simpa [← val_nd h ζ0 r ok0] using hne) Z
    (fun ζ hζ => ⟨fun _ => (forced h ζ r (hZ ζ hζ).1).1, by
      simpa [← (forced h ζ r (hZ ζ hζ).1).2] using (hZ ζ hζ).2⟩)
  simpa using this

/-- Two records checked equal at zeta from true imports: if their true values differ, at most D + D' points pass. -/
theorem Eq_count_two {κ : Type*} (h : κ → F[X]) (n D D' : ℕ) (hn : ∀ k, (h k).natDegree ≤ n)
    (r r' : Rec κ F) (hD : deg n r ≤ D) (hD' : deg n r' ≤ D') (hne : val h r ≠ val h r')
    (Z : Finset F) (hZ : ∀ ζ ∈ Z, ok (fun k => (h k).eval ζ) ζ r ∧ ok (fun k => (h k).eval ζ) ζ r' ∧
      run (fun k => (h k).eval ζ) ζ r = run (fun k => (h k).eval ζ) ζ r') : Z.card ≤ D + D' := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨ζ0, h0⟩
  · simp
  obtain ⟨o1, o2, -⟩ := hZ ζ0 h0
  have b0 : (nd h r).2 ≠ 0 := fun e => (forced h ζ0 r o1).1 (by simp [e])
  have b1 : (nd h r').2 ≠ 0 := fun e => (forced h ζ0 r' o2).1 (by simp [e])
  have hp : (nd h r).1 * (nd h r').2 - (nd h r').1 * (nd h r).2 ≠ 0 := by
    intro e
    apply hne
    rw [val_nd h ζ0 r o1, val_nd h ζ0 r' o2, div_eq_div_iff (am_ne b0) (am_ne b1)]
    have := congrArg am (sub_eq_zero.1 e)
    simp only [am, map_mul] at this
    exact this
  have hd : ((nd h r).1 * (nd h r').2 - (nd h r').1 * (nd h r).2).natDegree ≤ D + D' := by
    have a1 := (nd_deg h n hn r).1
    have a2 := (nd_deg h n hn r).2
    have a3 := (nd_deg h n hn r').1
    have a4 := (nd_deg h n hn r').2
    have m1 := natDegree_mul_le (p := (nd h r).1) (q := (nd h r').2)
    have m2 := natDegree_mul_le (p := (nd h r').1) (q := (nd h r).2)
    exact (natDegree_sub_le _ _).trans (max_le (by omega) (by omega))
  refine le_trans (card_le_degree_of_subset_roots fun x hx => ?_) hd
  obtain ⟨p1, p2, e⟩ := hZ x hx
  obtain ⟨q1, q2⟩ := forced h x r p1
  obtain ⟨q3, q4⟩ := forced h x r' p2
  rw [q2, q4, div_eq_div_iff q1 q3] at e
  rw [mem_roots hp, IsRoot.def, eval_sub, eval_mul, eval_mul, e, sub_self]

/-- if the true value is the polynomial he(Y^2)+Y ho(Y^2), the reading Hs is (he + s ho)(Y^2) -/
theorem Hs_poly {κ : Type*} (h2 : (2 : F) ≠ 0) (h : κ → F[X]) (r : Rec κ F) (s ζ : F)
    (o1 : ok (fun k => (h k).eval ζ) ζ r) (o2 : ok (fun k => (h k).eval (-ζ)) (-ζ) r) (he ho : F[X])
    (hv : val h r = am (he.comp (X ^ 2) + X * ho.comp (X ^ 2))) :
    Hs h s r = am ((he + C s * ho).comp (X ^ 2)) := by
  have b0 : (nd h r).2 ≠ 0 := fun e => (forced h ζ r o1).1 (by simp [e])
  have b1 : (nd h r).2.comp (-X) ≠ 0 := fun e => (forced h (-ζ) r o2).1 (by
    simpa [eval_comp] using congrArg (eval ζ) e)
  have e1 : (nd h r).1 = (he.comp (X ^ 2) + X * ho.comp (X ^ 2)) * (nd h r).2 := by
    apply am_inj
    rw [val_nd h ζ r o1, div_eq_iff (am_ne b0)] at hv
    rw [hv, am, am, am, map_mul]
  have e2 : valNeg h r = am (he.comp (X ^ 2) - X * ho.comp (X ^ 2)) := by
    rw [valNeg, div_eq_iff (am_ne b1), e1, am, am, am, ← map_mul]
    congr 1
    simp only [mul_comp, add_comp, comp_assoc, pow_comp, X_comp, neg_sq]; ring
  have e3 : am (X : F[X]) ≠ 0 := am_ne X_ne_zero
  have e5 : (2 : RatFunc F) ≠ 0 := by
    have : RatFunc.C (2:F) ≠ 0 := by simpa using h2
    rwa [map_ofNat] at this
  rw [Hs, hv, e2, slot]
  simp only [am, add_comp, mul_comp, C_comp, map_add, map_sub, map_mul] at *
  field_simp; ring

omit [DecidableEq ι] in
/-- off the events counted by false_identity_points and column_degree_coins the seal's identity is the polynomial identity rd z_o = sum rd(c_j) H_j in F[W] -/
theorem out_identity {κ : Type*} (h2 : (2 : F) ≠ 0) (h : κ → F[X]) (col : ι → Rec κ F) (s ζ : F)
    (c : ι → F) (f : F[X]) (chk : Check h col s c f ζ) (he ho : ι → F[X])
    (hv : ∀ j, val h (col j) = am ((he j).comp (X ^ 2) + X * (ho j).comp (X ^ 2)))
    (hid : am (f.comp (X ^ 2)) = ∑ j, c j • Hs h s (col j)) :
    f = ∑ j, C (c j) * (he j + C s * ho j) := by
  apply expand_injective (R := F) (n := 2) (by norm_num)
  apply am_inj
  rw [map_sum, expand_eq_comp_X_pow, hid, am, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Hs_poly h2 h _ s ζ (chk.2.1 j).1 (chk.2.1 j).2 _ _ (hv j), smul_eq, expand_eq_comp_X_pow,
    mul_comp, C_comp, map_mul]

/-- E exports with counter <= D (+1 for the column (g-1)/Y), Qt of nu terms (counter <= nu(D+1)):
false_identity_points and quotient_term_gamma together stay inside the bound 4(E+nu)D. -/
theorem budget (n D E ν : ℕ) (h : n ≤ D) (hD : 4 ≤ D) (hk : 1 ≤ E + ν) :
    (n + (E * (2 * (D + 1) + 1) + (2 * (ν * (D + 1)) + 1))) + ν ≤ 4 * (E + ν) * D := by
  have a : D ≤ (E + ν) * D := Nat.le_mul_of_pos_left D hk
  have b : (E + ν) * 4 ≤ (E + ν) * D := Nat.mul_le_mul_left _ hD
  nlinarith

/-- Count: at most one accepted challenge per j-line (inv_line_step) gives 1/|C|. -/
theorem one_per_line [Nonempty Ch] (B : (ι → Ch) → Prop) (j : ι)
    (hl : ∀ c : ι → Ch, {a | B (Function.update c j a)}.Subsingleton) :
    mass (unif Ch) B ≤ (Fintype.card Ch : ℝ)⁻¹ := by
  classical
  refine line_mass _ unif_nonneg unif_sum B j _ fun c => ?_
  by_cases hex : ∃ a0, B (Function.update c j a0)
  · obtain ⟨a0, h0⟩ := hex
    rw [Finset.sum_eq_single a0]
    · simp [h0, unif]
    · intro a _ ha
      have : ¬ B (Function.update c j a) := fun hb => ha (hl c hb h0)
      simp [this]
    · simp
  · push Not at hex; simp [hex]

/-- Minimal seal: if feeders lie at lower levels and fed in-good seals are out-good, then all seals are out-good,
or some seal is not out-good, has only out-good feeders, and is unfed (case A) or not in-good (case B). -/
theorem minimal_seal {Sl : Type*} (lv : Sl → ℕ) (feeds : Sl → Sl → Prop)
    (hlv : ∀ a b, feeds a b → lv a < lv b) (fed inG outG : Sl → Prop)
    (h : ∀ s, fed s → inG s → outG s) :
    (∀ s, outG s) ∨
      ∃ s, ¬ outG s ∧ (∀ a, feeds a s → outG a) ∧ (¬ fed s ∨ ¬ inG s) := by
  by_cases hall : ∀ s, outG s
  · exact Or.inl hall
  right
  by_contra hc
  have key : ∀ k s, lv s = k → outG s := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro s hs
      by_contra hn
      have hf : ∀ a, feeds a s → outG a := fun a ha => ih _ (hs ▸ hlv a s ha) a rfl
      by_cases h1 : fed s
      · by_cases h2 : inG s
        · exact hn (h s h1 h2)
        · exact hc ⟨s, hn, hf, Or.inr h2⟩
      · exact hc ⟨s, hn, hf, Or.inl h1⟩
  exact hall fun s => key _ s rfl
end Events

end InheritedNames.SealEventCounts
#print axioms InheritedNames.SealEventCounts.line_mass
#print axioms InheritedNames.SealEventCounts.fold_in_subspace
#print axioms InheritedNames.SealEventCounts.coin_kill_mass
#print axioms InheritedNames.SealEventCounts.coin_kill_rel
#print axioms InheritedNames.SealEventCounts.false_identity_core
#print axioms InheritedNames.SealEventCounts.nd_deg
#print axioms InheritedNames.SealEventCounts.forced
#print axioms InheritedNames.SealEventCounts.val_nd
#print axioms InheritedNames.SealEventCounts.false_identity_points
#print axioms InheritedNames.SealEventCounts.slots_poly
#print axioms InheritedNames.SealEventCounts.check_complete
#print axioms InheritedNames.SealEventCounts.column_degree_coins
#print axioms InheritedNames.SealEventCounts.pow_batch
#print axioms InheritedNames.SealEventCounts.quotient_term_gamma
#print axioms InheritedNames.SealEventCounts.quotient_term_shared_false
#print axioms InheritedNames.SealEventCounts.deg_needed
#print axioms InheritedNames.SealEventCounts.Eq_count
#print axioms InheritedNames.SealEventCounts.Hs_poly
#print axioms InheritedNames.SealEventCounts.out_identity
#print axioms InheritedNames.SealEventCounts.budget
#print axioms InheritedNames.SealEventCounts.one_per_line
#print axioms InheritedNames.SealEventCounts.minimal_seal
#print axioms InheritedNames.SealEventCounts.mem_Plt
#print axioms InheritedNames.SealEventCounts.Eq_count_two
