import Mathlib
/-! g_S = prod (1 - i(x) Y); unique-factorisation induction. -/
open Polynomial
namespace MultisetPolys
variable {F : Type*} [Field F] {α : Type*} [DecidableEq α]

/-- encoding i : α → F*, injective -/
structure Enc (α F : Type*) [Field F] where
  i : α → F
  inj : Function.Injective i
  ne0 : ∀ x, i x ≠ 0

variable (E : Enc α F)

noncomputable def lin (x : α) : F[X] := 1 - C (E.i x) * X
noncomputable def g (S : Multiset α) : F[X] := (S.map (lin E)).prod
def rt (x : α) : F := (E.i x)⁻¹

omit [DecidableEq α] in
lemma rt_inj : Function.Injective (rt E) := fun _ _ h => E.inj (inv_injective h)

omit [DecidableEq α] in
lemma lin_eq (x : α) : lin E x = C (-(E.i x)) * (X - C (rt E x)) := by
  have h : C (E.i x) * C (E.i x)⁻¹ = (1 : F[X]) := by
    rw [← C_mul, mul_inv_cancel₀ (E.ne0 x), C_1]
  simp only [lin, rt, C_neg]
  linear_combination (-1 : F[X]) * h

omit [DecidableEq α] in
/-- Union -/
theorem g_add (S T : Multiset α) : g E (S + T) = g E S * g E T := by
  simp [g]

omit [DecidableEq α] in
lemma g_cons (x : α) (S : Multiset α) : g E (x ::ₘ S) = lin E x * g E S := by simp [g]

omit [DecidableEq α] in
theorem g_eval_zero (S : Multiset α) : (g E S).eval 0 = 1 := by
  induction S using Multiset.induction_on with
  | empty => simp [g]
  | cons x S ih => simp [g_cons, ih, lin]

omit [DecidableEq α] in
lemma g_ne_zero (S : Multiset α) : g E S ≠ 0 := by
  intro h; have := g_eval_zero E S; simp [h] at this

omit [DecidableEq α] in
lemma lin_ne_zero (x : α) : lin E x ≠ 0 := by
  have := g_ne_zero E {x}; simpa [g] using this

omit [DecidableEq α] in
lemma lin_roots (x : α) : (lin E x).roots = {rt E x} := by
  rw [lin_eq, roots_C_mul _ (neg_ne_zero.mpr (E.ne0 x)), roots_X_sub_C]

omit [DecidableEq α] in
theorem g_roots (S : Multiset α) : (g E S).roots = S.map (rt E) := by
  induction S using Multiset.induction_on with
  | empty => simp [g]
  | cons x S ih =>
    rw [g_cons, roots_mul (mul_ne_zero (lin_ne_zero E x) (g_ne_zero E S)), ih, lin_roots]
    simp

omit [DecidableEq α] in
/-- sizes cap themselves: deg g_S = |S| -/
theorem g_natDegree (S : Multiset α) : (g E S).natDegree = S.card := by
  induction S using Multiset.induction_on with
  | empty => simp [g]
  | cons x S ih =>
    rw [g_cons, natDegree_mul (lin_ne_zero E x) (g_ne_zero E S), ih, lin_eq,
      natDegree_C_mul (neg_ne_zero.mpr (E.ne0 x)), natDegree_X_sub_C]
    simp [add_comm]

omit [DecidableEq α] in
theorem g_injective : Function.Injective (g E) := by
  intro S T h
  have := congrArg Polynomial.roots h
  rw [g_roots, g_roots] at this
  exact Multiset.map_injective (rt_inj E) this

omit [DecidableEq α] in
/-- membership and non-membership at 1/i(x) -/
theorem mem_iff (S : Multiset α) (x : α) : (g E S).eval (rt E x) = 0 ↔ x ∈ S := by
  have : rt E x ∈ (g E S).roots ↔ x ∈ S := by
    rw [g_roots, Multiset.mem_map_of_injective (rt_inj E)]
  rw [← this, mem_roots (g_ne_zero E S), IsRoot.def]

/-- Quot: g_{S2} h = g_S gives containment and identifies the quotient; h is arbitrary. -/
theorem quot (S2 S : Multiset α) (h : F[X]) (H : g E S2 * h = g E S) :
    S2 ≤ S ∧ h = g E (S - S2) := by
  have hle : S2 ≤ S := by
    have := roots.le_of_dvd (g_ne_zero E S) (Dvd.intro _ H)
    rw [g_roots, g_roots] at this
    exact (Multiset.map_le_map_iff (rt_inj E)).mp this
  refine ⟨hle, mul_left_cancel₀ (g_ne_zero E S2) ?_⟩
  rw [H, ← g_add, add_comm, tsub_add_cancel_of_le hle]

omit [DecidableEq α] in
/-- Any factorisation with constant terms 1 splits S. -/
theorem split (S : Multiset α) : ∀ h0 h1 : F[X], h0.eval 0 = 1 → h0 * h1 = g E S →
    ∃ S0 S1, S0 + S1 = S ∧ h0 = g E S0 ∧ h1 = g E S1 := by
  induction S using Multiset.induction_on with
  | empty =>
    intro h0 h1 e0 H
    have H' : h0 * h1 = 1 := by simpa [g] using H
    obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp (IsUnit.of_mul_eq_one _ H')
    have : h0 = 1 := by
      rw [← hr] at e0 ⊢; simp at e0; simp [e0]
    refine ⟨0, 0, by simp, by simp [g, this], ?_⟩
    simpa [g, this] using H'
  | cons x S ih =>
    intro h0 h1 e0 H
    have hr : (h0 * h1).eval (rt E x) = 0 := by
      rw [H, mem_iff]; exact Multiset.mem_cons_self _ _
    have key : ∀ p : F[X], p.eval (rt E x) = 0 → ∃ p', p = lin E x * p' := by
      intro p hp
      obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hp
      refine ⟨C (-(E.i x))⁻¹ * q, ?_⟩
      have h : C (-(E.i x)) * C (-(E.i x))⁻¹ = (1 : F[X]) := by
        rw [← C_mul, mul_inv_cancel₀ (neg_ne_zero.mpr (E.ne0 x)), C_1]
      rw [hq, lin_eq]
      linear_combination (-(X - C (rt E x)) * q) * h
    have l0 : (lin E x).eval 0 = 1 := by simp [lin]
    rw [eval_mul, mul_eq_zero] at hr
    rw [g_cons] at H
    rcases hr with hr | hr
    · obtain ⟨p, rfl⟩ := key _ hr
      have e : p.eval 0 = 1 := by simpa [l0] using e0
      obtain ⟨S0, S1, hs, a, b⟩ := ih p h1 e
        (mul_left_cancel₀ (lin_ne_zero E x) (by rw [← H]; ring))
      exact ⟨x ::ₘ S0, S1, by simp [hs], by rw [g_cons, a], b⟩
    · obtain ⟨p, rfl⟩ := key _ hr
      obtain ⟨S0, S1, hs, a, b⟩ := ih h0 p e0
        (mul_left_cancel₀ (lin_ne_zero E x) (by rw [← H]; ring))
      exact ⟨S0, x ::ₘ S1, by simp [hs], a, by rw [g_cons, b]⟩

omit [DecidableEq α] in
/-- u^2 - e Y (1 + aY) = g_S w forces e (i(x)+a) square at every element of S. -/
theorem character (S : Multiset α) (u w : F[X]) (e a : F)
    (H : u ^ 2 - C e * X * (1 + C a * X) = g E S * w) (x : α) (hx : x ∈ S) :
    IsSquare (e * (E.i x + a)) := by
  have h := congrArg (eval (rt E x)) H
  simp only [eval_mul, (mem_iff E S x).mpr hx, eval_sub, eval_pow, eval_C, eval_X, eval_add,
    eval_one, zero_mul] at h
  refine ⟨u.eval (rt E x) * E.i x, ?_⟩
  have hi := E.ne0 x
  have h1 : rt E x * E.i x = 1 := inv_mul_cancel₀ hi
  linear_combination (-(E.i x)^2) * h - (e * E.i x + e * a * (rt E x * E.i x + 1)) * h1

omit [DecidableEq α] in
lemma not_sq {e c : F} (he : ¬ IsSquare e) (hc : c ≠ 0) (h : IsSquare (e * c)) : ¬ IsSquare c := by
  rintro ⟨s, hs⟩
  obtain ⟨t, ht⟩ := h
  have s0 : s ≠ 0 := by rintro rfl; simp at hs; exact hc hs
  exact he ⟨t / s, by field_simp; rw [hs] at ht; linear_combination ht⟩

/-! ### Repeat-free forms of the partition identity -/

lemma no_double (S : Multiset α) (hS : S.Nodup) (x : α) :
    ¬ (X - C (rt E x)) ^ 2 ∣ g E S := by
  classical
  intro h
  have h1 := (le_rootMultiplicity_iff (g_ne_zero E S)).mpr h
  rw [← count_roots, g_roots] at h1
  have := Multiset.nodup_iff_count_le_one.mp (hS.map (rt_inj E)) (rt E x)
  omega

/-- Both repeat-free forms of the partition identity are sound on repeat-free S: form 1 alpha^2 - eY(1+aY) beta^2,
form 2 (1+aY) beta^2 - (Y/e) alpha^2. -/
theorem norm_forms (S : Multiset α) (hS : S.Nodup) (al be : F[X]) (e a : F) (he : e ≠ 0)
    (H : al ^ 2 - C e * X * (1 + C a * X) * be ^ 2 = g E S ∨
         (1 + C a * X) * be ^ 2 - C e⁻¹ * X * al ^ 2 = g E S) (x : α) (hx : x ∈ S) :
    IsSquare (e * (E.i x + a)) := by
  have hi := E.ne0 x
  have h1 : rt E x * E.i x = 1 := inv_mul_cancel₀ hi
  have hr : rt E x ≠ 0 := inv_ne_zero hi
  have hg := (mem_iff E S x).mpr hx
  by_cases hb : be.eval (rt E x) = 0
  · exfalso
    have ha : al.eval (rt E x) = 0 := by
      rcases H with H | H
      · have h := congrArg (eval (rt E x)) H
        simp [hg, hb] at h; exact h
      · have h := congrArg (eval (rt E x)) H
        simp [hg, hb, he, hr] at h; exact h
    have d1 := pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr ha) 2
    have d2 := pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hb) 2
    apply no_double E S hS x
    rcases H with H | H <;> rw [← H]
    · exact dvd_sub d1 (Dvd.dvd.mul_left d2 _)
    · exact dvd_sub (Dvd.dvd.mul_left d2 _) (Dvd.dvd.mul_left d1 _)
  · rcases H with H | H
    · have h := congrArg (eval (rt E x)) H
      simp only [hg, eval_mul, eval_sub, eval_pow, eval_C, eval_X, eval_add, eval_one] at h
      refine ⟨al.eval (rt E x) * E.i x / be.eval (rt E x), ?_⟩
      field_simp
      linear_combination (-(E.i x)^2) * h
        - (be.eval (rt E x))^2 * (e * E.i x + e * a * (rt E x * E.i x + 1)) * h1
    · have h := congrArg (eval (rt E x)) H
      simp only [hg, eval_mul, eval_sub, eval_pow, eval_C, eval_X, eval_add, eval_one] at h
      have h2 : e⁻¹ * e = 1 := inv_mul_cancel₀ he
      refine ⟨al.eval (rt E x) / be.eval (rt E x), ?_⟩
      field_simp
      linear_combination (e * E.i x) * h
        + (- e * a * (be.eval (rt E x))^2 + (al.eval (rt E x))^2) * h1
        + (rt E x * E.i x * (al.eval (rt E x))^2) * h2

/-- The second identity of Part for the side with scalar e and output h: the general form, or, when the
input S has no repeats, either repeat-free form. -/
def Side (S : Multiset α) (e a : F) (h : F[X]) : Prop :=
  (∃ u w : F[X], u ^ 2 - C e * X * (1 + C a * X) = h * w) ∨
  (S.Nodup ∧ ∃ al be : F[X], al ^ 2 - C e * X * (1 + C a * X) * be ^ 2 = h ∨
    (1 + C a * X) * be ^ 2 - C e⁻¹ * X * al ^ 2 = h)

lemma side_sq {S T : Multiset α} (hT : T ≤ S) {e a : F} (he : e ≠ 0) (h : Side S e a (g E T))
    (x : α) (hx : x ∈ T) : IsSquare (e * (E.i x + a)) := by
  rcases h with ⟨u, w, h⟩ | ⟨hS, al, be, h⟩
  · exact character E T u w e a h x hx
  · exact norm_forms E T (Multiset.nodup_of_le hT hS) al be e a he h x hx

open Classical in
/-- Part, with e_0 = 1, e_1 a non-square and a admissible. -/
theorem part (S : Multiset α) (h0 h1 : F[X]) (e1 a : F) (he : ¬ IsSquare e1)
    (ha : ∀ x, E.i x + a ≠ 0) (e0 : h0.eval 0 = 1) (H : h0 * h1 = g E S)
    (H0 : Side S 1 a h0) (H1 : Side S e1 a h1) :
    h0 = g E (S.filter fun x => IsSquare (E.i x + a)) ∧
    h1 = g E (S.filter fun x => ¬ IsSquare (E.i x + a)) := by
  obtain ⟨S0, S1, rfl, rfl, rfl⟩ := split E S h0 h1 e0 H
  have c0 : ∀ x ∈ S0, IsSquare (E.i x + a) := fun x hx => by
    simpa using side_sq E (Multiset.le_add_right _ _) one_ne_zero H0 x hx
  have c1 : ∀ x ∈ S1, ¬ IsSquare (E.i x + a) := fun x hx =>
    not_sq he (ha x) (side_sq E (Multiset.le_add_left _ _) (by rintro rfl; simp at he) H1 x hx)
  rw [Multiset.filter_add, Multiset.filter_add, Multiset.filter_eq_self.mpr c0,
    Multiset.filter_eq_nil.mpr c1, Multiset.filter_eq_self.mpr c1,
    Multiset.filter_eq_nil.mpr (fun x hx => not_not.mpr (c0 x hx))]
  simp

omit [DecidableEq α] in
/-- With a repeat, the first repeat-free form puts {x, x} on side e even when x does not belong there. -/
theorem repeat_form_unsound (x : α) (e a : F) (h : ¬ IsSquare (e * (E.i x + a))) :
    (lin E x) ^ 2 - C e * X * (1 + C a * X) * (0 : F[X]) ^ 2 = g E {x, x} ∧
      ¬ ∀ y ∈ ({x, x} : Multiset α), IsSquare (e * (E.i y + a)) :=
  ⟨by simp [g, sq], fun k => h (k x (by simp))⟩

/-! ### Induction on derivations -/
section DAG
variable {Name : Type*} (view : Name → F[X]) (e1 : F) (sized : Prop) (sz : Name → ℕ)

/-- The identities and size rules of Part. The tail identity for a set 1 + Y h of stated size s says that its
degree is at most s. -/
def PartRec (d d0 d1 : Name) (S : Multiset α) (a : F) : Prop :=
  (∀ x, E.i x + a ≠ 0) ∧ (view d0).eval 0 = 1 ∧ view d0 * view d1 = view d ∧
  Side S 1 a (view d0) ∧ Side S e1 a (view d1) ∧
  (sized → sz d0 + sz d1 = sz d ∧ (view d0).natDegree ≤ sz d0 ∧ (view d1).natDegree ≤ sz d1)

open Classical in
/-- The label d derives the multiset S, through records whose identities hold for the views. The size rules
apply if sized holds. -/
inductive Sem : Name → Multiset α → Prop
  | list (d) (S : Multiset α) : view d = g E S → (sized → sz d = S.card) → Sem d S
  | un (d1 d2 d S1 S2) : Sem d1 S1 → Sem d2 S2 → view d1 * view d2 = view d →
      (sized → sz d1 + sz d2 = sz d) → Sem d (S1 + S2)
  | quot (d1 d2 d S S2) : Sem d S → Sem d2 S2 → view d1 * view d2 = view d →
      (sized → sz d1 + sz d2 = sz d) → Sem d1 (S - S2)
  | part0 (d d0 d1 S a) : Sem d S → PartRec E view e1 sized sz d d0 d1 S a →
      Sem d0 (S.filter fun x => IsSquare (E.i x + a))
  | part1 (d d0 d1 S a) : Sem d S → PartRec E view e1 sized sz d d0 d1 S a →
      Sem d1 (S.filter fun x => ¬ IsSquare (E.i x + a))

/-- Lemma 1(b) along any derivation: the view is the polynomial of the derived multiset, with true size. -/
theorem sem_sound (he : ¬ IsSquare e1) {d : Name} {S : Multiset α} (h : Sem E view e1 sized sz d S) :
    view d = g E S ∧ (sized → sz d = S.card) := by
  classical
  have pt : ∀ d d0 d1 S a, (view d = g E S ∧ (sized → sz d = S.card)) →
      PartRec E view e1 sized sz d d0 d1 S a →
      (view d0 = g E (S.filter fun x => IsSquare (E.i x + a)) ∧
        (sized → sz d0 = (S.filter fun x => IsSquare (E.i x + a)).card)) ∧
      (view d1 = g E (S.filter fun x => ¬ IsSquare (E.i x + a)) ∧
        (sized → sz d1 = (S.filter fun x => ¬ IsSquare (E.i x + a)).card)) := by
    rintro d d0 d1 S a i ⟨ha, e, h, H0, H1, hs⟩
    obtain ⟨p0, p1⟩ := part E S _ _ e1 a he ha e (h.trans i.1) H0 H1
    have c := congrArg Multiset.card (Multiset.filter_add_not (fun x => IsSquare (E.i x + a)) S)
    rw [Multiset.card_add] at c
    refine ⟨⟨p0, fun k => ?_⟩, p1, fun k => ?_⟩ <;>
    · obtain ⟨s1, s2, s3⟩ := hs k
      rw [p0, g_natDegree] at s2; rw [p1, g_natDegree] at s3
      have := i.2 k; omega
  induction h with
  | list d S h hs => exact ⟨h, hs⟩
  | un d1 d2 d S1 S2 _ _ h hs i1 i2 =>
    exact ⟨by rw [← h, i1.1, i2.1, g_add], fun k => by rw [← hs k, i1.2 k, i2.2 k, Multiset.card_add]⟩
  | quot d1 d2 d S S2 _ _ h hs i i2 =>
    obtain ⟨le, e⟩ := MultisetPolys.quot E S2 S _ (by rw [← i.1, ← i2.1, ← h, mul_comm])
    refine ⟨e, fun k => ?_⟩
    have := hs k; have := i.2 k; have := i2.2 k; rw [Multiset.card_sub le]; omega
  | part0 d d0 d1 S a _ r i => convert (pt d d0 d1 S a i r).1
  | part1 d d0 d1 S a _ r i => convert (pt d d0 d1 S a i r).2

/-- Lemma 1(d): one multiset for each label, containment at Quot, the cap on sizes, and true evaluations. -/
theorem sem_consequences (he : ¬ IsSquare e1) :
    (∀ d S T, Sem E view e1 sized sz d S → Sem E view e1 sized sz d T → S = T) ∧
    (∀ d1 d2 d S S2, Sem E view e1 sized sz d S → Sem E view e1 sized sz d2 S2 →
        view d1 * view d2 = view d → S2 ≤ S) ∧
    (∀ d S (n : ℕ) (h : F[X]), Sem E view e1 sized sz d S → view d = 1 + X * h → h.degree < n →
        S.card ≤ n) ∧
    (∀ d S z v, Sem E view e1 sized sz d S → (view d).eval z = v → (g E S).eval z = v) := by
  have ss := fun d S => fun h : Sem E view e1 sized sz d S => (sem_sound E view e1 sized sz he h).1
  refine ⟨fun d S T a b => g_injective E ((ss _ _ a).symm.trans (ss _ _ b)), ?_, ?_, ?_⟩
  · intro d1 d2 d S S2 a b h
    exact (MultisetPolys.quot E S2 S (view d1) (by rw [← ss _ _ a, ← ss _ _ b, ← h, mul_comm])).1
  · intro d S n h a hv hd
    rw [← g_natDegree E, ← ss _ _ a, hv]
    by_cases h0 : h = 0
    · simp [h0]
    · have : h.natDegree < n := (natDegree_lt_iff_degree_lt h0).mpr hd
      refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
      rw [natDegree_X_mul h0]; omega
  · intro d S z v a h; rw [← ss _ _ a, h]
end DAG

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- The example of Section A: over F_7, with a = 0 and e_1 = 3, the set {1, 3} has a valid partition record, in the general form on side 0 and a repeat-free form on side 1. So its side-1 output derives a multiset. -/
theorem part_example :
    let E : Enc (ZMod 7)ˣ (ZMod 7) := ⟨Units.val, Units.val_injective, Units.ne_zero⟩
    let three : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩
    ¬ IsSquare (3 : ZMod 7) ∧
    PartRec E ![g E {1, three}, g E {1}, g E {three}] 3 True ![2, 1, 1] 0 1 2 {1, three} 0 ∧
    ∃ S, Sem E ![g E {1, three}, g E {1}, g E {three}] 3 True ![2, 1, 1] 2 S := by
  intro E three
  suffices h : ¬ IsSquare (3 : ZMod 7) ∧
      PartRec E ![g E {1, three}, g E {1}, g E {three}] 3 True ![2, 1, 1] 0 1 2 {1, three} 0 from
    ⟨h.1, h.2, _, .part1 0 1 2 _ 0 (.list 0 _ (Matrix.cons_val_zero _ _) fun _ => rfl) h.2⟩
  simp only [PartRec, Matrix.cons_val]
  refine ⟨by decide, fun x => by simp [E], g_eval_zero E _, (g_add E {1} {three}).symm,
    Or.inl ⟨1, 1, by simp [g, lin, E]⟩, Or.inr ⟨by decide, C 3, 1, Or.inr ?_⟩,
    fun _ => ⟨trivial, (g_natDegree E _).le, (g_natDegree E _).le⟩⟩
  have : (C (3 : ZMod 7)⁻¹ * X * C 3 ^ 2 : (ZMod 7)[X]) = C 3 * X := by
    rw [mul_right_comm, ← C_pow, ← C_mul, sq, inv_mul_cancel_left₀ (by decide)]
  rw [this]; simp [g, lin, E, three]

/-! ### Batched Ev: a false Ev leaves a pole except for at most nu values of gamma -/

/-- The identity Qt = sum gamma^(j+1) (g_j - v_j)/(Y - z_j) for records j < nu, cleared of denominators over
the distinct points. -/
def QtId [DecidableEq F] (nu : ℕ) (p : ℕ → F[X]) (z v : ℕ → F) (γ : F) (Q : F[X]) : Prop :=
  Q * ∏ y ∈ (Finset.range nu).image z, (X - C y) =
    ∑ j ∈ Finset.range nu, C (γ ^ (j + 1)) * (p j - C (v j)) *
      ∏ y ∈ ((Finset.range nu).image z).erase (z j), (X - C y)

theorem pole [DecidableEq F] (nu : ℕ) (p : ℕ → F[X]) (z v : ℕ → F) (j0 : ℕ) (hj : j0 < nu)
    (hfalse : (p j0).eval (z j0) ≠ v j0) (Γ : Finset F)
    (hΓ : ∀ γ ∈ Γ, ∃ Q, QtId nu p z v γ Q) : Γ.card ≤ nu := by
  set Z := (Finset.range nu).image z with hZ
  let r : ℕ → F := fun j => ((p j).eval (z j0) - v j) * ∏ y ∈ Z.erase (z j), (z j0 - y)
  let P : F[X] := ∑ j ∈ Finset.range nu, monomial (j + 1) (r j)
  have hc : P.coeff (j0 + 1) = r j0 := by
    simp [P, finset_sum_coeff, coeff_monomial, hj]
  have hr : r j0 ≠ 0 := by
    refine mul_ne_zero (sub_ne_zero.mpr hfalse) (Finset.prod_ne_zero_iff.mpr ?_)
    intro y hy; exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hy).symm
  have P0 : P ≠ 0 := by intro h; rw [h] at hc; exact hr (by simpa using hc.symm)
  have hd : P.natDegree ≤ nu := natDegree_sum_le_of_forall_le _ _ (fun j hj' =>
    (natDegree_monomial_le _).trans (by have := Finset.mem_range.mp hj'; omega))
  have hsub : Γ.val ⊆ P.roots := by
    intro γ hγ
    obtain ⟨Q, hQ⟩ := hΓ γ hγ
    have h := congrArg (eval (z j0)) hQ
    have hz : z j0 ∈ Z := Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)
    have h0 : ∏ y ∈ Z, (z j0 - y) = 0 := Finset.prod_eq_zero hz (sub_self _)
    simp only [eval_mul, eval_prod, eval_finset_sum, eval_sub, eval_X, eval_C, ← hZ, h0,
      mul_zero] at h
    rw [mem_roots P0, IsRoot.def]
    simp only [P, eval_finset_sum, eval_monomial, r]
    rw [h]; exact Finset.sum_congr rfl (fun j _ => by ring)
  exact (card_le_degree_of_subset_roots hsub).trans hd

/-- a false identity of degree ≤ m holds at ≤ m points zeta -/
theorem false_identity (p q : F[X]) (h : p ≠ q) (m : ℕ) (hp : p.natDegree ≤ m)
    (hq : q.natDegree ≤ m) (Z : Finset F) (hZ : ∀ ζ ∈ Z, p.eval ζ = q.eval ζ) : Z.card ≤ m := by
  have h0 : p - q ≠ 0 := sub_ne_zero.mpr h
  have : Z.val ⊆ (p - q).roots := fun ζ hζ => by
    rw [mem_roots h0, IsRoot.def, eval_sub, hZ ζ hζ, sub_self]
  exact (card_le_degree_of_subset_roots this).trans
    ((natDegree_sub_le _ _).trans (max_le hp hq))

end MultisetPolys
#print axioms MultisetPolys.g_add
#print axioms MultisetPolys.quot
#print axioms MultisetPolys.split
#print axioms MultisetPolys.part
#print axioms MultisetPolys.part_example
#print axioms MultisetPolys.sem_sound
#print axioms MultisetPolys.sem_consequences
#print axioms MultisetPolys.repeat_form_unsound
#print axioms MultisetPolys.norm_forms
#print axioms MultisetPolys.pole
#print axioms MultisetPolys.false_identity
