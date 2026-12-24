import MoulinMajority.Live.Hints.Plan
import Moulin.Live.Proof.Gap
/-! # A uniform challenge passes the filter with chance at least 0.117

The filter's sum is a diagonal part of at most 1,176 and a part with mean 0 and variance at most 42,091. Cantelli's inequality
bounds the chance that the second part reaches 75. -/
noncomputable section
set_option linter.constructorNameAsVariable false
namespace MoulinMajority.Live.Hints
open Common Finset Common.Challenge Moulin.Live Classical
attribute [local irreducible] ball
namespace Share

/-! ## Terms that share their odd places -/
def O (a a' b b' j : ℕ) : Prop := ((j = a ∨ j = a') ∧ ¬ (j = b ∨ j = b')) ∨ ((j = b ∨ j = b') ∧ ¬ (j = a ∨ j = a'))
theorem O.mem {x x' y y' j : ℕ} (h : O x x' y y' j) : x = j ∨ x' = j ∨ y = j ∨ y' = j := by
  rcases h with ⟨h | h, -⟩ | ⟨h | h, -⟩ <;> simp [h]
theorem four {a a' b b' x x' y y' : ℕ} (h2 : a ≠ b) (h3 : a ≠ b') (h4 : a' ≠ b) (h5 : a' ≠ b')
    (h : ∀ j, O a a' b b' j ↔ O x x' y y' j) :
    (x = a ∨ x' = a ∨ y = a ∨ y' = a) ∧ (x = a' ∨ x' = a' ∨ y = a' ∨ y' = a') ∧ (x = b ∨ x' = b ∨ y = b ∨ y' = b) ∧
      (x = b' ∨ x' = b' ∨ y = b' ∨ y' = b') :=
  ⟨((h a).1 (.inl ⟨.inl rfl, not_or.2 ⟨h2, h3⟩⟩)).mem, ((h a').1 (.inl ⟨.inr rfl, not_or.2 ⟨h4, h5⟩⟩)).mem,
    ((h b).1 (.inr ⟨.inl rfl, not_or.2 ⟨h2.symm, h4.symm⟩⟩)).mem, ((h b').1 (.inr ⟨.inr rfl, not_or.2 ⟨h3.symm, h5.symm⟩⟩)).mem⟩
theorem generic {k l a a' b b' x x' y y' : ℕ} (k1 : 1 ≤ k) (k2 : k ≤ 127) (l1 : 1 ≤ l) (l2 : l ≤ 127)
    (ha : a < 256) (hb : b < 256) (ea : a' = (a + k) % 256) (eb : b' = (b + k) % 256)
    (ex : x' = (x + l) % 256) (ey : y' = (y + l) % 256) (h1 : a ≠ a') (h2 : a ≠ b) (h3 : a ≠ b') (h4 : a' ≠ b) (h5 : a' ≠ b') (h6 : b ≠ b')
    (p1 : x = a ∨ x' = a ∨ y = a ∨ y' = a) (p2 : x = a' ∨ x' = a' ∨ y = a' ∨ y' = a') (p3 : x = b ∨ x' = b ∨ y = b ∨ y' = b)
    (p4 : x = b' ∨ x' = b' ∨ y = b' ∨ y' = b') :
    (l = k ∧ (x = a ∧ y = b ∨ x = b ∧ y = a)) ∨ ((a + l) % 256 = b ∧ (x = a ∧ y = a' ∨ x = a' ∧ y = a)) ∨
      ((b + l) % 256 = a ∧ (x = b ∧ y = b' ∨ x = b' ∧ y = b)) ∨ ((a + 128) % 256 = b ∧ l + k = 128 ∧ (x = b' ∧ y = a' ∨ x = a' ∧ y = b')) := by
  rcases p1 with p1 | p1 | p1 | p1 <;> rcases p2 with p2 | p2 | p2 | p2 <;> first | exact absurd (p1.symm.trans p2) h1 | skip
  all_goals rcases p3 with p3 | p3 | p3 | p3 <;> first | exact absurd (p1.symm.trans p3) h2 | exact absurd (p2.symm.trans p3) h4 | skip
  all_goals rcases p4 with p4 | p4 | p4 | p4 <;>
    first | exact absurd (p1.symm.trans p4) h3 | exact absurd (p2.symm.trans p4) h5 | exact absurd (p3.symm.trans p4) h6 | skip
  all_goals clear h1 h3 h4 h5 h6
  all_goals first
    | exact .inl ⟨by omega, .inl ⟨p1, p3⟩⟩ | exact .inl ⟨by omega, .inr ⟨p3, p1⟩⟩
    | exact .inr (.inl ⟨by omega, .inl ⟨p1, p2⟩⟩) | exact .inr (.inl ⟨by omega, .inr ⟨p2, p1⟩⟩)
    | exact .inr (.inr (.inl ⟨by omega, .inl ⟨p3, p4⟩⟩)) | exact .inr (.inr (.inl ⟨by omega, .inr ⟨p4, p3⟩⟩))
    | exact .inr (.inr (.inr ⟨by omega, by omega, .inl ⟨p4, p2⟩⟩)) | exact .inr (.inr (.inr ⟨by omega, by omega, .inr ⟨p2, p4⟩⟩))
    | (exfalso; omega)
theorem line {k l a b b' x x' y y' : ℕ} (k1 : 1 ≤ k) (k2 : k ≤ 127) (l1 : 1 ≤ l) (l2 : l ≤ 127)
    (hx : x < 256) (hy : y < 256) (ea : b = (a + k) % 256) (eb : b' = (b + k) % 256)
    (ex : x' = (x + l) % 256) (ey : y' = (y + l) % 256) (g3 : x ≠ y) (h : ∀ j, O a b b b' j ↔ O x x' y y' j) :
    (l = k ∧ (x = a ∧ y = b ∨ x = b ∧ y = a)) ∨ (l + k = 128 ∧ (x = b' ∧ y = (b + 128) % 256 ∨ x = (b + 128) % 256 ∧ y = b')) := by
  have two (j) (e : O x x' y y' j) : j = a ∨ j = b' := by have := (h j).2 e; unfold O at this; tauto
  have g4 : x' ≠ y' := by omega
  clear h
  by_cases c1 : x' = y
  · have n : x ≠ y' := by omega
    rcases two x (.inl ⟨.inl rfl, not_or.2 ⟨g3, n⟩⟩) with e | e <;>
      rcases two y' (.inr ⟨.inr rfl, not_or.2 ⟨n.symm, g4.symm⟩⟩) with e' | e' <;> clear two g3 g4
    exacts [absurd (e.trans e'.symm) n, .inl ⟨by omega, .inl ⟨e, by omega⟩⟩, .inr ⟨by omega, .inl ⟨e, by omega⟩⟩, absurd (e.trans e'.symm) n]
  by_cases c2 : x = y'
  · rcases two y (.inr ⟨.inl rfl, not_or.2 ⟨g3.symm, Ne.symm c1⟩⟩) with e | e <;>
      rcases two x' (.inl ⟨.inr rfl, not_or.2 ⟨c1, g4⟩⟩) with e' | e' <;> clear two g3 g4
    exacts [absurd (e'.trans e.symm) c1, .inl ⟨by omega, .inr ⟨by omega, e⟩⟩, .inr ⟨by omega, .inr ⟨by omega, e⟩⟩, absurd (e'.trans e.symm) c1]
  have u := two x (.inl ⟨.inl rfl, not_or.2 ⟨g3, c2⟩⟩)
  have v := two y (.inr ⟨.inl rfl, not_or.2 ⟨g3.symm, Ne.symm c1⟩⟩)
  have w := two x' (.inl ⟨.inr rfl, not_or.2 ⟨c1, g4⟩⟩)
  have : x ≠ x' := by omega
  clear two ea eb ex ey
  omega

/-! ## Sums over the ball -/
theorem sum_odd (w : ℕ) (n : Fin 256 → ℕ) (j : Fin 256) (hodd : Odd (n j)) : ∑ c ∈ ball w, ∏ i, (c i : ℝ) ^ n i = 0 := by
  rw [sum_ball_prod w fun i x => (x : ℝ) ^ n i]
  refine sum_eq_zero fun S _ => prod_eq_zero (mem_univ j) ?_
  split_ifs
  · push_cast; rw [hodd.neg_one_pow, one_pow]; ring
  · push_cast; exact zero_pow hodd.pos.ne'
theorem sum_hit (J : Finset (Fin 256)) (hJ : #J ≤ 49) :
    ∑ c ∈ ball 49, ∏ j ∈ J, (c j : ℝ) ^ 2 = 2 ^ 49 * Nat.choose (256 - #J) (49 - #J) := by
  have h := sum_ball_prod 49 fun i x => if i ∈ J then (x : ℝ) ^ 2 else 1
  simp only [prod_ite_mem, univ_inter] at h
  have e := card_filter_powersetCard_subset J (univ : Finset (Fin 256)) 49 (subset_univ _) hJ
  rw [card_univ, Fintype.card_fin] at e
  rw [h, ← e, card_filter]; push_cast; rw [mul_sum]
  refine sum_congr rfl fun S hS => ?_
  by_cases sub : J ⊆ S
  · rw [if_pos sub, mul_one, ← (mem_powersetCard.1 hS).2, ← prod_const (s := S) (2 : ℝ),
      ← prod_subset (subset_univ S) fun x _ hx => by simp [hx, mt (@sub x) hx]]
    refine prod_congr rfl fun x hx => ?_
    rw [if_pos hx]; split_ifs <;> norm_num
  · obtain ⟨x, hx, hn⟩ := not_subset.1 sub
    rw [if_neg sub, mul_zero]
    exact prod_eq_zero (mem_univ x) (by simp [hx, hn])
theorem hit_four : (2 : ℝ) ^ 49 * Nat.choose 252 45 ≤ #(ball 49) * 0.0012122 := by
  have : 10000000 * Nat.choose 252 45 ≤ Nat.choose 256 49 * 12122 := by
    rw [Nat.choose_eq_descFactorial_div_factorial, Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  have r : (10000000 : ℝ) * Nat.choose 252 45 ≤ Nat.choose 256 49 * 12122 := by exact_mod_cast this
  rw [card_ball]; push_cast
  generalize (Nat.choose 252 45 : ℝ) = x at r ⊢
  generalize (Nat.choose 256 49 : ℝ) = y at r ⊢
  nlinarith
theorem hit_three : (2 : ℝ) ^ 49 * Nat.choose 253 46 ≤ #(ball 49) * 0.0066669 := by
  have : 10000000 * Nat.choose 253 46 ≤ Nat.choose 256 49 * 66669 := by
    rw [Nat.choose_eq_descFactorial_div_factorial, Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  have r : (10000000 : ℝ) * Nat.choose 253 46 ≤ Nat.choose 256 49 * 66669 := by exact_mod_cast this
  rw [card_ball]; push_cast
  generalize (Nat.choose 253 46 : ℝ) = x at r ⊢
  generalize (Nat.choose 256 49 : ℝ) = y at r ⊢
  nlinarith

/-! ## Terms of the filter's sum -/
abbrev Term := Fin 256 × Fin 256 × Fin 256
def steps : Finset (Fin 256) := {k | 1 ≤ k.val ∧ k.val ≤ 127}
def terms : Finset Term := {T | (1 ≤ T.1.val ∧ T.1.val ≤ 127) ∧ T.2.1 ≠ T.2.2}
def mono (T : Term) (c : Fin 256 → ℤ) : ℝ := (c T.2.1 : ℝ) * c (T.2.1 + T.1) * c T.2.2 * c (T.2.2 + T.1)
def OddIn (T : Term) (j : ℕ) : Prop := O T.2.1.val (T.2.1 + T.1).val T.2.2.val (T.2.2 + T.1).val j
def Alike (T T' : Term) : Prop := ∀ j, OddIn T j ↔ OddIn T' j
theorem mono_eq (T : Term) (c : Fin 256 → ℤ) : mono T c = ∏ i, (c i : ℝ) ^ mult i T.2.1 (T.2.1 + T.1) T.2.2 (T.2.2 + T.1) := by
  simp only [← factor_eq, prod_four, mono]
theorem mem_terms {T : Term} : T ∈ terms ↔ (1 ≤ T.1.val ∧ T.1.val ≤ 127) ∧ T.2.1.val ≠ T.2.2.val := by
  simp [terms, Fin.ext_iff]
attribute [local irreducible] terms
theorem mem_steps {k : Fin 256} : k ∈ steps ↔ 1 ≤ k.val ∧ k.val ≤ 127 := by simp [steps]
theorem parity (p q r s : Prop) [Decidable p] [Decidable q] [Decidable r] [Decidable s] (h : ¬ (p ∧ q)) (h' : ¬ (r ∧ s)) :
    Odd ((if p then 1 else 0) + (if q then 1 else 0) + (if r then 1 else 0) + (if s then 1 else 0) : ℕ) ↔
      ((p ∨ q) ∧ ¬ (r ∨ s)) ∨ ((r ∨ s) ∧ ¬ (p ∨ q)) := by
  by_cases p <;> by_cases q <;> by_cases r <;> by_cases s <;> simp_all [Nat.odd_iff]
theorem odd_mult {T : Term} (h : T ∈ terms) (j : Fin 256) : Odd (mult j T.2.1 (T.2.1 + T.1) T.2.2 (T.2.2 + T.1)) ↔ OddIn T j := by
  obtain ⟨⟨k1, k2⟩, -⟩ := mem_terms.1 h
  have ne (a : Fin 256) : ¬ (j = a ∧ j = a + T.1) := fun e => by
    have := congrArg Fin.val (e.1.symm.trans e.2); have := Fin.val_add a T.1; have := a.2; omega
  simp only [OddIn, O, ← Fin.ext_iff]
  exact parity _ _ _ _ (ne _) (ne _)
theorem cross_zero {T T' : Term} (h : T ∈ terms) (h' : T' ∈ terms) (n : ¬ Alike T T') : ∑ c ∈ ball 49, mono T c * mono T' c = 0 := by
  obtain ⟨j, hj⟩ := not_forall.1 n
  have lt : j < 256 := by
    by_contra big
    have := T.2.1.2; have := (T.2.1 + T.1).2; have := T.2.2.2; have := (T.2.2 + T.1).2
    have := T'.2.1.2; have := (T'.2.1 + T'.1).2; have := T'.2.2.2; have := (T'.2.2 + T'.1).2
    refine hj (iff_of_false ?_ ?_) <;> (unfold OddIn O; omega)
  simp only [mono_eq, ← prod_mul_distrib, ← pow_add]
  refine sum_odd 49 _ ⟨j, lt⟩ ?_
  have e := odd_mult h ⟨j, lt⟩; have e' := odd_mult h' ⟨j, lt⟩
  rw [Nat.odd_add, ← Nat.not_odd_iff_even, e, e']
  exact ⟨fun x y => hj (iff_of_true x y), fun y => by_contra fun x => hj (iff_of_false x y)⟩
theorem mono_zero {T : Term} (h : T ∈ terms) : ∑ c ∈ ball 49, mono T c = 0 := by
  obtain ⟨⟨k1, k2⟩, ne⟩ := mem_terms.1 h
  have ea := Fin.val_add T.2.1 T.1; have eb := Fin.val_add T.2.2 T.1
  have := T.2.1.2; have := T.2.2.2
  simp only [mono_eq]
  by_cases c : T.2.1.val = (T.2.2 + T.1).val
  · exact sum_odd 49 _ (T.2.1 + T.1) ((odd_mult h _).2 (by unfold OddIn O; omega))
  · exact sum_odd 49 _ T.2.1 ((odd_mult h _).2 (by unfold OddIn O; omega))
theorem class_le {T : Term} (h : T ∈ terms) : #{T' ∈ terms | Alike T T'} ≤ 4 := by
  obtain ⟨k, a, b⟩ := T
  obtain ⟨⟨k1, k2⟩, ne⟩ := mem_terms.1 h
  have ea := Fin.val_add a k; have eb := Fin.val_add b k
  have ha := a.2; have hb := b.2
  dsimp only at k1 k2 ne
  have key (l u v : ℕ) (H : ∀ T' ∈ terms, Alike (k, a, b) T' → (T'.1.val = k ∧ (T'.2.1.val = a ∧ T'.2.2.val = b ∨ T'.2.1.val = b ∧ T'.2.2.val = a)) ∨
      (T'.1.val = l ∧ (T'.2.1.val = u ∧ T'.2.2.val = v ∨ T'.2.1.val = v ∧ T'.2.2.val = u))) : #{T' ∈ terms | Alike (k, a, b) T'} ≤ 4 := by
    refine (card_le_card_of_injOn (t := {(k.val, a.val, b.val), (k.val, b.val, a.val), (l, u, v), (l, v, u)})
      (fun T' => (T'.1.val, T'.2.1.val, T'.2.2.val)) (fun T' m => ?_) fun x _ y _ e => ?_).trans card_le_four
    · have := H T' (mem_filter.1 m).1 (mem_filter.1 m).2
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      tauto
    · simp only [Prod.mk.injEq] at e
      exact Prod.ext (Fin.ext e.1) (Prod.ext (Fin.ext e.2.1) (Fin.ext e.2.2))
  by_cases c1 : (a + k).val = b
  · refine key (128 - k) (b + k).val ((b + 128) % 256) fun T' m al => ?_
    obtain ⟨⟨l1, l2⟩, g⟩ := mem_terms.1 m
    refine (line k1 k2 l1 l2 T'.2.1.2 T'.2.2.2 (c1.symm.trans ea) eb (Fin.val_add ..) (Fin.val_add ..) g fun j => ?_).imp id
      (And.imp_left fun e => by omega)
    rw [← c1]; exact (show O a (a + k).val (a + k).val (b + k).val j ↔ O a (a + k).val b (b + k).val j by rw [c1]).trans (al j)
  by_cases c2 : (b + k).val = a
  · refine key (128 - k) (a + k).val ((a + 128) % 256) fun T' m al => ?_
    obtain ⟨⟨l1, l2⟩, g⟩ := mem_terms.1 m
    refine (line k1 k2 l1 l2 T'.2.1.2 T'.2.2.2 (c2.symm.trans eb) ea (Fin.val_add ..) (Fin.val_add ..) g fun j => ?_).imp
      (And.imp_right fun e => by tauto) (And.imp_left fun e => by omega)
    exact (show O b a a (a + k).val j ↔ O a (a + k).val b (b + k).val j by rw [c2]; exact or_comm).trans (al j)
  have n1 : a.val ≠ (a + k).val := by omega
  have n5 : (a + k).val ≠ (b + k).val := by omega
  have n6 : b.val ≠ (b + k).val := by omega
  have gen (T' : Term) (m : T' ∈ terms) (al : Alike (k, a, b) T') := by
    obtain ⟨⟨l1, l2⟩, g⟩ := mem_terms.1 m
    obtain ⟨p1, p2, p3, p4⟩ := four ne (Ne.symm c2) c1 n5 al
    exact And.intro (And.intro l1 l2) (generic k1 k2 l1 l2 ha hb ea eb (Fin.val_add ..) (Fin.val_add ..) n1 ne (Ne.symm c2) c1 n5 n6 p1 p2 p3 p4)
  clear n1 n5 n6 c1 c2 ea eb
  by_cases d1 : (a + 128) % 256 = b.val
  · refine key (128 - k) (b + k).val (a + k).val fun T' m al => ?_
    obtain ⟨l, e | e | e | e⟩ := gen T' m al
    exacts [.inl e, absurd e.1 (by omega), absurd e.1 (by omega), .inr ⟨by omega, e.2.2⟩]
  by_cases d2 : (b.val + 256 - a.val) % 256 ≤ 127
  · refine key ((b.val + 256 - a.val) % 256) a (a + k).val fun T' m al => ?_
    obtain ⟨l, e | e | e | e⟩ := gen T' m al
    exacts [.inl e, .inr ⟨by have := e.1; clear e; omega, e.2⟩, absurd e.1 (by clear e; omega), absurd e.1 d1]
  · refine key ((a.val + 256 - b.val) % 256) b (b + k).val fun T' m al => ?_
    obtain ⟨l, e | e | e | e⟩ := gen T' m al
    exacts [.inl e, absurd e.1 (by clear e; omega), .inr ⟨by have := e.1; clear e; omega, e.2⟩, absurd e.1 d1]
theorem mono_sq_le {T : Term} {c : Fin 256 → ℤ} (hc : c ∈ ball 49) {J : Finset (Fin 256)}
    (hJ : ∀ j ∈ J, j = T.2.1 ∨ j = T.2.1 + T.1 ∨ j = T.2.2 ∨ j = T.2.2 + T.1) : mono T c ^ 2 ≤ ∏ j ∈ J, (c j : ℝ) ^ 2 := by
  by_cases z : mono T c = 0
  · rw [z, zero_pow two_ne_zero]; exact prod_nonneg fun _ _ => sq_nonneg _
  have one (j : Fin 256) (h : (c j : ℝ) ≠ 0) : (c j : ℝ) ^ 2 = 1 := by
    rcases (mem_ball.1 hc).1 j with e | e | e <;> simp_all
  simp only [mono, mul_eq_zero, not_or] at z
  rw [prod_eq_one fun j hj => one j (by rcases hJ j hj with rfl | rfl | rfl | rfl <;> tauto), mono, mul_pow, mul_pow, mul_pow,
    one _ z.1.1.1, one _ z.1.1.2, one _ z.1.2, one _ z.2]
  norm_num
theorem sq_le {T : Term} (h : T ∈ terms) : ∑ c ∈ ball 49, mono T c ^ 2 ≤ #(ball 49) *
    (0.0012122 + (if T.2.2 = T.2.1 + T.1 then 0.0066669 else 0) + if T.2.2 = T.2.1 - T.1 then 0.0066669 else 0) := by
  obtain ⟨k, a, b⟩ := T
  obtain ⟨⟨k1, k2⟩, ne⟩ := mem_terms.1 h
  have ea := Fin.val_add a k; have eb := Fin.val_add b k
  have ha := a.2; have hb := b.2
  have N : (0 : ℝ) ≤ #(ball 49) := Nat.cast_nonneg _
  dsimp only at k1 k2 ne ⊢
  have use (J : Finset (Fin 256)) (hJ : ∀ j ∈ J, j = a ∨ j = a + k ∨ j = b ∨ j = b + k) (n : ℕ) (e : #J = n) (hn : n ≤ 49) :
      ∑ c ∈ ball 49, mono (k, a, b) c ^ 2 ≤ 2 ^ 49 * Nat.choose (256 - n) (49 - n) :=
    (sum_le_sum fun c hc => mono_sq_le hc hJ).trans_eq (by rw [sum_hit J (e ▸ hn), e])
  by_cases c1 : b = a + k
  · have := (use {a, a + k, b + k} (by simp) 3 (card_eq_three.2 ⟨_, _, _, by rw [Ne, Fin.ext_iff]; omega,
      by rw [Ne, Fin.ext_iff]; have := congrArg Fin.val c1; omega, by rw [Ne, Fin.ext_iff]; have := congrArg Fin.val c1; omega, rfl⟩)
      (by norm_num)).trans hit_three
    rw [if_pos c1]; split_ifs <;> nlinarith
  by_cases c2 : b = a - k
  · have c2' : (b + k).val = a := by rw [c2, sub_add_cancel]
    have := (use {a, a + k, b} (by simp) 3 (card_eq_three.2 ⟨_, _, _, by rw [Ne, Fin.ext_iff]; omega,
      by rw [Ne, Fin.ext_iff]; omega, by rw [Ne, Fin.ext_iff]; omega, rfl⟩) (by norm_num)).trans hit_three
    rw [if_neg c1, if_pos c2]; nlinarith
  have n1 : b.val ≠ (a + k).val := fun e => c1 (Fin.ext e)
  have n2 : (b + k).val ≠ a := fun e => c2 (by rw [← Fin.ext e, add_sub_cancel_right])
  have := (use {a, a + k, b, b + k} (by simp) 4 (by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair] <;> simp only [mem_insert, mem_singleton, Ne, Fin.ext_iff] <;> omega)
    (by norm_num)).trans hit_four
  rw [if_neg c1, if_neg c2]; nlinarith
theorem card_steps : #steps = 127 := by decide +kernel
theorem total_sq : ∑ T ∈ terms, ∑ c ∈ ball 49, mono T c ^ 2 ≤ #(ball 49) * (127 * (256 * (256 * 0.0012122 + 2 * 0.0066669))) := by
  have N : (0 : ℝ) ≤ #(ball 49) := Nat.cast_nonneg _
  refine (sum_le_sum fun T h => sq_le h).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (t := steps ×ˢ univ) (fun T h => ?_) fun T _ _ => by positivity).trans_eq ?_) N
  · simpa only [mem_product, mem_steps, mem_univ, and_true] using (mem_terms.1 h).1
  · rw [sum_product]
    simp only [Fintype.sum_prod_type, sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, card_steps, nsmul_eq_mul]
    norm_num
theorem second (s : Term → ℝ) (hs : ∀ T, s T ^ 2 = 1) : ∑ c ∈ ball 49, (∑ T ∈ terms, s T * mono T c) ^ 2 ≤ #(ball 49) * 42091 := by
  let M (T : Term) := ∑ c ∈ ball 49, mono T c ^ 2
  have M0 (T) : 0 ≤ M T := sum_nonneg fun _ _ => sq_nonneg _
  have half : ∑ T ∈ terms, ∑ T' ∈ terms, (if Alike T T' then M T / 2 else 0) ≤ 2 * ∑ T ∈ terms, M T := by
    rw [mul_sum]
    refine sum_le_sum fun T h => ?_
    have : (#{T' ∈ terms | Alike T T'} : ℝ) ≤ 4 := by exact_mod_cast class_le h
    rw [← sum_filter, sum_const, nsmul_eq_mul]; nlinarith [M0 T]
  have pair (T) (h : T ∈ terms) (T') (h' : T' ∈ terms) : ∑ c ∈ ball 49, s T * mono T c * (s T' * mono T' c) ≤
      (if Alike T T' then M T / 2 else 0) + if Alike T' T then M T' / 2 else 0 := by
    by_cases al : Alike T T'
    · rw [if_pos al, if_pos (show Alike T' T from fun j => (al j).symm), ← add_div, ← sum_add_distrib, sum_div]
      refine sum_le_sum fun c _ => ?_
      nlinarith [sq_nonneg (s T * mono T c - s T' * mono T' c), hs T, hs T', mul_pow (s T) (mono T c) 2, mul_pow (s T') (mono T' c) 2]
    · rw [if_neg al, if_neg fun h : Alike T' T => al fun j => (h j).symm, add_zero]
      simp only [mul_mul_mul_comm (s T)]
      rw [← mul_sum, cross_zero h h' al, mul_zero]
  calc _ = ∑ T ∈ terms, ∑ T' ∈ terms, ∑ c ∈ ball 49, s T * mono T c * (s T' * mono T' c) := by
        simp only [sq, sum_mul_sum]
        rw [sum_comm]; exact sum_congr rfl fun T _ => sum_comm
    _ ≤ ∑ T ∈ terms, ∑ T' ∈ terms, ((if Alike T T' then M T / 2 else 0) + if Alike T' T then M T' / 2 else 0) :=
        sum_le_sum fun T h => sum_le_sum fun T' h' => pair T h T' h'
    _ ≤ 4 * ∑ T ∈ terms, M T := by
        simp only [sum_add_distrib]
        rw [sum_comm (f := fun T T' => if Alike T' T then M T' / 2 else 0)]; linarith
    _ ≤ _ := by have := total_sq; have N : (0 : ℝ) ≤ #(ball 49) := Nat.cast_nonneg _; nlinarith

/-! ## The diagonal and the split -/
theorem diagonal {c : Fin 256 → ℤ} (hc : c ∈ ball 49) : ∑ k ∈ steps, ∑ a, ((c a : ℝ) * c (a + k)) ^ 2 ≤ 1176 := by
  let g (k : Fin 256) : ℝ := ∑ a, ((c a : ℝ) * c (a + k)) ^ 2
  have w : ∑ a, (c a : ℝ) ^ 2 = 49 := by simpa only [sq, Nat.cast_ofNat] using sum_sq_coeff hc
  have all : ∑ k, g k = 49 * 49 := by
    rw [sum_comm]
    simp only [mul_pow, ← mul_sum]
    have e (a : Fin 256) : ∑ k, (c (a + k) : ℝ) ^ 2 = 49 := (Equiv.sum_comp (Equiv.addLeft a) fun x => (c x : ℝ) ^ 2).trans w
    simp only [e]
    rw [← sum_mul, w]
  have zero : g 0 = 49 := by
    rw [← w]
    refine sum_congr rfl fun a _ => ?_
    rw [add_zero]; rcases (mem_ball.1 hc).1 a with e | e | e <;> simp [e]
  have neg (k) : g (-k) = g k := by
    refine (Equiv.sum_comp (Equiv.addRight k) _).symm.trans (sum_congr rfl fun a _ => ?_)
    simp only [Equiv.coe_addRight, add_neg_cancel_right]; ring
  have two : ∑ k ∈ steps.image Neg.neg, g k = ∑ k ∈ steps, g k := by
    rw [sum_image fun _ _ _ _ e => neg_injective e]; simp only [neg]
  have dj : Disjoint steps (steps.image Neg.neg) := by decide +kernel
  have z : (0 : Fin 256) ∉ steps ∪ steps.image Neg.neg := by decide +kernel
  have := sum_le_univ_sum_of_nonneg (s := insert 0 (steps ∪ steps.image Neg.neg)) (f := g) fun k => sum_nonneg fun _ _ => sq_nonneg _
  rw [sum_insert z, sum_union dj, two, zero, all] at this
  linarith
def mark (k a : Fin 256) : ℝ := (if -a ≤ k then 1 else -1) * (if -a = 0 then 1 else -1)
theorem mark_sq (k a) : mark k a ^ 2 = 1 := by unfold mark; split_ifs <;> norm_num
theorem split_sum (c : Fin 256 → ℤ) : ((Moulin.sides fun k => Moulin.Poly.mul c (Moulin.Poly.conj c) k ^ 2 : ℤ) : ℝ) =
    ∑ k ∈ steps, ∑ a, ((c a : ℝ) * c (a + k)) ^ 2 + ∑ T ∈ terms, mark T.1 T.2.1 * mark T.1 T.2.2 * mono T c := by
  have e (k) : (Moulin.Poly.mul c (Moulin.Poly.conj c) k : ℝ) = ∑ a, mark k a * (c a * c (a + k)) := by
    rw [mul_conj_eq, ← Equiv.sum_comp (Equiv.neg _)]
    refine sum_congr rfl fun a _ => ?_
    simp only [Equiv.neg_apply, neg_neg, sub_neg_eq_add, mark, add_comm k a]; ring
  have t : terms = steps ×ˢ (univ : Finset (Fin 256)).offDiag := by
    ext T; simp [mem_terms, steps, Fin.ext_iff]
  unfold Moulin.sides; push_cast
  rw [t, sum_product, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [e, sq, sum_mul_sum, ← sum_product', ← diag_union_offDiag, sum_union (disjoint_diag_offDiag _), sum_diag]
  refine congrArg₂ _ (sum_congr rfl fun a _ => ?_) (sum_congr rfl fun p _ => ?_)
  · linear_combination ((c a : ℝ) * c (a + k)) ^ 2 * mark_sq k a
  · simp only [mono]; ring
theorem fail_le : (#{c ∈ ball 49 | ¬ Moulin.Filter c} : ℝ) ≤ #(ball 49) * 0.883 := by
  let Z (c : Fin 256 → ℤ) : ℝ := ∑ T ∈ terms, mark T.1 T.2.1 * mark T.1 T.2.2 * mono T c
  have z0 : ∑ c ∈ ball 49, Z c = 0 := by
    rw [sum_comm]; exact sum_eq_zero fun T h => by rw [← mul_sum, mono_zero h, mul_zero]
  have z2 : ∑ c ∈ ball 49, Z c ^ 2 ≤ #(ball 49) * 42091 := second _ fun T => by rw [mul_pow, mark_sq, mark_sq, mul_one]
  have m : (#{c ∈ ball 49 | ¬ Moulin.Filter c} : ℝ) * 636 ^ 2 ≤ ∑ c ∈ ball 49, (Z c + 561) ^ 2 := by
    rw [card_filter]; push_cast; rw [sum_mul]
    refine sum_le_sum fun c hc => ?_
    split_ifs with h
    · rw [zero_mul]; exact sq_nonneg _
    · have : (1251 : ℤ) ≤ Moulin.sides fun k => Moulin.Poly.mul c (Moulin.Poly.conj c) k ^ 2 := by
        have := not_le.1 h; omega
      have r : (1251 : ℝ) ≤ _ := (show ((1251 : ℤ) : ℝ) ≤ _ from Int.cast_le.2 this).trans_eq (split_sum c)
      have := diagonal hc
      rw [one_mul]; exact pow_le_pow_left₀ (by norm_num) (by simp only [Z]; linarith) 2
  simp only [add_sq, sum_add_distrib, ← sum_mul, ← mul_sum, z0, sum_const, nsmul_eq_mul] at m
  have N : (0 : ℝ) ≤ #(ball 49) := Nat.cast_nonneg _
  nlinarith
end Share
open Share in
theorem shareMore : ShareMore := by
  have a : mean (unif Chal49) (fun c => ind ¬ Moulin.Proof.Filter c.1) ≤ .ofReal 0.883 :=
    mean_ind_coe (ball 49) (fun c => ¬ Moulin.Filter c) (by norm_num) fail_le
  have : share + ENNReal.ofReal 0.883 ≥ .ofReal 0.117 + .ofReal 0.883 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact (le_of_eq (by norm_num)).trans ((mean_ind_add_not _ _).symm.trans_le (add_le_add le_rfl a))
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 this
end MoulinMajority.Live.Hints
