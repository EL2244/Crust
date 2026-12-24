import SeedEngine.Statement.Link

/-! # The tree of the link: the extension, the shape of a list, and one step

The extension is linear in the leaves and affine in each coordinate. So the true value after a step is the value that the rule
gives on the true value before it and the honest part. Both claims on a step follow from this. -/
noncomputable section
namespace SeedEngine.Proof
open Finset Function Classical Common Stage
open scoped ENNReal Polynomial
namespace LinkTree
variable {K : Type} [CommRing K]

theorem step_ends {t : Stage K} (e : t.Ends) (p : K × K) (z : K) : t.step p z = ⟨t.s ++ [z], [], p.1 + z * (p.1 + p.2)⟩ :=
  if_pos e

theorem step_inside {t : Stage K} (e : ¬ t.Ends) (p : K × K) (z : K) :
    t.step p z = ⟨t.u, t.s ++ [z], t.c + t.u.getD t.s.length 0 * (p.1 + p.2) + z * p.1 + z ^ 2 * p.2⟩ := if_neg e

/-! ## The extension -/

theorem extend_congr (u : List K) {V W : List Bool → K} (h : ∀ x, x.length = u.length → V x = W x) :
    extend u V = extend u W := by
  induction u generalizing V W with
  | nil => exact h [] rfl
  | cons a u ih =>
    simp only [extend]
    rw [ih (V := fun x => V (false :: x)) (W := fun x => W (false :: x)) fun x hx => h _ (by simp [hx]),
      ih (V := fun x => V (true :: x)) (W := fun x => W (true :: x)) fun x hx => h _ (by simp [hx])]

theorem extend_add (u : List K) (V W : List Bool → K) : extend u (fun x => V x + W x) = extend u V + extend u W := by
  induction u generalizing V W with
  | nil => rfl
  | cons a u ih => simp only [extend]; rw [ih, ih]; ring

theorem extend_mul (u : List K) (c : K) (V : List Bool → K) : extend u (fun x => c * V x) = c * extend u V := by
  induction u generalizing V with
  | nil => rfl
  | cons a u ih => simp only [extend]; rw [ih, ih]; ring

theorem extend_append (s y : List K) (V : List Bool → K) :
    extend (s ++ y) V = extend s fun x => extend y fun x' => V (x ++ x') := by
  induction s generalizing V with
  | nil => rfl
  | cons a s ih => simp only [List.cons_append, extend, ih]

/-- A list of `h + 1` bits is a first bit and a list of `h` bits. -/
def uncons (h : ℕ) : Bool × List.Vector Bool h ≃ List.Vector Bool (h + 1) where
  toFun p := p.1 ::ᵥ p.2
  invFun v := (v.head, v.tail)
  left_inv p := by simp
  right_inv v := by simp

theorem below_eq_prod (V : List Bool → K) (h : ℕ) (x : List Bool) :
    below V h x = ∏ y : List.Vector Bool h, V (x ++ y.toList) := by
  induction h generalizing x with
  | zero => simp [below]
  | succ h ih =>
    rw [← (uncons h).prod_comp, Fintype.prod_prod_type, Fintype.prod_bool, below, ih, ih, mul_comm]
    simp [uncons]

/-- `eq(u, x) = ∏ (1 + u_i + x_i)`. -/
def eqAt (u : List K) (x : List Bool) : K := (List.zipWith (fun a b => 1 + a + b) u (elements x)).prod

variable [CharP K 2]

theorem two : (2 : K) = 0 := CharTwo.two_eq_zero

/-- The extension is the sum `Σ_x eq(u, x) V(x)`. -/
theorem extend_eq_sum (u : List K) (V : List Bool → K) :
    extend u V = ∑ x : List.Vector Bool u.length, eqAt u x.toList * V x.toList := by
  induction u generalizing V with
  | nil => simp [extend, eqAt]
  | cons a u ih =>
    rw [extend, ih, ih, mul_sum, mul_sum, add_comm]
    refine Eq.trans ?_ ((uncons u.length).sum_comp fun x => eqAt (a :: u) x.toList * V x.toList)
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    congr 1 <;> refine sum_congr rfl fun x _ => ?_
    · simp only [uncons, eqAt, elements, Equiv.coe_fn_mk, List.Vector.toList_cons, List.map_cons, List.zipWith_cons_cons,
        List.prod_cons, Bool.toNat_true, Nat.cast_one]
      rw [show 1 + a + 1 = a by linear_combination two (K := K), mul_assoc]
    · simp only [uncons, eqAt, elements, Equiv.coe_fn_mk, List.Vector.toList_cons, List.map_cons, List.zipWith_cons_cons,
        List.prod_cons, Bool.toNat_false, Nat.cast_zero, add_zero, mul_assoc]

theorem extend_const (u : List K) (c : K) : extend u (fun _ => c) = c := by
  induction u with
  | nil => rfl
  | cons a u ih => simp only [extend, ih]; linear_combination (a * c) * two (K := K)

/-- The extension is affine in each coordinate. -/
theorem extend_affine (s y : List K) (z : K) (V : List Bool → K) :
    extend (s ++ z :: y) V = extend (s ++ 0 :: y) V + z * (extend (s ++ 0 :: y) V + extend (s ++ 1 :: y) V) := by
  simp only [extend_append, extend, extend_add, extend_mul]
  rw [show (1 : K) + 1 = 0 by linear_combination two (K := K)]
  ring

/-- At bits the extension reads the table. -/
theorem extend_elements (x : List Bool) (y : List K) (V : List Bool → K) :
    extend (elements x ++ y) V = extend y fun x' => V (x ++ x') := by
  induction x generalizing V with
  | nil => rfl
  | cons b x ih =>
    have e : elements (K := K) (b :: x) = (b.toNat : K) :: elements x := rfl
    rw [e, List.cons_append, extend, ih, ih]
    cases b
    · simp
    · simp [show (1 : K) + 1 = 0 by linear_combination two (K := K)]

omit [CharP K 2] in
theorem extend_zero (V : List Bool → K) : extend [0] V = V [false] := by simp [extend]
theorem extend_one (V : List Bool → K) : extend [1] V = V [true] := by
  simp [extend, show (1 : K) + 1 = 0 by linear_combination two (K := K)]

/-! ## The true value -/

variable (V : List Bool → K) (d : ℕ)

/-- At the start of a layer the true value is the extension of this layer. -/
theorem truth_start (u : List K) (c : K) (h : u.length ≤ d) :
    (⟨u, [], c⟩ : Stage K).truth V d = extend u (below V (d - u.length)) := by
  unfold truth
  split_ifs with h'
  · refine extend_congr _ fun x _ => ?_
    obtain ⟨m, hm⟩ : ∃ m, d - u.length = m + 1 := ⟨d - u.length - 1, by simp only at h'; omega⟩
    simp only [child, List.nil_append, extend_elements, extend_zero, extend_one, hm, below, Nat.add_sub_cancel]
  · obtain rfl : d = u.length := by simp only at h'; omega
    simp only [Nat.sub_self]; rfl

theorem truth_zero (c : K) : (⟨[], [], c⟩ : Stage K).truth V d = ∏ x : List.Vector Bool d, V x.toList := by
  rw [truth_start V d [] c (Nat.zero_le _)]
  simp [extend, below_eq_prod]

variable {V d} {t : Stage K}

omit [CharP K 2] in
/-- At the end of a layer the true value is the product of the honest pair. -/
theorem truth_ends (hu : t.u.length < d) (e : t.Ends) : t.truth V d = (t.part V d).1 * (t.part V d).2 := by
  simp only [truth, part, if_pos hu, if_pos e, List.drop_eq_nil_of_le e, extend]; rfl

/-- The true value after a step is what the rule gives on the true value before it and the honest part. -/
theorem truth_step (hu : t.u.length < d) (hs : t.s.length ≤ t.u.length) (p : K × K) (z : K) :
    (t.step p z).truth V d = ((⟨t.u, t.s, t.truth V d⟩ : Stage K).step (t.part V d) z).c := by
  by_cases e : t.Ends
  · have e' : (⟨t.u, t.s, t.truth V d⟩ : Stage K).Ends := e
    have l : (t.s ++ [z]).length = t.u.length + 1 := by simp [le_antisymm hs e]
    rw [step_ends e, step_ends e', truth_start V d _ _ (by omega), l, extend_affine]
    simp only [part, if_pos e, child, List.append_nil, Nat.sub_sub]
  · have e' : ¬ (⟨t.u, t.s, t.truth V d⟩ : Stage K).Ends := e
    have hi : t.s.length < t.u.length := not_le.1 e
    have aff : ∀ (X b : K) (x : List Bool), t.child V d (X :: elements x) b =
        t.child V d (0 :: elements x) b + X * (t.child V d (0 :: elements x) b + t.child V d (1 :: elements x) b) :=
      fun X b x => by simp only [child, List.append_assoc, List.cons_append]; exact extend_affine ..
    have nx : ∀ c b x, (⟨t.u, t.s ++ [z], c⟩ : Stage K).child V d (elements x) b = t.child V d (z :: elements x) b :=
      fun c b x => by simp [child]
    have e0 : ∀ x, elements (K := K) (false :: x) = 0 :: elements x := fun x => by simp [elements]
    have e1 : ∀ x, elements (K := K) (true :: x) = 1 :: elements x := fun x => by simp [elements]
    rw [step_inside e, step_inside e']
    simp only [truth, if_pos hu, nx, part, if_neg e, List.length_append, List.length_singleton]
    rw [List.drop_eq_getElem_cons hi, extend, List.getD_eq_getElem _ _ hi]
    simp only [e0, e1, ← extend_mul, ← extend_add]
    refine extend_congr _ fun x _ => ?_
    rw [aff z 0, aff z 1]
    generalize t.child V d (0 :: elements x) 0 = a, t.child V d (0 :: elements x) 1 = b, t.child V d (1 :: elements x) 0 = a',
      t.child V d (1 :: elements x) 1 = b', t.u[t.s.length] = r
    linear_combination (-r * (2 * a * b + a * b' + a' * b + a' * b')) * two (K := K)

/-! ## One step -/

theorem quadratic_roots {F : Type} [CommRing F] [IsDomain F] {a b c : F} (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) :
    {z : F | a + z * b + z ^ 2 * c = 0}.encard ≤ 2 := by
  let g : F[X] := .C c * .X ^ 2 + .C b * .X + .C a
  have hg : g ≠ 0 := fun e => h ⟨by simpa [g] using congrArg (·.coeff 0) e, by simpa [g] using congrArg (·.coeff 1) e,
    by simpa [g] using congrArg (·.coeff 2) e⟩
  calc _ ≤ (g.roots.toFinset : Set F).encard := Set.encard_le_encard fun z hz => by
        simp only [mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hg, Polynomial.IsRoot, g, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        have hz' : a + z * b + z ^ 2 * c = 0 := hz
        linear_combination hz'
    _ ≤ 2 := by
        rw [Set.encard_coe_eq_coe_finsetCard]
        exact_mod_cast (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' g).trans Polynomial.natDegree_quadratic_le)

/-- If `c` is false and the part meets its claim, at most two coins make the next `c` true. -/
theorem lucky_encard [IsDomain K] (hu : t.u.length < d) (hs : t.s.length ≤ t.u.length) (hc : t.c ≠ t.truth V d) {p : K × K}
    (hp : t.Ends → p.1 * p.2 = t.c) : {z | (t.step p z).c = (t.step p z).truth V d}.encard ≤ 2 := by
  simp only [truth_step hu hs]
  by_cases e : t.Ends
  · have e' : (⟨t.u, t.s, t.truth V d⟩ : Stage K).Ends := e
    simp only [step_ends e, step_ends e']
    refine le_trans (Set.encard_le_encard fun z hz => ?_) (quadratic_roots (a := p.1 - (t.part V d).1)
      (b := p.1 + p.2 - ((t.part V d).1 + (t.part V d).2)) (c := 0) fun ⟨h1, h2, _⟩ => hc ?_)
    · simp only [Set.mem_ofPred_eq] at hz ⊢; linear_combination hz
    · rw [truth_ends hu e, ← hp e, sub_eq_zero.1 h1, show p.2 = (t.part V d).2 by linear_combination h2 - h1]
  · have e' : ¬ (⟨t.u, t.s, t.truth V d⟩ : Stage K).Ends := e
    simp only [step_inside e, step_inside e']
    refine le_trans (Set.encard_le_encard fun z hz => ?_) (quadratic_roots
      (a := t.c - t.truth V d + t.u.getD t.s.length 0 * (p.1 - (t.part V d).1 + (p.2 - (t.part V d).2)))
      (b := p.1 - (t.part V d).1) (c := p.2 - (t.part V d).2) fun ⟨h0, h1, h2⟩ => hc ?_)
    · simp only [Set.mem_ofPred_eq] at hz ⊢; linear_combination hz
    · rw [h1, h2] at h0; linear_combination h0

/-! ## The shape of a list -/

omit [CharP K 2]

theorem parts_succ (k : ℕ) : parts (k + 1) = parts k + k + 1 := by
  unfold parts
  rw [show (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) by ring, Nat.add_mul_div_left _ _ (by norm_num)]; omega

theorem parts_mono : Monotone parts := monotone_nat_of_le_succ fun k => by rw [parts_succ]; omega

variable (c₀ : K) (p : ℕ → K × K) (z : ℕ → K)

theorem after_succ (i : ℕ) : after c₀ p z (i + 1) = (after c₀ p z i).step (p i) (z i) := rfl

/-- The points read the coins only. -/
theorem after_points (c₀' : K) (p' : ℕ → K × K) (i : ℕ) :
    (after c₀ p z i).u = (after c₀' p' z i).u ∧ (after c₀ p z i).s = (after c₀' p' z i).s := by
  induction i with
  | zero => exact ⟨rfl, rfl⟩
  | succ i ih =>
    have h : (after c₀ p z i).Ends ↔ (after c₀' p' z i).Ends := by simp only [Ends, ih.1, ih.2]
    by_cases e : (after c₀ p z i).Ends
    · simp only [after_succ, step_ends e, step_ends (h.1 e), ih.2, and_self]
    · simp only [after_succ, step_inside e, step_inside (mt h.2 e), ih.1, ih.2, and_self]

/-- After `i` parts, the finished layers and the coins of the open layer count `i`. -/
theorem after_count (i : ℕ) : (after c₀ p z i).s.length ≤ (after c₀ p z i).u.length ∧
    i = parts (after c₀ p z i).u.length + (after c₀ p z i).s.length := by
  induction i with
  | zero => simp [after, parts]
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih
    by_cases e : (after c₀ p z i).Ends
    · simp only [after_succ, step_ends e, List.length_append, List.length_singleton, List.length_nil, parts_succ,
        le_antisymm h1 e] at h2 ⊢
      omega
    · simp only [after_succ, step_inside e, List.length_append, List.length_singleton]
      unfold Ends at e; omega

theorem after_lengths {k m : ℕ} (h : m ≤ k) :
    (after c₀ p z (parts k + m)).u.length = k ∧ (after c₀ p z (parts k + m)).s.length = m := by
  obtain ⟨h1, h2⟩ := after_count c₀ p z (parts k + m)
  generalize (after c₀ p z (parts k + m)).u.length = k', (after c₀ p z (parts k + m)).s.length = m' at *
  rcases lt_trichotomy k k' with l | l | l
  · have := parts_mono (Nat.succ_le_of_lt l); rw [parts_succ] at this; omega
  · subst l; omega
  · have := parts_mono (Nat.succ_le_of_lt l); rw [parts_succ] at this; omega

theorem after_lt {i : ℕ} (h : i < parts d) : (after c₀ p z i).u.length < d := by
  by_contra l
  have := parts_mono (not_lt.1 l)
  have := (after_count c₀ p z i).2
  omega

theorem after_le (i : ℕ) : (after c₀ p z i).s.length ≤ (after c₀ p z i).u.length := (after_count c₀ p z i).1

theorem after_last (d : ℕ) : (after c₀ p z (parts d)).u.length = d ∧ (after c₀ p z (parts d)).s = [] :=
  (after_lengths c₀ p z (Nat.zero_le d)).imp_right List.eq_nil_of_length_eq_zero

/-- Part `i` ends a layer exactly if it is the last of its layer. -/
theorem after_ends (i : ℕ) : (after c₀ p z i).Ends ↔ i = parts (after c₀ p z i).u.length + (after c₀ p z i).u.length := by
  obtain ⟨h1, h2⟩ := after_count c₀ p z i
  unfold Ends; omega

/-- The state after `i` parts reads the first `i` parts and coins only. -/
theorem after_congr {p p' : ℕ → K × K} {z z' : ℕ → K} {i : ℕ} (hp : ∀ j < i, p j = p' j) (hz : ∀ j < i, z j = z' j) :
    after c₀ p z i = after c₀ p' z' i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [after_succ, after_succ, ih (fun j h => hp j (by omega)) fun j h => hz j (by omega), hp i (by omega), hz i (by omega)]

theorem truth_congr {t t' : Stage K} (hu : t.u = t'.u) (hs : t.s = t'.s) : t.truth V d = t'.truth V d := by
  cases t; cases t'; cases hu; cases hs; rfl

theorem part_congr {t t' : Stage K} (hu : t.u = t'.u) (hs : t.s = t'.s) : t.part V d = t'.part V d := by
  cases t; cases t'; cases hu; cases hs; rfl

theorem truth_last (V : List Bool → K) (d : ℕ) :
    (after c₀ p z (parts d)).truth V d = extend (after c₀ p z (parts d)).u V := by
  rw [truth, if_neg (by rw [(after_last c₀ p z d).1]; exact lt_irrefl d)]

end LinkTree
open LinkTree

theorem treeShape : TreeShape := fun _ _ _ V d c₀ c₀' p p' z =>
  ⟨after_points c₀ p z c₀' p', fun i h => ⟨after_lt c₀ p z h, after_le c₀ p z i⟩, after_last c₀ p z d, truth_zero V d c₀,
    fun u a β => by rw [LinkTree.extend_add, LinkTree.extend_const]; simp only [mul_comm]⟩

theorem treeComplete : TreeComplete := fun _ _ _ _ _ t hu hs hc =>
  ⟨fun e => by rw [hc, truth_ends hu e], fun z => by rw [truth_step hu hs, ← hc]⟩

theorem treeSound : TreeSound := fun _ _ _ _ _ _ _ _ hu hs hc hp => by
  exact_mod_cast mean_unif_set _ 2 (lucky_encard hu hs hc hp)

end SeedEngine.Proof
