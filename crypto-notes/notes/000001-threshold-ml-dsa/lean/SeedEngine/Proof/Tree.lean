import SeedEngine.Statement.Tree
import SeedEngine.Proof.LinkTree

/-! # The tree of the link in any order: the shape of a list, and one step

The extension is affine in each coordinate, wherever the new variable stands. So the true value after a step is the value that
the rule gives on the true value before it and the honest part. Both claims on a step follow from this. -/
noncomputable section
namespace SeedEngine.Proof
open Finset Function Classical Common Stage
open scoped ENNReal Polynomial
namespace TreeAt
open LinkTree (extend_congr extend_affine extend_elements two quadratic_roots parts_succ parts_mono)
variable {K : Type} [CommRing K] {pos : ℕ → ℕ}

/-! ## Putting an entry in -/

theorem insertIdx_min {A : Type} (x : List A) (n : ℕ) (b : A) :
    x.insertIdx (min n x.length) b = x.take n ++ b :: x.drop n := by
  induction x generalizing n with
  | nil => simp
  | cons a x ih =>
    cases n with
    | zero => simp
    | succ n => simp [Nat.succ_min_succ, ih]

theorem putAt_eq {A : Type} (pos : ℕ → ℕ) (x : List A) (b : A) :
    putAt pos x b = x.take (pos x.length) ++ b :: x.drop (pos x.length) := insertIdx_min ..

@[simp] theorem length_putAt {A : Type} (pos : ℕ → ℕ) (x : List A) (b : A) : (putAt pos x b).length = x.length + 1 :=
  List.length_insertIdx_of_le_length (min_le_right ..) b

theorem map_putAt {A B : Type} (f : A → B) (pos : ℕ → ℕ) (x : List A) (b : A) :
    (putAt pos x b).map f = putAt pos (x.map f) (f b) := by
  simp only [putAt_eq, List.map_append, List.map_cons, List.map_take, List.map_drop, List.length_map]

/-- An old entry stays an entry, between lists that do not read it. -/
theorem putAt_middle {A : Type} (pos : ℕ → ℕ) (s y : List A) (b : A) :
    ∃ s' y', ∀ a, putAt pos (s ++ a :: y) b = s' ++ a :: y' := by
  simp only [putAt_eq, List.length_append, List.length_cons]
  generalize pos _ = n
  rcases le_or_gt n s.length with h | h
  · exact ⟨s.take n ++ b :: s.drop n, y, fun a => by
      rw [List.take_append_of_le_length h, List.drop_append_of_le_length h]; simp⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
    exact ⟨s, y.take m ++ b :: y.drop m, fun a => by
      rw [add_assoc, List.take_length_add_append, List.drop_length_add_append]; simp⟩

/-- A list of `k` bits with one bit put in. -/
def putBit (pos : ℕ → ℕ) (k : ℕ) (p : List.Vector Bool k × Bool) : List.Vector Bool (k + 1) :=
  ⟨putAt pos p.1.toList p.2, by simp⟩

/-- Each list of `k + 1` bits arises once in this way. -/
theorem putAt_bijective (pos : ℕ → ℕ) (k : ℕ) : Bijective (putBit pos k) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp [pow_succ]⟩
  rintro ⟨⟨x, hx⟩, b⟩ ⟨⟨x', hx'⟩, b'⟩ h
  have h : putAt pos x b = putAt pos x' b' := congrArg Subtype.val h
  rw [putAt_eq, putAt_eq, hx, hx'] at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp [hx, hx'])
  obtain ⟨rfl, h3⟩ := List.cons.inj h2
  obtain rfl : x = x' := by rw [← List.take_append_drop (pos k) x, h1, h3, List.take_append_drop]
  rfl

/-- The nodes of a layer multiply to the product of all leaves. -/
theorem prod_belowAt (V : List Bool → K) (h k : ℕ) :
    ∏ x : List.Vector Bool k, belowAt pos V h x.toList = ∏ y : List.Vector Bool (k + h), V y.toList := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    have := (putAt_bijective pos k).prod_comp fun y => belowAt pos V h y.toList
    rw [ih, Fintype.prod_prod_type, show k + 1 + h = k + (h + 1) by omega] at this
    rw [← this]
    exact prod_congr rfl fun x _ => by rw [Fintype.prod_bool, belowAt, mul_comm]; rfl

theorem step_ends {t : Stage K} (e : t.Ends) (p : K × K) (z : K) :
    t.stepAt pos p z = ⟨putAt pos t.s z, [], p.1 + z * (p.1 + p.2)⟩ := if_pos e

theorem step_inside {t : Stage K} (e : ¬ t.Ends) (p : K × K) (z : K) :
    t.stepAt pos p z = ⟨t.u, t.s ++ [z], t.c + t.u.getD t.s.length 0 * (p.1 + p.2) + z * p.1 + z ^ 2 * p.2⟩ := if_neg e

variable [CharP K 2]

/-- At a node with a bit put in, the extension reads the table. -/
theorem extend_putAt (x : List Bool) (b : Bool) (W : List Bool → K) :
    extend (putAt pos (elements x) (b.toNat : K)) W = W (putAt pos x b) := by
  have := extend_elements (putAt pos x b) [] W
  rwa [List.append_nil, elements, map_putAt, extend, List.append_nil] at this

/-- The extension is affine in the entry that is put in. -/
theorem extend_new (s : List K) (z : K) (W : List Bool → K) : extend (putAt pos s z) W =
    extend (putAt pos s 0) W + z * (extend (putAt pos s 0) W + extend (putAt pos s 1) W) := by
  simp only [putAt_eq]; exact extend_affine ..

/-- The extension is affine in each old entry. -/
theorem extend_old (s y : List K) (b z : K) (W : List Bool → K) : extend (putAt pos (s ++ z :: y) b) W =
    extend (putAt pos (s ++ 0 :: y) b) W +
      z * (extend (putAt pos (s ++ 0 :: y) b) W + extend (putAt pos (s ++ 1 :: y) b) W) := by
  obtain ⟨s', y', h⟩ := putAt_middle pos s y b
  simp only [h]; exact extend_affine ..

/-! ## The true value -/

variable (V : List Bool → K) (d : ℕ)

/-- At the start of a layer the true value is the extension of this layer. -/
theorem truth_start (u : List K) (c : K) (h : u.length ≤ d) :
    (⟨u, [], c⟩ : Stage K).truthAt pos V d = extend u (belowAt pos V (d - u.length)) := by
  unfold truthAt
  split_ifs with h'
  · refine extend_congr _ fun x _ => ?_
    obtain ⟨m, hm⟩ : ∃ m, d - u.length = m + 1 := ⟨d - u.length - 1, by simp only at h'; omega⟩
    simp only [childAt, List.nil_append, hm, belowAt, Nat.add_sub_cancel, ← extend_putAt x false, ← extend_putAt x true,
      Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one]
  · obtain rfl : d = u.length := by simp only at h'; omega
    simp only [Nat.sub_self]; rfl

theorem truth_zero (c : K) : (⟨[], [], c⟩ : Stage K).truthAt pos V d = ∏ x : List.Vector Bool d, V x.toList := by
  have := prod_belowAt (pos := pos) V d 0
  rw [zero_add] at this
  rw [truth_start V d [] c (Nat.zero_le _), ← this]
  simp [extend]

variable {V d} {t : Stage K}

omit [CharP K 2] in
/-- At the end of a layer the true value is the product of the honest pair. -/
theorem truth_ends (hu : t.u.length < d) (e : t.Ends) : t.truthAt pos V d = (t.partAt pos V d).1 * (t.partAt pos V d).2 := by
  simp only [truthAt, partAt, if_pos hu, if_pos e, List.drop_eq_nil_of_le e, extend]; rfl

theorem child_affine (X b : K) (y : List K) : t.childAt pos V d (X :: y) b =
    t.childAt pos V d (0 :: y) b + X * (t.childAt pos V d (0 :: y) b + t.childAt pos V d (1 :: y) b) := extend_old ..

/-- Inside a layer the honest part holds the coefficients of `X` and `X²`. -/
theorem part_coefficients (e : ¬ t.Ends) (X : K) :
    (extend (t.u.drop (t.s.length + 1)) fun x => t.childAt pos V d (X :: elements x) 0 * t.childAt pos V d (X :: elements x) 1) =
      (extend (t.u.drop (t.s.length + 1)) fun x =>
        t.childAt pos V d (0 :: elements x) 0 * t.childAt pos V d (0 :: elements x) 1) +
      X * (t.partAt pos V d).1 + X ^ 2 * (t.partAt pos V d).2 := by
  simp only [partAt, if_neg e, ← LinkTree.extend_mul, ← LinkTree.extend_add]
  refine extend_congr _ fun x _ => ?_
  rw [child_affine X 0, child_affine X 1]
  ring

/-- The true value after a step is what the rule gives on the true value before it and the honest part. -/
theorem truth_step (hu : t.u.length < d) (hs : t.s.length ≤ t.u.length) (p : K × K) (z : K) :
    (t.stepAt pos p z).truthAt pos V d =
      ((⟨t.u, t.s, t.truthAt pos V d⟩ : Stage K).stepAt pos (t.partAt pos V d) z).c := by
  by_cases e : t.Ends
  · have e' : (⟨t.u, t.s, t.truthAt pos V d⟩ : Stage K).Ends := e
    have l : (putAt pos t.s z).length = t.u.length + 1 := by simp [le_antisymm hs e]
    rw [step_ends e, step_ends e', truth_start V d _ _ (by omega), l, extend_new]
    simp only [partAt, if_pos e, childAt, List.append_nil, Nat.sub_sub]
  · have e' : ¬ (⟨t.u, t.s, t.truthAt pos V d⟩ : Stage K).Ends := e
    have hi : t.s.length < t.u.length := not_le.1 e
    have nx : ∀ c b x, (⟨t.u, t.s ++ [z], c⟩ : Stage K).childAt pos V d (elements x) b =
        t.childAt pos V d (z :: elements x) b := fun c b x => by simp [childAt]
    have e0 : ∀ x, elements (K := K) (false :: x) = 0 :: elements x := fun x => by simp [elements]
    have e1 : ∀ x, elements (K := K) (true :: x) = 1 :: elements x := fun x => by simp [elements]
    rw [step_inside e, step_inside e']
    simp only [truthAt, if_pos hu, nx, List.length_append, List.length_singleton]
    rw [List.drop_eq_getElem_cons hi, extend, List.getD_eq_getElem _ _ hi]
    simp only [e0, e1]
    rw [part_coefficients e z, part_coefficients e 1]
    generalize (extend (t.u.drop (t.s.length + 1)) fun x =>
      t.childAt pos V d (0 :: elements x) 0 * t.childAt pos V d (0 :: elements x) 1) = a, t.partAt pos V d = q,
      t.u[t.s.length] = r
    linear_combination (-r * (a + q.1 + q.2)) * two (K := K)

/-! ## One step -/

/-- If `c` is false and the part meets its claim, at most two coins make the next `c` true. -/
theorem lucky_encard [IsDomain K] (hu : t.u.length < d) (hs : t.s.length ≤ t.u.length) (hc : t.c ≠ t.truthAt pos V d)
    {p : K × K} (hp : t.Ends → p.1 * p.2 = t.c) :
    {z | (t.stepAt pos p z).c = (t.stepAt pos p z).truthAt pos V d}.encard ≤ 2 := by
  simp only [truth_step hu hs]
  by_cases e : t.Ends
  · have e' : (⟨t.u, t.s, t.truthAt pos V d⟩ : Stage K).Ends := e
    simp only [step_ends e, step_ends e']
    refine le_trans (Set.encard_le_encard fun z hz => ?_) (quadratic_roots (a := p.1 - (t.partAt pos V d).1)
      (b := p.1 + p.2 - ((t.partAt pos V d).1 + (t.partAt pos V d).2)) (c := 0) fun ⟨h1, h2, _⟩ => hc ?_)
    · simp only [Set.mem_ofPred_eq] at hz ⊢; linear_combination hz
    · rw [truth_ends hu e, ← hp e, sub_eq_zero.1 h1, show p.2 = (t.partAt pos V d).2 by linear_combination h2 - h1]
  · have e' : ¬ (⟨t.u, t.s, t.truthAt pos V d⟩ : Stage K).Ends := e
    simp only [step_inside e, step_inside e']
    refine le_trans (Set.encard_le_encard fun z hz => ?_) (quadratic_roots
      (a := t.c - t.truthAt pos V d + t.u.getD t.s.length 0 * (p.1 - (t.partAt pos V d).1 + (p.2 - (t.partAt pos V d).2)))
      (b := p.1 - (t.partAt pos V d).1) (c := p.2 - (t.partAt pos V d).2) fun ⟨h0, h1, h2⟩ => hc ?_)
    · simp only [Set.mem_ofPred_eq] at hz ⊢; linear_combination hz
    · rw [h1, h2] at h0; linear_combination h0

/-! ## The shape of a list -/

omit [CharP K 2]

variable (pos) (c₀ : K) (p : ℕ → K × K) (z : ℕ → K)

theorem after_succ (i : ℕ) : afterAt pos c₀ p z (i + 1) = (afterAt pos c₀ p z i).stepAt pos (p i) (z i) := rfl

/-- The points read the coins only. -/
theorem after_points (c₀' : K) (p' : ℕ → K × K) (i : ℕ) :
    (afterAt pos c₀ p z i).u = (afterAt pos c₀' p' z i).u ∧ (afterAt pos c₀ p z i).s = (afterAt pos c₀' p' z i).s := by
  induction i with
  | zero => exact ⟨rfl, rfl⟩
  | succ i ih =>
    have h : (afterAt pos c₀ p z i).Ends ↔ (afterAt pos c₀' p' z i).Ends := by simp only [Ends, ih.1, ih.2]
    by_cases e : (afterAt pos c₀ p z i).Ends
    · simp only [after_succ, step_ends e, step_ends (h.1 e), ih.2, and_self]
    · simp only [after_succ, step_inside e, step_inside (mt h.2 e), ih.1, ih.2, and_self]

/-- After `i` parts, the finished layers and the coins of the open layer count `i`. -/
theorem after_count (i : ℕ) : (afterAt pos c₀ p z i).s.length ≤ (afterAt pos c₀ p z i).u.length ∧
    i = parts (afterAt pos c₀ p z i).u.length + (afterAt pos c₀ p z i).s.length := by
  induction i with
  | zero => simp [afterAt, parts]
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih
    by_cases e : (afterAt pos c₀ p z i).Ends
    · simp only [after_succ, step_ends e, length_putAt, List.length_nil, parts_succ, le_antisymm h1 e] at h2 ⊢
      omega
    · simp only [after_succ, step_inside e, List.length_append, List.length_singleton]
      unfold Ends at e; omega

theorem after_lengths {k m : ℕ} (h : m ≤ k) :
    (afterAt pos c₀ p z (parts k + m)).u.length = k ∧ (afterAt pos c₀ p z (parts k + m)).s.length = m := by
  obtain ⟨h1, h2⟩ := after_count pos c₀ p z (parts k + m)
  generalize (afterAt pos c₀ p z (parts k + m)).u.length = k', (afterAt pos c₀ p z (parts k + m)).s.length = m' at *
  rcases lt_trichotomy k k' with l | l | l
  · have := parts_mono (Nat.succ_le_of_lt l); rw [parts_succ] at this; omega
  · subst l; omega
  · have := parts_mono (Nat.succ_le_of_lt l); rw [parts_succ] at this; omega

theorem after_lt {i : ℕ} (h : i < parts d) : (afterAt pos c₀ p z i).u.length < d := by
  by_contra l
  have := parts_mono (not_lt.1 l)
  have := (after_count pos c₀ p z i).2
  omega

theorem after_le (i : ℕ) : (afterAt pos c₀ p z i).s.length ≤ (afterAt pos c₀ p z i).u.length := (after_count pos c₀ p z i).1

theorem after_last (d : ℕ) : (afterAt pos c₀ p z (parts d)).u.length = d ∧ (afterAt pos c₀ p z (parts d)).s = [] :=
  (after_lengths pos c₀ p z (Nat.zero_le d)).imp_right List.eq_nil_of_length_eq_zero

/-- The state after `i` parts reads the first `i` parts and coins only. -/
theorem after_congr {p p' : ℕ → K × K} {z z' : ℕ → K} {i : ℕ} (hp : ∀ j < i, p j = p' j) (hz : ∀ j < i, z j = z' j) :
    afterAt pos c₀ p z i = afterAt pos c₀ p' z' i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [after_succ, after_succ, ih (fun j h => hp j (by omega)) fun j h => hz j (by omega), hp i (by omega), hz i (by omega)]

theorem part_congr {t t' : Stage K} (hu : t.u = t'.u) (hs : t.s = t'.s) : t.partAt pos V d = t'.partAt pos V d := by
  cases t; cases t'; cases hu; cases hs; rfl

theorem truth_last (V : List Bool → K) (d : ℕ) :
    (afterAt pos c₀ p z (parts d)).truthAt pos V d = extend (afterAt pos c₀ p z (parts d)).u V := by
  rw [truthAt, if_neg (by rw [(after_last pos c₀ p z d).1]; exact lt_irrefl d)]

end TreeAt
open TreeAt

theorem treeShapeAt : TreeShapeAt := fun _ _ _ pos V d c₀ c₀' p p' z =>
  ⟨after_points pos c₀ p z c₀' p', fun i h => ⟨after_lt pos c₀ p z h, after_le pos c₀ p z i⟩, after_last pos c₀ p z d,
    truth_zero V d c₀, fun _ e => ⟨_, part_coefficients e⟩⟩

theorem treeCompleteAt : TreeCompleteAt := fun _ _ _ _ _ _ t hu hs hc =>
  ⟨fun e => by rw [hc, truth_ends hu e], fun z => by rw [truth_step hu hs, ← hc]⟩

theorem treeSoundAt : TreeSoundAt := fun _ _ _ _ _ _ _ _ _ hu hs hc hp => by
  exact_mod_cast mean_unif_set _ 2 (lucky_encard hu hs hc hp)

end SeedEngine.Proof
