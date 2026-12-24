import Basic
namespace Moulin.Ident

def dot {ι : Type} : List ι → (ι → Int) → (ι → Int) → Int
  | [], _, _ => 0
  | t :: I, u, φ => u t * φ t + dot I u φ

theorem dot_append {ι : Type} (I J : List ι) (u φ : ι → Int) :
    dot (I ++ J) u φ = dot I u φ + dot J u φ := by
  induction I with
  | nil => simp [dot]
  | cons t I ih => simp only [List.cons_append, dot, ih]; omega

theorem dot_lin {ι : Type} (I : List ι) (a b : Int) (u v φ : ι → Int) :
    dot I (fun t => a * u t - b * v t) φ = a * dot I u φ - b * dot I v φ := by
  induction I with
  | nil => simp [dot]
  | cons t I ih => simp only [dot, ih]; grind

theorem split_last {α : Type} (P : α → Prop) (l : List α) :
    (∀ a ∈ l, P a) ∨ ∃ l₁ r l₂, l = l₁ ++ r :: l₂ ∧ ¬ P r ∧ ∀ a ∈ l₂, P a := by
  induction l with
  | nil => left; intro a ha; simp at ha
  | cons x l ih =>
    rcases ih with h | ⟨l₁, r, l₂, e, hr, h⟩
    · by_cases hx : P x
      · left; intro a ha
        rcases List.mem_cons.1 ha with e | e
        · exact e ▸ hx
        · exact h a e
      · right; exact ⟨[], x, l, rfl, hx, h⟩
    · right; exact ⟨x :: l₁, r, l₂, by simp [e], hr, h⟩

theorem triangular_le {ι : Type} (I : List ι) (L : List ((ι → Int) × (ι → Int)))
    (hd : ∀ a ∈ L, dot I a.1 a.2 ≠ 0)
    (hp : L.Pairwise (fun e l => dot I l.1 e.2 = 0)) : L.length ≤ I.length := by
  induction I generalizing L with
  | nil =>
    cases L with
    | nil => simp
    | cons a L => exact absurd rfl (hd a (by simp))
  | cons t I ih =>
    have reduce : ∀ L' : List ((ι → Int) × (ι → Int)), (∀ a ∈ L', a.1 t = 0) →
        (∀ a ∈ L', dot (t :: I) a.1 a.2 ≠ 0) →
        L'.Pairwise (fun e l => dot (t :: I) l.1 e.2 = 0) → L'.length ≤ I.length := by
      intro L' h0 h1 h2
      apply ih L'
      · intro a ha; have := h1 a ha; simpa [dot, h0 a ha] using this
      · refine List.Pairwise.imp_of_mem ?_ h2
        intro e l _ hl h; simpa [dot, h0 l hl] using h
    rcases split_last (fun a : (ι → Int) × (ι → Int) => a.1 t = 0) L with h | ⟨L₁, r, L₂, e, hr, h⟩
    · have := reduce L h hd hp; simp; omega
    · subst e
      rw [List.pairwise_append, List.pairwise_cons] at hp
      obtain ⟨hp1, ⟨hp2, hp3⟩, hp4⟩ := hp
      let g : (ι → Int) × (ι → Int) → (ι → Int) × (ι → Int) :=
        fun a => (fun s => r.1 t * a.1 s - a.1 t * r.1 s, a.2)
      have key := reduce (L₁.map g ++ L₂) ?_ ?_ ?_
      · simp at key ⊢; omega
      · intro a ha
        rcases List.mem_append.1 ha with ha | ha
        · obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha
          show r.1 t * b.1 t - b.1 t * r.1 t = 0
          grind
        · exact h a ha
      · intro a ha
        rcases List.mem_append.1 ha with ha | ha
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
          show dot (t :: I) (fun s => r.1 t * b.1 s - b.1 t * r.1 s) b.2 ≠ 0
          rw [dot_lin, hp4 b hb r (by simp)]
          have h1 := hd b (by simp [hb])
          intro h2
          have h3 : r.1 t * dot (t :: I) b.1 b.2 = 0 := by omega
          rcases Int.mul_eq_zero.1 h3 with h4 | h4
          · exact hr h4
          · exact h1 h4
        · exact hd a (by simp [ha])
      · rw [List.pairwise_append]
        refine ⟨?_, hp3, ?_⟩
        · rw [List.pairwise_map]
          refine List.Pairwise.imp_of_mem ?_ hp1
          intro a b ha _ hab
          show dot (t :: I) (fun s => r.1 t * b.1 s - b.1 t * r.1 s) a.2 = 0
          rw [dot_lin, hab, hp4 a ha r (by simp)]; simp
        · intro a ha b hb
          obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
          exact hp4 c hc b (by simp [hb])

def ev (c : Nat → Int) (x : Int) : Nat → Int
  | 0 => c 0
  | d + 1 => ev c x d + c (d + 1) * x ^ (d + 1)

def prodAt : List Int → Int → Int
  | [], _ => 1
  | b :: B, x => (x - b) * prodAt B x

def coef : List Int → Nat → Int
  | [], 0 => 1
  | [], _ + 1 => 0
  | b :: B, 0 => - b * coef B 0
  | b :: B, n + 1 => coef B n - b * coef B (n + 1)

theorem coef_zero (B : List Int) (n : Nat) (h : B.length < n) : coef B n = 0 := by
  induction B generalizing n with
  | nil => cases n with
    | zero => simp at h
    | succ n => rfl
  | cons b B ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      simp only [List.length_cons] at h
      simp only [coef]; rw [ih n (by omega), ih (n + 1) (by omega)]; simp

theorem ev_cons (b : Int) (B : List Int) (x : Int) (d : Nat) :
    ev (coef (b :: B)) x (d + 1) = x * ev (coef B) x d - b * ev (coef B) x (d + 1) := by
  induction d with
  | zero => simp only [ev, coef]; grind
  | succ d ih =>
    rw [ev, ih]; simp only [ev, coef]
    have e1 : x ^ (d + 1 + 1) = x * x ^ (d + 1) := by rw [Int.pow_succ x (d + 1), Int.mul_comm]
    rw [e1]; grind

theorem ev_coef (B : List Int) (x : Int) (d : Nat) (h : B.length ≤ d) : ev (coef B) x d = prodAt B x := by
  induction B generalizing d with
  | nil =>
    induction d with
    | zero => rfl
    | succ d ih => simp only [ev, coef, prodAt] at ih ⊢; rw [ih (by simp)]; simp
  | cons b B ih =>
    cases d with
    | zero => simp at h
    | succ d =>
      simp only [List.length_cons] at h
      rw [ev_cons, ih d (by omega), ih (d + 1) (by omega), prodAt]; grind

theorem prodAt_eq_zero (B : List Int) (x : Int) : prodAt B x = 0 ↔ x ∈ B := by
  induction B with
  | nil => simp [prodAt]
  | cons b B ih =>
    rw [prodAt, Int.mul_eq_zero, ih, List.mem_cons]
    constructor
    · rintro (h | h)
      · left; omega
      · right; exact h
    · rintro (h | h)
      · left; omega
      · right; exact h

def row : Nat → Nat → List (Nat × Nat)
  | 0, k => [(0, k)]
  | n + 1, k => (n + 1, k) :: row n k

def idx : Nat → List (Nat × Nat)
  | 0 => [(0, 0)]
  | d + 1 => (d + 1, d + 1) :: (row d (d + 1) ++ idx d)

theorem length_row (n k : Nat) : (row n k).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [row, ih]

theorem length_idx (d : Nat) : 2 * (idx d).length = (d + 1) * (d + 2) := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [idx, List.length_cons, List.length_append, length_row]; grind

def symU (c : Nat → Int) : Nat × Nat → Int := fun t => c t.1 * c t.2
def symF (x y : Int) : Nat × Nat → Int :=
  fun t => if t.1 = t.2 then x ^ t.1 * y ^ t.1 else x ^ t.1 * y ^ t.2 + x ^ t.2 * y ^ t.1

theorem dot_row (c : Nat → Int) (x y : Int) (n k : Nat) (h : n < k) :
    dot (row n k) (symU c) (symF x y) = c k * (ev c x n * y ^ k + x ^ k * ev c y n) := by
  induction n with
  | zero =>
    have : ¬ (0 = k) := by omega
    simp only [row, dot, symU, symF, ev, this, if_false, Int.pow_zero]; grind
  | succ n ih =>
    have : ¬ (n + 1 = k) := by omega
    simp only [row, dot, ih (by omega)]
    simp only [symU, symF, ev, this, if_false]; grind

theorem dot_idx (c : Nat → Int) (x y : Int) (d : Nat) :
    dot (idx d) (symU c) (symF x y) = ev c x d * ev c y d := by
  induction d with
  | zero => simp [idx, dot, symU, symF, ev]
  | succ d ih =>
    simp only [idx, dot, dot_append, ih, dot_row c x y d (d + 1) (by omega)]
    simp only [symU, symF, ev, if_true]; grind

variable {N : Nat}

def roots (s : PSet N) : List Int := ((List.finRange N).filter s).map (fun i => (i.val : Int))

theorem length_roots (s : PSet N) : (roots s).length = card s := by
  simp [roots, card, List.countP_eq_length_filter]

theorem mem_roots (s : PSet N) (i : Fin N) : (i.val : Int) ∈ roots s ↔ s i = true := by
  simp only [roots, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  constructor
  · rintro ⟨j, hj, e⟩
    have : j = i := Fin.ext (by omega)
    exact this ▸ hj
  · intro h; exact ⟨i, h, rfl⟩

theorem neg_one_not_mem_roots (s : PSet N) : (-1 : Int) ∉ roots s := by
  simp only [roots, List.mem_map]
  rintro ⟨j, _, e⟩; omega

theorem dot_set_pair (d : Nat) (s : PSet N) (hs : card s ≤ d) (p : Pair N) :
    dot (idx d) (symU (coef (roots s))) (symF p.1.val p.2.val) = 0 ↔ meets s p = true := by
  rw [dot_idx, ev_coef _ _ _ (by rw [length_roots]; exact hs), ev_coef _ _ _ (by rw [length_roots]; exact hs),
    Int.mul_eq_zero, prodAt_eq_zero, prodAt_eq_zero, mem_roots, mem_roots]
  simp [meets]

theorem skew_pairs {N} (d : Nat) (L : List (Pair N × PSet N)) (hcard : ∀ a ∈ L, card a.2 ≤ d)
    (hself : ∀ a ∈ L, meets a.2 a.1 = false)
    (hskew : L.Pairwise (fun earlier later => meets later.2 earlier.1 = true))
    (last : PSet N) (hl : card last ≤ d) (hlast : ∀ a ∈ L, meets last a.1 = true) :
    2 * (L.length + 1) ≤ (d + 1) * (d + 2) := by
  let g : Pair N × PSet N → (Nat × Nat → Int) × (Nat × Nat → Int) :=
    fun a => (symU (coef (roots a.2)), symF a.1.1.val a.1.2.val)
  have key := triangular_le (idx d) (L.map g ++ [(symU (coef (roots last)), symF (-1) (-1))]) ?_ ?_
  · rw [← length_idx]; simp at key; omega
  · intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      intro h
      have := (dot_set_pair d b.2 (hcard b hb) b.1).1 h
      rw [hself b hb] at this; exact absurd this (by simp)
    · have : a = (symU (coef (roots last)), symF (-1) (-1)) := by simpa using ha
      subst this
      show dot (idx d) (symU (coef (roots last))) (symF (-1) (-1)) ≠ 0
      rw [dot_idx, ev_coef _ _ _ (by rw [length_roots]; exact hl)]
      intro h
      rcases Int.mul_eq_zero.1 h with h | h <;>
        exact neg_one_not_mem_roots last ((prodAt_eq_zero _ _).1 h)
  · rw [List.pairwise_append]
    refine ⟨?_, by simp, ?_⟩
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ hskew
      intro a b _ hb hab
      exact (dot_set_pair d b.2 (hcard b hb) a.1).2 hab
    · intro a ha b hb
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
      have : b = (symU (coef (roots last)), symF (-1) (-1)) := by simpa using hb
      subst this
      exact (dot_set_pair d last hl c.1).2 (hlast c hc)

def pathRows : List (Pair 3 × PSet 3) := [((0, 1), single 2), ((0, 2), single 1)]

theorem path_meets_bound :
    (∀ a ∈ pathRows, card a.2 ≤ 1) ∧ (∀ a ∈ pathRows, meets a.2 a.1 = false) ∧
    pathRows.Pairwise (fun earlier later => meets later.2 earlier.1 = true) ∧
    card (single (0 : Fin 3)) ≤ 1 ∧ (∀ a ∈ pathRows, meets (single 0) a.1 = true) ∧
    2 * (pathRows.length + 1) = (1 + 1) * (1 + 2) := by
  simp [pathRows, meets, single]

def triangleRows : List (Pair 3 × PSet 3) := [((0, 1), single 2), ((0, 2), single 1), ((1, 2), single 0)]

theorem triangle_needs_last :
    (∀ a ∈ triangleRows, card a.2 ≤ 1) ∧ (∀ a ∈ triangleRows, meets a.2 a.1 = false) ∧
    triangleRows.Pairwise (fun earlier later => meets later.2 earlier.1 = true) ∧
    ¬ 2 * (triangleRows.length + 1) ≤ (1 + 1) * (1 + 2) := by
  simp [triangleRows, meets, single]

end Moulin.Ident

#print axioms Moulin.Ident.triangular_le
#print axioms Moulin.Ident.skew_pairs
#print axioms Moulin.Ident.path_meets_bound
#print axioms Moulin.Ident.triangle_needs_last
