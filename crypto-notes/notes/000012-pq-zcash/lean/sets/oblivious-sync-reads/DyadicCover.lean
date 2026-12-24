import Mathlib
/-! The dyadic cover of a range, and binary search. -/
namespace DyadicCover
/-- cover of [lo,hi) inside node (l,a); node (l,a) holds the epochs e with e / 2^l = a -/
def cover (lo hi : ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, a => if lo ≤ a ∧ a < hi then [(0,a)] else []
  | l+1, a => if lo ≤ a * 2^(l+1) ∧ (a+1) * 2^(l+1) ≤ hi then [(l+1,a)]
      else cover lo hi l (2*a) ++ cover lo hi l (2*a+1)

theorem cover_covers (lo hi e : ℕ) (h1 : lo ≤ e) (h2 : e < hi) :
    ∀ l a, e / 2^l = a → ∃ B ∈ cover lo hi l a, B.1 ≤ l ∧ e / 2^B.1 = B.2
  | 0, a, h => by
      have : e = a := by simpa using h
      subst this
      exact ⟨(0,e), by simp [cover, h1, h2], le_rfl, by simp⟩
  | l+1, a, h => by
      unfold cover
      split_ifs with hc
      · exact ⟨(l+1,a), by simp, le_rfl, h⟩
      · have h3 : e / 2^l / 2 = a := by rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact h
        have h4 : e / 2^l = 2*a ∨ e / 2^l = 2*a+1 := by omega
        rcases h4 with h4 | h4
        · obtain ⟨B, hB, hl, he⟩ := cover_covers lo hi e h1 h2 l _ h4
          exact ⟨B, List.mem_append_left _ hB, by omega, he⟩
        · obtain ⟨B, hB, hl, he⟩ := cover_covers lo hi e h1 h2 l _ h4
          exact ⟨B, List.mem_append_right _ hB, by omega, he⟩

theorem cover_inside (lo hi e : ℕ) :
    ∀ l a, ∀ B ∈ cover lo hi l a, e / 2^B.1 = B.2 → lo ≤ e ∧ e < hi
  | 0, a, B, hB, h => by
      unfold cover at hB
      split_ifs at hB with hc
      · simp at hB; subst hB; simp at h; omega
      · simp at hB
  | l+1, a, B, hB, h => by
      unfold cover at hB
      split_ifs at hB with hc
      · simp at hB; subst hB
        simp only at h
        have hp : 0 < 2^(l+1) := by positivity
        have h5 := Nat.div_mul_le_self e (2^(l+1))
        have h6 := Nat.lt_div_mul_add (a := e) hp
        rw [h] at h5 h6
        constructor
        · omega
        · have : (a+1) * 2^(l+1) = a * 2^(l+1) + 2^(l+1) := by ring
          omega
      · rcases List.mem_append.mp hB with hB | hB
        · exact cover_inside lo hi e l _ B hB h
        · exact cover_inside lo hi e l _ B hB h

/-- a cover ending at or below U holds no node over an epoch at or above U -/
theorem dead_only (lo c U x l a : ℕ) (hc : c ≤ U) (hx : U ≤ x) :
    ∀ B ∈ cover lo c l a, x / 2^B.1 ≠ B.2 := fun B hB h => by
  have := cover_inside lo c x l a B hB h; omega

/-- every node of the cover of node (l,a) lies inside node (l,a) -/
theorem cover_node (lo hi e : ℕ) :
    ∀ l a, ∀ B ∈ cover lo hi l a, e / 2^B.1 = B.2 → e / 2^l = a
  | 0, a, B, hB, h => by
      unfold cover at hB
      split_ifs at hB with hc
      · simp at hB; subst hB; exact h
      · simp at hB
  | l+1, a, B, hB, h => by
      unfold cover at hB
      split_ifs at hB with hc
      · simp at hB; subst hB; exact h
      · have key : e / 2^l / 2 = a := by
          rcases List.mem_append.mp hB with hB | hB
          · have := cover_node lo hi e l _ B hB h; omega
          · have := cover_node lo hi e l _ B hB h; omega
        rw [pow_succ, ← Nat.div_div_eq_div_mul]; exact key

theorem cover_eq_of_mem (lo hi e : ℕ) : ∀ l a, ∀ B ∈ cover lo hi l a, ∀ B' ∈ cover lo hi l a,
    e / 2^B.1 = B.2 → e / 2^B'.1 = B'.2 → B = B'
  | 0, a, B, hB, B', hB', _, _ => by
      unfold cover at hB hB'
      split_ifs at hB hB' with hc
      · simp at hB hB'; rw [hB, hB']
      · simp at hB
  | l+1, a, B, hB, B', hB', h, h' => by
      unfold cover at hB hB'
      split_ifs at hB hB' with hc
      · simp at hB hB'; rw [hB, hB']
      · rcases List.mem_append.mp hB with hB | hB <;>
          rcases List.mem_append.mp hB' with hB' | hB'
        · exact cover_eq_of_mem lo hi e l _ B hB B' hB' h h'
        · have g1 := cover_node lo hi e l _ B hB h
          have g2 := cover_node lo hi e l _ B' hB' h'
          exfalso; omega
        · have g1 := cover_node lo hi e l _ B hB h
          have g2 := cover_node lo hi e l _ B' hB' h'
          exfalso; omega
        · exact cover_eq_of_mem lo hi e l _ B hB B' hB' h h'

/-- every epoch of [lo,hi) inside node (l,a) lies in exactly one node of the cover -/
theorem cover_unique (lo hi e l a : ℕ) (h1 : lo ≤ e) (h2 : e < hi) (h : e / 2^l = a) :
    ∃! B, B ∈ cover lo hi l a ∧ e / 2^B.1 = B.2 := by
  obtain ⟨B, hB, -, he⟩ := cover_covers lo hi e h1 h2 l a h
  exact ⟨B, ⟨hB, he⟩, fun B' hB' => cover_eq_of_mem lo hi e l a B' hB'.1 B hB hB'.2 he⟩

/-- binary search for key x over [lo,hi), by well-founded recursion on hi - lo -/
def bs (id : ℕ → ℕ) (x : ℕ) (lo hi : ℕ) : ℕ :=
  if h : lo < hi then
    (if id ((lo+hi)/2) < x then bs id x ((lo+hi)/2+1) hi else bs id x lo ((lo+hi)/2))
  else lo
termination_by hi - lo

/-- binary search finds the row in any strictly sorted table -/
theorem bs_finds (id : ℕ → ℕ) (u j : ℕ) (hs : ∀ a b, a < b → b < u → id a < id b) (hj : j < u)
    (lo hi : ℕ) (h1 : lo ≤ j) (h2 : j ≤ hi) (h3 : hi ≤ u) : bs id (id j) lo hi = j := by
  rw [bs]
  split_ifs with c0 c1
  · have hm : (lo+hi)/2 < j := by
      by_contra hn
      rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hn) with g | g
      · have := hs j _ g (by omega); omega
      · rw [← g] at c1; omega
    exact bs_finds id u j hs hj ((lo+hi)/2+1) hi (by omega) h2 h3
  · have hm : j ≤ (lo+hi)/2 := by
      by_contra hn
      exact c1 (hs _ j (by omega) hj)
    exact bs_finds id u j hs hj lo ((lo+hi)/2) h1 hm (by omega)
  · omega
termination_by hi - lo

/-- the number of probes of id made by bs id x lo hi -/
def bs_probes (id : ℕ → ℕ) (x : ℕ) (lo hi : ℕ) : ℕ :=
  if h : lo < hi then
    (if id ((lo+hi)/2) < x then bs_probes id x ((lo+hi)/2+1) hi
      else bs_probes id x lo ((lo+hi)/2)) + 1
  else 0
termination_by hi - lo

theorem bs_probes_lt_pow (id : ℕ → ℕ) (x : ℕ) :
    ∀ k lo hi, hi - lo < 2^k → bs_probes id x lo hi ≤ k
  | 0, lo, hi, h => by
      rw [pow_zero] at h
      have h0 : bs_probes id x lo hi = 0 := by
        rw [bs_probes, dif_neg (show ¬ lo < hi by omega)]
      omega
  | k+1, lo, hi, h => by
      rw [pow_succ] at h
      rw [bs_probes]
      split_ifs with c0 c1
      · have := bs_probes_lt_pow id x k ((lo+hi)/2+1) hi (by omega)
        omega
      · have := bs_probes_lt_pow id x k lo ((lo+hi)/2) (by omega)
        omega
      · omega

theorem lt_two_pow_log2 (n : ℕ) : n < 2 ^ (Nat.log2 n + 1) := by
  exact Nat.lt_log2_self

/-- binary search over [lo,hi) makes at most log2 (hi - lo) + 1 probes -/
theorem bs_probes_le (id : ℕ → ℕ) (x lo hi : ℕ) :
    bs_probes id x lo hi ≤ Nat.log2 (hi - lo) + 1 :=
  bs_probes_lt_pow id x _ lo hi (lt_two_pow_log2 _)
/-- The positions that binary search reads. -/
def bs_reads (id : ℕ → ℕ) (x : ℕ) (lo hi : ℕ) : List ℕ :=
  if h : lo < hi then
    (lo+hi)/2 :: (if id ((lo+hi)/2) < x then bs_reads id x ((lo+hi)/2+1) hi
      else bs_reads id x lo ((lo+hi)/2))
  else []
termination_by hi - lo

/-- The search depends only on the entries at `bs_reads`, and `bs_probes` counts them. -/
theorem bs_local (id id' : ℕ → ℕ) (x lo hi : ℕ) (h : ∀ p ∈ bs_reads id x lo hi, id' p = id p) :
    bs id' x lo hi = bs id x lo hi ∧ (bs_reads id x lo hi).length = bs_probes id x lo hi := by
  by_cases c0 : lo < hi
  · have hm := h ((lo+hi)/2) (by rw [bs_reads, dif_pos c0]; exact List.mem_cons_self ..)
    rw [bs.eq_1 id' x lo hi, bs.eq_1 id x lo hi, bs_reads.eq_1 id x lo hi,
      bs_probes.eq_1 id x lo hi]
    simp only [dif_pos c0]
    rw [hm]
    split_ifs with c1
    · have ih := bs_local id id' x ((lo+hi)/2+1) hi (fun p hp => h p (by
        rw [bs_reads, dif_pos c0, if_pos c1]; exact List.mem_cons_of_mem _ hp))
      exact ⟨ih.1, by simp [ih.2]⟩
    · have ih := bs_local id id' x lo ((lo+hi)/2) (fun p hp => h p (by
        rw [bs_reads, dif_pos c0, if_neg c1]; exact List.mem_cons_of_mem _ hp))
      exact ⟨ih.1, by simp [ih.2]⟩
  · rw [bs.eq_1 id' x lo hi, bs.eq_1 id x lo hi, bs_reads.eq_1 id x lo hi,
      bs_probes.eq_1 id x lo hi]
    simp only [dif_neg c0]
    simp
termination_by hi - lo

end DyadicCover
#print axioms DyadicCover.bs_finds
#print axioms DyadicCover.cover_covers
#print axioms DyadicCover.dead_only
#print axioms DyadicCover.cover_node
#print axioms DyadicCover.cover_eq_of_mem
#print axioms DyadicCover.cover_unique
#print axioms DyadicCover.bs_probes_lt_pow
#print axioms DyadicCover.lt_two_pow_log2
#print axioms DyadicCover.bs_probes_le
#print axioms DyadicCover.bs_local
