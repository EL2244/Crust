import Mathlib
set_option linter.deprecated false
set_option linter.unusedSectionVars false
/-! Theorem 8 (exact quotient) for blind digests with a state, via the Steinitz (Grinberg–Sevastyanov) ordering, and a proof of that ordering. -/
open Finset
namespace Canon

variable {m : ℕ} {Y Z : Type*}

def toZ (x : Fin m → ℕ) : Fin m → ℤ := fun i => x i

/-- D is blind with state St: D (u + w) depends only on St u and w whenever |u + w| ≤ n. -/
def Blind (D : (Fin m → ℕ) → Y) (St : (Fin m → ℕ) → Z) (n : ℕ) : Prop :=
  ∃ U : Z → (Fin m → ℕ) → Y, ∀ u w, ∑ i, (u + w) i ≤ n → D (u + w) = U (St u) w

/-- A blind digest is unchanged when u is swapped for u' of the same size and state. -/
lemma blind_step {D : (Fin m → ℕ) → Y} {St : (Fin m → ℕ) → Z} {n : ℕ} (hD : Blind D St n)
    {u u' w : Fin m → ℕ} (hs : ∑ i, u i = ∑ i, u' i) (hst : St u = St u')
    (hn : ∑ i, (u + w) i ≤ n) : D (u + w) = D (u' + w) := by
  obtain ⟨U, hU⟩ := hD
  have hn' : ∑ i, (u' + w) i ≤ n := by
    have h := hn
    simp only [Pi.add_apply, sum_add_distrib] at h ⊢
    omega
  rw [hU u w hn, hU u' w hn', hst]

/-- R = {u - u' : u, u' ∈ {0..b}^m, |u| = |u'|, St u = St u'}. -/
def R (St : (Fin m → ℕ) → Z) (b : ℕ) : Set (Fin m → ℤ) :=
  {r | ∃ u u', (∀ i, u i ≤ b) ∧ (∀ i, u' i ≤ b) ∧ ∑ i, u i = ∑ i, u' i ∧ St u = St u' ∧
    r = toZ u - toZ u'}

/-- The lattice Λ spanned by R. -/
def La (St : (Fin m → ℕ) → Z) (b : ℕ) : AddSubgroup (Fin m → ℤ) := AddSubgroup.closure (R St b)

/-- Steinitz ordering with constant c: sum-zero integer vectors of max-norm ≤ b can be ordered
with every prefix within c·b (in max-norm) of the segment [0, total]. Grinberg–Sevastyanov: c = m - 1. -/
def Steinitz (m b c : ℕ) : Prop :=
  ∀ l : List (Fin m → ℤ), (∀ r ∈ l, (∀ i, |r i| ≤ b) ∧ ∑ i, r i = 0) →
    ∃ l' : List (Fin m → ℤ), l'.Perm l ∧ ∀ k, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      ∀ i, |(((l'.take k).sum i : ℤ) : ℝ) - t * (l.sum i : ℤ)| ≤ c * b

lemma R_neg {St : (Fin m → ℕ) → Z} {b} {r} (h : r ∈ R St b) : -r ∈ R St b := by
  obtain ⟨u, u', a1, a2, a3, a4, rfl⟩ := h
  exact ⟨u', u, a2, a1, a3.symm, a4.symm, by simp⟩

lemma La_list {St : (Fin m → ℕ) → Z} {b} {z} (h : z ∈ La St b) :
    ∃ l : List (Fin m → ℤ), (∀ r ∈ l, r ∈ R St b) ∧ l.sum = z := by
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨[x], by simpa using hx, by simp⟩
  | zero => exact ⟨[], by simp, rfl⟩
  | add _ _ _ _ a c =>
    obtain ⟨l, h1, rfl⟩ := a; obtain ⟨l', h2, rfl⟩ := c
    exact ⟨l ++ l', fun r hr => (List.mem_append.mp hr).elim (h1 r) (h2 r), by simp⟩
  | neg _ _ a =>
    obtain ⟨l, h1, rfl⟩ := a
    refine ⟨l.map (-·), ?_, by rw [List.sum_neg]⟩
    intro r hr; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr; exact R_neg (h1 s hs)

/-- walk lemma: if every partial point before a step is ≥ b·1, each step keeps D and the level. -/
theorem walk {D : (Fin m → ℕ) → Y} {St : (Fin m → ℕ) → Z} {n b} (hD : Blind D St n)
    (l : List (Fin m → ℤ)) (hl : ∀ r ∈ l, r ∈ R St b) (x x' : Fin m → ℕ) (hn : ∑ i, x i ≤ n)
    (hp : ∀ k i, (b : ℤ) ≤ x i + (l.take k).sum i) (he : toZ x' = toZ x + l.sum) :
    D x = D x' := by
  induction l generalizing x with
  | nil =>
    have : x = x' := funext fun i => by
      have := congrFun he i; simp [toZ] at this; exact this.symm
    rw [this]
  | cons r l ih =>
    obtain ⟨u, u', a1, a2, a3, a4, hr⟩ := hl r (by simp)
    have hx : ∀ i, u' i ≤ x i := fun i => by
      have := hp 0 i; have := a2 i; simp at *; omega
    have e : x = u' + (x - u') := funext fun i => by have := hx i; simp; omega
    have e2 : ∀ i, ((u + (x - u')) i : ℤ) = x i + r i := fun i => by
      have := hx i; simp [hr, toZ]; omega
    have hs : ∑ i, (u + (x - u')) i = ∑ i, x i := by
      conv_rhs => rw [e]
      simp only [Pi.add_apply, sum_add_distrib, a3]
    have h1 : D (u + (x - u')) = D x := by
      conv_rhs => rw [e]
      exact blind_step (w := x - u') hD a3 a4 (hs ▸ hn)
    rw [← h1]
    refine ih (fun s hs => hl s (List.mem_cons_of_mem _ hs)) _ (hs ▸ hn) ?_ ?_
    · intro k i
      have := hp (k + 1) i
      rw [e2]; simpa [add_assoc] using this
    · funext i
      have := congrFun he i
      simp only [toZ, Pi.add_apply, List.sum_cons] at this
      show (x' i : ℤ) = ((u + (x - u')) i : ℤ) + l.sum i
      rw [e2, this, add_assoc]

/-- Exact quotient structure with Steinitz constant c: padding (c+1)·b. For c = m-1 this is m·b. -/
theorem sSteinitz {D : (Fin m → ℕ) → Y} {St : (Fin m → ℕ) → Z} {n b c} (hD : Blind D St n)
    (hS : Steinitz m b c)
    (x x' : Fin m → ℕ) (hn : ∑ i, x i ≤ n) (hx : ∀ i, (c + 1) * b ≤ x i)
    (hx' : ∀ i, (c + 1) * b ≤ x' i) (h : toZ x' - toZ x ∈ La St b) : D x = D x' := by
  obtain ⟨l, h1, h2⟩ := La_list h
  obtain ⟨l', p, q⟩ := hS l (by
    intro r hr
    obtain ⟨u, u', a1, a2, a3, -, rfl⟩ := h1 r hr
    refine ⟨fun i => ?_, ?_⟩
    · have := a1 i; have := a2 i
      simp only [toZ, Pi.sub_apply, abs_le]; omega
    · simp only [toZ, Pi.sub_apply, sum_sub_distrib]
      rw [← Nat.cast_sum, ← Nat.cast_sum, a3, sub_self])
  refine walk (b := b) hD l' (fun r hr => h1 r (p.subset hr)) x x' hn ?_ (by rw [p.sum_eq, h2]; abel)
  intro k i
  obtain ⟨t, t0, t1, ht⟩ := q k
  have a := (abs_le.mp (ht i)).1
  rw [h2] at a
  simp only [toZ, Pi.sub_apply, Int.cast_sub, Int.cast_natCast] at a
  have b1 : ((c : ℝ) + 1) * b ≤ x i := by exact_mod_cast hx i
  have b2 : ((c : ℝ) + 1) * b ≤ x' i := by exact_mod_cast hx' i
  have : (b : ℝ) ≤ x i + (((l'.take k).sum i : ℤ) : ℝ) := by
    nlinarith [mul_nonneg t0 (sub_nonneg.mpr b2), mul_nonneg (sub_nonneg.mpr t1) (sub_nonneg.mpr b1)]
  exact_mod_cast this

/-- Exact quotient structure at padding m·b, given the Steinitz ordering with constant m - 1. -/
theorem quotient_given_order {D : (Fin m → ℕ) → Y} {St : (Fin m → ℕ) → Z} {n b}
    (hD : Blind D St n) (hS : Steinitz m b (m - 1))
    (x x' : Fin m → ℕ) (hn : ∑ i, x i ≤ n) (hx : ∀ i, m * b ≤ x i)
    (hx' : ∀ i, m * b ≤ x' i) (h : toZ x' - toZ x ∈ La St b) : D x = D x' := by
  refine sSteinitz hD hS x x' hn (fun i => ?_) (fun i => ?_) h
  · rw [Nat.sub_add_cancel i.pos]; exact hx i
  · rw [Nat.sub_add_cancel i.pos]; exact hx' i

/-- Each slice |u| = s of the box {0..b}^m meets at most |Z| cosets of La St b. -/
theorem slice_cosets [Finite Z] (St : (Fin m → ℕ) → Z) (b s : ℕ) :
    ((fun u => (QuotientAddGroup.mk (toZ u) : (Fin m → ℤ) ⧸ La St b)) ''
      {u | (∀ i, u i ≤ b) ∧ ∑ i, u i = s}).encard ≤ ENat.card Z := by
  classical
  set B : Set (Fin m → ℕ) := {u | (∀ i, u i ≤ b) ∧ ∑ i, u i = s}
  let F : Z → (Fin m → ℤ) ⧸ La St b := fun y =>
    if h : ∃ u ∈ B, St u = y then QuotientAddGroup.mk (toZ h.choose) else 0
  refine (Set.encard_le_encard (t := F '' Set.univ) ?_).trans
    ((Set.encard_image_le _ _).trans (by simp))
  rintro _ ⟨u, hu, rfl⟩
  have h : ∃ v ∈ B, St v = St u := ⟨u, hu, rfl⟩
  refine ⟨St u, trivial, ?_⟩
  simp only [F, dif_pos h]
  rw [QuotientAddGroup.eq]
  exact AddSubgroup.subset_closure ⟨u, h.choose, hu.1, h.choose_spec.1.1,
    hu.2.trans h.choose_spec.1.2.symm, h.choose_spec.2.symm, by abel⟩

section steinitz
variable {ι : Type*} [DecidableEq ι]

lemma dep (hm : 0 < m) (v : ι → Fin m → ℝ) (hv : ∀ j, ∑ i, v j i = 0) (F : Finset ι)
    (hF : m < #F) : ∃ z : ι → ℝ, (∀ j, j ∉ F → z j = 0) ∧ (∃ j ∈ F, z j ≠ 0) ∧
      ∑ j ∈ F, z j = 0 ∧ ∀ i, ∑ j ∈ F, z j * v j i = 0 := by
  have hn : ¬ LinearIndependent ℝ (fun j : F => fun i => v j i + 1) := by
    intro h
    have := h.fintype_card_le_finrank
    simp at this; omega
  obtain ⟨g, h1, j0, h2⟩ := Fintype.not_linearIndependent_iff.mp hn
  let z : ι → ℝ := fun j => if h : j ∈ F then g ⟨j, h⟩ else 0
  have h3 : ∀ i, ∑ j ∈ F, z j * v j i + ∑ j ∈ F, z j = 0 := by
    intro i
    have := congrFun h1 i
    rw [← sum_add_distrib, ← sum_coe_sort]
    simpa [z, mul_add] using this
  have h4 : ∑ j ∈ F, z j = 0 := by
    have := sum_congr (rfl : (univ : Finset (Fin m)) = univ) fun i _ => h3 i
    rw [sum_add_distrib, sum_comm] at this
    simp only [← mul_sum, hv] at this
    have hm' : (m : ℝ) ≠ 0 := by positivity
    simpa [hm', hm.ne'] using this
  exact ⟨z, fun j hj => by simp [z, hj], ⟨j0, j0.2, by simpa [z] using h2⟩, h4,
    fun i => by simpa [h4] using h3 i⟩

lemma vertex (hm : 0 < m) (v : ι → Fin m → ℝ) (hv : ∀ j, ∑ i, v j i = 0) (A : Finset ι)
    (y : Fin m → ℝ) (c : ℕ) : ∀ μ : ι → ℝ, #(A.filter fun j => μ j < 1) = c →
    (∀ j ∈ A, 0 ≤ μ j ∧ μ j ≤ 1) → ∑ j ∈ A, μ j = #A - m → (∀ i, ∑ j ∈ A, μ j * v j i = y i) →
    ∃ μ : ι → ℝ, (∀ j ∈ A, 0 ≤ μ j ∧ μ j ≤ 1) ∧ ∑ j ∈ A, μ j = #A - m ∧
      (∀ i, ∑ j ∈ A, μ j * v j i = y i) ∧ ∃ j ∈ A, μ j = 0 := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro μ hc h01 hs hy
  by_cases h0 : ∃ j ∈ A, μ j = 0
  · exact ⟨μ, h01, hs, hy, h0⟩
  have hpos : ∀ j ∈ A, 0 < μ j := fun j hj =>
    lt_of_le_of_ne (h01 j hj).1 fun e => h0 ⟨j, hj, e.symm⟩
  set F := A.filter fun j => μ j < 1 with hFd
  have hFA : F ⊆ A := filter_subset _ _
  have hF : m < #F := by
    have e1 : ∑ j ∈ A, (1 - μ j) = m := by rw [sum_sub_distrib, hs]; simp
    have e2 : ∑ j ∈ F, (1 - μ j) = ∑ j ∈ A, (1 - μ j) :=
      sum_subset hFA fun j hj hj' => by
        have : ¬ μ j < 1 := fun h => hj' (mem_filter.mpr ⟨hj, h⟩)
        linarith [(h01 j hj).2, not_lt.mp this]
    have hne : F.Nonempty := by
      rw [nonempty_iff_ne_empty]; intro h
      rw [h, e1] at e2
      have : (0 : ℝ) < m := by positivity
      simp at e2; linarith
    have e3 : ∑ j ∈ F, (1 - μ j) < ∑ j ∈ F, (1 : ℝ) :=
      sum_lt_sum_of_nonempty hne fun j hj => by linarith [hpos j (hFA hj)]
    rw [e2, e1] at e3
    simpa using e3
  obtain ⟨z, z0, ⟨j1, hj1, zj1⟩, zs, zv⟩ := dep hm v hv F hF
  let s : ι → ℝ := fun j => if 0 < z j then (1 - μ j) / z j else μ j / (-z j)
  obtain ⟨j0, hj0, hmin⟩ := exists_min_image (F.filter fun j => z j ≠ 0) s
    ⟨j1, mem_filter.mpr ⟨hj1, zj1⟩⟩
  obtain ⟨hj0F, zj0⟩ := mem_filter.mp hj0
  have ht : 0 ≤ s j0 := by
    have := h01 j0 (hFA hj0F)
    simp only [s]; split_ifs with h
    · exact div_nonneg (by linarith) h.le
    · exact div_nonneg this.1 (by linarith)
  let ν : ι → ℝ := fun j => μ j + s j0 * z j
  have n01 : ∀ j ∈ A, 0 ≤ ν j ∧ ν j ≤ 1 := by
    intro j hj
    have hb := h01 j hj
    by_cases hz : z j = 0
    · simpa [ν, hz] using hb
    have hjF : j ∈ F := by by_contra h; exact hz (z0 j h)
    have hm := hmin j (mem_filter.mpr ⟨hjF, hz⟩)
    rcases lt_or_gt_of_ne hz with h | h
    · have : s j = μ j / (-z j) := if_neg (not_lt.mpr h.le)
      rw [this, le_div_iff₀ (by linarith)] at hm
      constructor
      · simp only [ν]; linarith
      · simp only [ν]; nlinarith [hb.2]
    · have : s j = (1 - μ j) / z j := if_pos h
      rw [this, le_div_iff₀ h] at hm
      constructor
      · simp only [ν]; nlinarith [hb.1]
      · simp only [ν]; linarith
  have ns : ∑ j ∈ A, ν j = #A - m := by
    have : ∑ j ∈ A, z j = 0 := by rw [← sum_subset hFA fun j _ h => z0 j h, zs]
    simp only [ν, sum_add_distrib, ← mul_sum, this, hs]; ring
  have ny : ∀ i, ∑ j ∈ A, ν j * v j i = y i := by
    intro i
    have : ∑ j ∈ A, z j * v j i = 0 := by
      rw [← sum_subset hFA fun j _ h => by rw [z0 j h, zero_mul], zv]
    simp only [ν, add_mul, mul_assoc, sum_add_distrib, ← mul_sum, this, hy]; ring
  by_cases h : 0 < z j0
  · have e : ν j0 = 1 := by
      have : s j0 = (1 - μ j0) / z j0 := if_pos h
      simp only [ν]; rw [this]; field_simp; ring
    refine ih _ ?_ ν rfl n01 ns ny
    rw [← hc]
    refine card_lt_card ⟨fun j hj => ?_, fun hh => ?_⟩
    · by_contra hjF
      obtain ⟨a, b⟩ := mem_filter.mp hj
      refine hjF (mem_filter.mpr ⟨a, ?_⟩)
      simpa [ν, z0 j hjF] using b
    · have := (mem_filter.mp (hh hj0F)).2
      linarith
  · refine ⟨ν, n01, ns, ny, j0, hFA hj0F, ?_⟩
    have : s j0 = μ j0 / (-z j0) := if_neg h
    simp only [ν]; rw [this]; field_simp; ring

lemma abs_list_le (f : ι → ℝ) (b : ℝ) (hf : ∀ j, |f j| ≤ b) (l : List ι) :
    |(l.map f).sum| ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    linarith [abs_add_le (f a) (l.map f).sum, hf a]

lemma order (d : ℕ) (v : ι → Fin (d + 1) → ℝ) (hv : ∀ j, ∑ i, v j i = 0) (b : ℝ) (hb0 : 0 ≤ b)
    (hb : ∀ j i, |v j i| ≤ b) (x : Fin (d + 1) → ℝ) (n : ℕ) : ∀ A : Finset ι, #A = n →
    (n ≤ d ∨ ∃ (μ : ι → ℝ) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧ (∀ j ∈ A, 0 ≤ μ j ∧ μ j ≤ 1) ∧
      ∑ j ∈ A, μ j = n - d ∧ ∀ i, ∑ j ∈ A, μ j * v j i = t * x i) →
    ∃ l : List ι, (l : Multiset ι) = A.val ∧ ∀ k, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      ∀ i, |((l.take k).map fun j => v j i).sum - t * x i| ≤ d * b := by
  have small : ∀ A : Finset ι, #A ≤ d → ∃ l : List ι, (l : Multiset ι) = A.val ∧ ∀ k, ∃ t : ℝ,
      0 ≤ t ∧ t ≤ 1 ∧ ∀ i, |((l.take k).map fun j => v j i).sum - t * x i| ≤ d * b := by
    intro A hA
    refine ⟨A.toList, A.coe_toList, fun k => ⟨0, le_rfl, zero_le_one, fun i => ?_⟩⟩
    rw [zero_mul, sub_zero]
    refine (abs_list_le _ b (fun j => hb j i) _).trans (mul_le_mul_of_nonneg_right ?_ hb0)
    have : (A.toList.take k).length ≤ d := by simp; omega
    exact_mod_cast this
  induction n with
  | zero => intro A hA _; exact small A (by omega)
  | succ n ih =>
    intro A hA h
    by_cases hd : n + 1 ≤ d
    · exact small A (by omega)
    obtain ⟨μ, t, t0, t1, h01, hs, hy⟩ := h.resolve_left hd
    have hnd : (d : ℝ) ≤ n := by exact_mod_cast (by omega : d ≤ n)
    set ρ : ℝ := (n - d) / (n + 1 - d) with hρ
    have hden : (0 : ℝ) < n + 1 - d := by linarith
    have ρ0 : 0 ≤ ρ := div_nonneg (by linarith) hden.le
    have ρ1 : ρ ≤ 1 := by rw [hρ, div_le_one hden]; linarith
    obtain ⟨ν, n01, ns, ny, j0, hj0, nz⟩ := vertex (Nat.succ_pos d) v hv A (fun i => ρ * t * x i) _
      (fun j => ρ * μ j) rfl
      (fun j hj => ⟨mul_nonneg ρ0 (h01 j hj).1, mul_le_one₀ ρ1 (h01 j hj).1 (h01 j hj).2⟩)
      (by rw [← mul_sum, hs, hA, hρ]; push_cast; field_simp; ring)
      (fun i => by simp only [mul_assoc, ← mul_sum, hy])
    obtain ⟨l, hl, hp⟩ := ih (A.erase j0) (by rw [card_erase_of_mem hj0]; omega)
      (Or.inr ⟨ν, ρ * t, mul_nonneg ρ0 t0, mul_le_one₀ ρ1 t0 t1,
        fun j hj => n01 j (mem_of_mem_erase hj),
        by rw [sum_erase _ nz, ns, hA]; push_cast; ring,
        fun i => by rw [sum_erase _ (by rw [nz, zero_mul]), ny]⟩)
    have hl' : ((l ++ [j0] : List ι) : Multiset ι) = A.val := by
      rw [← Multiset.coe_add, hl, Multiset.coe_singleton, add_comm, Multiset.singleton_add,
        erase_val, Multiset.cons_erase hj0]
    refine ⟨l ++ [j0], hl', fun k => ?_⟩
    by_cases hk : k ≤ l.length
    · rw [List.take_append_of_le_length hk]; exact hp k
    · refine ⟨t, t0, t1, fun i => ?_⟩
      rw [List.take_of_length_le (by simp; omega), ← Multiset.sum_coe, ← Multiset.map_coe, hl',
        ← hy]
      show |∑ j ∈ A, v j i - _| ≤ _
      rw [← sum_sub_distrib]
      calc _ ≤ ∑ j ∈ A, |v j i - μ j * v j i| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ A, (1 - μ j) * b := sum_le_sum fun j hj => by
            have : 0 ≤ 1 - μ j := by linarith [(h01 j hj).2]
            rw [← one_sub_mul, abs_mul, abs_of_nonneg this]
            exact mul_le_mul_of_nonneg_left (hb j i) this
        _ = d * b := by
            rw [← sum_mul, sum_sub_distrib, hs]; simp [hA]

lemma cast_sum_apply (f : ι → Fin m → ℤ) (i : Fin m) (l : List ι) :
    (((l.map f).sum i : ℤ) : ℝ) = (l.map fun j => (f j i : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- Steinitz lemma, Grinberg–Sevastyanov constant m-1 on the sum-zero hyperplane, l_inf. -/
theorem steinitz (m b : ℕ) : Steinitz m b (m - 1) := by
  intro l hl
  rcases m with _ | d
  · exact ⟨l, List.Perm.refl _, fun k => ⟨0, le_rfl, zero_le_one, fun i => i.elim0⟩⟩
  have hx : ∀ i, ((l.sum i : ℤ) : ℝ) = ∑ j, (l.get j i : ℝ) := by
    intro i
    conv_lhs => rw [← List.map_get_finRange l]
    rw [cast_sum_apply, Fin.sum_univ_def]
  obtain ⟨o, ho, hp⟩ := order d (fun (j : Fin l.length) i => (l.get j i : ℝ))
    (fun j => by exact_mod_cast (hl _ (List.get_mem l j)).2) b (by positivity)
    (fun j i => by exact_mod_cast (hl _ (List.get_mem l j)).1 i) (fun i => (l.sum i : ℤ))
    l.length univ (by simp) (by
      by_cases h : l.length ≤ d
      · exact Or.inl h
      have h1 : (d : ℝ) < l.length := by exact_mod_cast not_le.mp h
      have h2 : (0 : ℝ) ≤ d := by positivity
      have h3 : (0 : ℝ) < l.length := by linarith
      have a : (0 : ℝ) ≤ (l.length - d) / l.length := div_nonneg (by linarith) h3.le
      have c : ((l.length : ℝ) - d) / l.length ≤ 1 := by rw [div_le_one h3]; linarith
      refine Or.inr ⟨fun _ => (l.length - d) / l.length, _, a, c, fun _ _ => ⟨a, c⟩, ?_, ?_⟩
      · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
      · intro i; rw [← mul_sum, hx])
  refine ⟨o.map l.get, ?_, fun k => ?_⟩
  · have : o.Perm (List.finRange l.length) := Multiset.coe_eq_coe.mp (ho.trans (val_univ_fin _))
    have := this.map l.get
    rwa [List.map_get_finRange] at this
  · obtain ⟨t, t0, t1, ht⟩ := hp k
    refine ⟨t, t0, t1, fun i => ?_⟩
    rw [← List.map_take, cast_sum_apply]
    simpa using ht i
end steinitz

/-- Exact quotient structure at padding m·b, with the Steinitz ordering proved. -/
theorem sSteinitz_full {D : (Fin m → ℕ) → Y} {St : (Fin m → ℕ) → Z} {n b} (hD : Blind D St n)
    (x x' : Fin m → ℕ) (hn : ∑ i, x i ≤ n) (hx : ∀ i, m * b ≤ x i)
    (hx' : ∀ i, m * b ≤ x' i) (h : toZ x' - toZ x ∈ La St b) : D x = D x' :=
  quotient_given_order hD (steinitz m b) x x' hn hx hx' h

/-- The size, and the sum of the elements' 256-bit words. -/
def xorDigest (g : Fin 265 → Fin 256 → ZMod 2) (x : Fin 265 → ℕ) : ℕ × (Fin 256 → ZMod 2) :=
  (∑ i, x i, fun j => ∑ i, (x i : ZMod 2) * g i j)

lemma xor_card_lt : 266 * 2 ^ 256 < (2 : ℕ) ^ 265 := by
  have e : (2 : ℕ) ^ 265 = 2 ^ 9 * 2 ^ 256 := by rw [← pow_add]
  have e9 : (2 : ℕ) ^ 9 = 512 := by norm_num
  have hp : 0 < (2 : ℕ) ^ 256 := by positivity
  rw [e, e9]
  generalize (2 : ℕ) ^ 256 = x at hp ⊢
  omega

/-- This digest is blind, and two different sets of one size have the same state. -/
theorem blind_instance (g : Fin 265 → Fin 256 → ZMod 2) (n : ℕ) :
    Blind (xorDigest g) (xorDigest g) n ∧ ∃ r ∈ R (xorDigest g) 1, r ≠ 0 := by
  refine ⟨?_, ?_⟩
  · refine ⟨fun s w => (s.1 + ∑ i, w i, s.2 + fun j => ∑ i, (w i : ZMod 2) * g i j),
      fun u w _ => Prod.ext ?_ (funext fun j => ?_)⟩
    · simp [xorDigest, sum_add_distrib]
    · simp [xorDigest, sum_add_distrib, add_mul]
  · have hb : ∀ a : Fin 265 → Fin 2, ∑ i, (a i : ℕ) < 266 := by
      intro a
      calc ∑ i, (a i : ℕ) ≤ ∑ _i : Fin 265, 1 :=
            Finset.sum_le_sum fun i _ => by have := (a i).isLt; omega
        _ = 265 := by simp
        _ < 266 := by norm_num
    let f : (Fin 265 → Fin 2) → Fin 266 × (Fin 256 → ZMod 2) := fun a =>
      (⟨∑ i, (a i : ℕ), hb a⟩, (xorDigest g (fun i => (a i : ℕ))).2)
    have hc : Fintype.card (Fin 266 × (Fin 256 → ZMod 2)) < Fintype.card (Fin 265 → Fin 2) := by
      simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      exact xor_card_lt
    obtain ⟨a, a', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at heq
    obtain ⟨hs, h2⟩ := heq
    have hst : xorDigest g (fun i => (a i : ℕ)) = xorDigest g (fun i => (a' i : ℕ)) :=
      Prod.ext (by simp only [xorDigest]; exact hs) h2
    have ha : ∀ i, (a i : ℕ) ≤ 1 := fun i => by have := (a i).isLt; omega
    have ha' : ∀ i, (a' i : ℕ) ≤ 1 := fun i => by have := (a' i).isLt; omega
    refine ⟨toZ (fun i => (a i : ℕ)) - toZ (fun i => (a' i : ℕ)),
      ⟨fun i => (a i : ℕ), fun i => (a' i : ℕ), ha, ha', hs, hst, rfl⟩, ?_⟩
    intro h
    apply hne
    funext i
    have := congrFun h i
    simp only [toZ, Pi.sub_apply, Pi.zero_apply, sub_eq_zero, Nat.cast_inj] at this
    exact Fin.ext this

end Canon
#print axioms Canon.walk
#print axioms Canon.sSteinitz
#print axioms Canon.quotient_given_order
#print axioms Canon.slice_cosets
#print axioms Canon.steinitz
#print axioms Canon.sSteinitz_full
#print axioms Canon.blind_step
#print axioms Canon.blind_instance
