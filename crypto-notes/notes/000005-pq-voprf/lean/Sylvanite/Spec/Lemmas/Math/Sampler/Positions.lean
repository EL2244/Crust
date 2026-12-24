import Sylvanite.Spec.Lemmas.Math.Sampler.UniformMore
/-!
Output law of the `positions` sampler for logN ≤ 64: each ascending list of `l` indices below 2^logN gets equal mass,
at most 1/C(2^logN, l); `queries` scales it by 2^-g.
-/
open PMF ENNReal
namespace Sylvanite.Sampler

/-- The mass of each fresh value when `k` values are taken. -/
noncomputable def freshMass (logN k : ℕ) : ℝ≥0∞ :=
  ((2 : ℝ≥0∞) ^ logN)⁻¹ * ∑ i ∈ Finset.range cap, ((k : ℝ≥0∞) / 2 ^ logN) ^ i

/-- Strictly ascending and below `2 ^ logN`. -/
def Asc (logN : ℕ) (v : List ℕ) : Prop := v.Pairwise (· < ·) ∧ ∀ x ∈ v, x < 2 ^ logN

theorem Asc.nodup {logN v} (h : Asc logN v) : v.Nodup := h.1.imp Nat.ne_of_lt

theorem Asc.insert {logN v c} (h : Asc logN v) (hc : c ∉ v) (hN : c < 2 ^ logN) :
    Asc logN (v.orderedInsert (· ≤ ·) c) := by
  constructor
  · have h1 : (v.orderedInsert (· ≤ ·) c).Pairwise (· ≤ ·) :=
      List.Pairwise.orderedInsert c v (h.1.imp Nat.le_of_lt)
    have h2 : (v.orderedInsert (· ≤ ·) c).Nodup :=
      (List.perm_orderedInsert _ c v).nodup_iff.2 (List.nodup_cons.2 ⟨hc, h.nodup⟩)
    exact (h1.and h2).imp fun h => lt_of_le_of_ne h.1 h.2
  · intro x hx
    rcases (List.mem_orderedInsert _).1 hx with rfl | hx
    exacts [hN, h.2 x hx]

theorem Asc.eq_of_subset {logN u v} (hu : Asc logN u) (hv : Asc logN v) (h : v ⊆ u)
    (hl : u.length = v.length) : u = v :=
  (((List.subperm_of_subset hv.nodup h).perm_of_length_le hl.le).eq_of_pairwise
    (fun _ _ _ _ h1 h2 => absurd h1 (Nat.lt_asymm h2)) hv.1 hu.1).symm

theorem fresh_eq (logN v) :
    fresh logN v = tries (fun w => if low logN w ∉ v then some (low logN w) else none) cap := by
  simp only [fresh, ite_not]

theorem once_fresh_none {logN v} (hb : logN ≤ 64) (h : Asc logN v) :
    once (fun w => if low logN w ∉ v then some (low logN w) else none) none =
      (v.length : ℝ≥0∞) / 2 ^ logN := by
  rw [once_filter_none hb (· ∉ v), ← List.toFinset_card_of_nodup h.nodup]
  congr 3
  ext x
  simpa using h.2 x

theorem fresh_some {logN v} (hb : logN ≤ 64) (h : Asc logN v) (c : ℕ) :
    (fresh logN v).dist (some c) =
      if c ∉ v ∧ c < 2 ^ logN then freshMass logN v.length else 0 := by
  rw [fresh_eq, tries_some, once_fresh_none hb h, once_filter_some hb (· ∉ v)]
  split
  · rfl
  · simp

theorem dist_positionsFrom_succ (logN l v) :
    (positionsFrom logN (l + 1) v).dist = (fresh logN v).dist.bind fun o => match o with
      | none => PMF.pure none
      | some c => (positionsFrom logN l (v.orderedInsert (· ≤ ·) c)).dist := by
  rw [positionsFrom, dist_bind]
  congr 1; funext o
  cases o <;> rfl

open Classical in
theorem positionsFrom_some {logN} (hb : logN ≤ 64) (l) {v} (h : Asc logN v) (u : List ℕ) :
    (positionsFrom logN l v).dist (some u) =
      if Asc logN u ∧ v ⊆ u ∧ u.length = v.length + l then
        l.factorial * ∏ i ∈ Finset.range l, freshMass logN (v.length + i) else 0 := by
  induction l generalizing v with
  | zero =>
    simp only [positionsFrom, dist_pure, pure_apply, Option.some.injEq]
    by_cases e : u = v
    · subst e; simp [h]
    · rw [if_neg e, if_neg]
      exact fun ⟨h1, h2, h3⟩ => e (h1.eq_of_subset h h2 h3)
  | succ l ih =>
    have step : ∀ c, (fresh logN v).dist (some c) *
        (positionsFrom logN l (v.orderedInsert (· ≤ ·) c)).dist (some u) =
        if (Asc logN u ∧ v ⊆ u ∧ u.length = v.length + (l + 1)) ∧ c ∈ u.toFinset \ v.toFinset then
          l.factorial * ∏ i ∈ Finset.range (l + 1), freshMass logN (v.length + i) else 0 := by
      intro c
      rw [fresh_some hb h]
      by_cases hc : c ∉ v ∧ c < 2 ^ logN
      · rw [if_pos hc, ih (h.insert hc.1 hc.2), List.orderedInsert_length]
        have sub : v.orderedInsert (· ≤ ·) c ⊆ u ↔ c ∈ u ∧ v ⊆ u := by
          rw [← List.cons_subset]
          exact ⟨fun s => List.Subset.trans (List.perm_orderedInsert _ c v).symm.subset s,
            fun s => List.Subset.trans (List.perm_orderedInsert _ c v).subset s⟩
        rw [mul_ite, mul_zero]
        refine if_congr ?_ ?_ rfl
        · simp only [sub, Finset.mem_sdiff, List.mem_toFinset, hc.1, Nat.add_assoc, Nat.add_comm 1]
          tauto
        · rw [Finset.prod_range_succ']
          simp only [Nat.add_assoc, Nat.add_comm 1, Nat.add_zero]
          ring
      · rw [if_neg hc, zero_mul, if_neg]
        simp only [Finset.mem_sdiff, List.mem_toFinset]
        exact fun ⟨⟨h1, _⟩, h2, h3⟩ => hc ⟨h3, h1.2 c h2⟩
    rw [dist_positionsFrom_succ, bind_apply,
      tsum_eq_sum (s := (u.toFinset \ v.toFinset).map ⟨some, Option.some_injective _⟩)]
    · rw [Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, step]
      split
      · rename_i g
        rw [Finset.sum_congr rfl (fun c hc => if_pos ⟨g, hc⟩), Finset.sum_const,
          Finset.card_sdiff_of_subset (by intro x; simpa using @g.2.1 x),
          List.toFinset_card_of_nodup g.1.nodup, List.toFinset_card_of_nodup h.nodup, g.2.2,
          Nat.add_sub_cancel_left, Nat.factorial_succ, nsmul_eq_mul]
        push_cast; ring
      · rename_i g; simp [g]
    · rintro (_ | c) hc
      · simp
      · rw [step, if_neg]
        exact fun g => hc (Finset.mem_map.2 ⟨c, g.2, rfl⟩)

/-- The mass that `positions logN l` puts on each `l`-subset. -/
noncomputable def setMass (logN l : ℕ) : ℝ≥0∞ :=
  l.factorial * ∏ i ∈ Finset.range l, freshMass logN i

open Classical in
/-- Every ascending list of `l` positions has the same mass, and no other list occurs. -/
theorem positions_some {logN} (hb : logN ≤ 64) (l) (u : List ℕ) :
    (positions logN l).dist (some u) =
      if Asc logN u ∧ u.length = l then setMass logN l else 0 := by
  rw [positions, positionsFrom_some hb l (v := []) ⟨.nil, by simp⟩]
  simp [setMass]

theorem asc_sort {logN} {S : Finset ℕ} (h : S ⊆ Finset.range (2 ^ logN)) :
    Asc logN (S.sort (· ≤ ·)) :=
  ⟨((S.pairwise_sort _).and (S.sort_nodup _)).imp fun h => lt_of_le_of_ne h.1 h.2,
    fun x hx => by simpa using h (by simpa using hx)⟩

theorem positions_sort {logN} (hb : logN ≤ 64) {l} {S : Finset ℕ}
    (h : S ⊆ Finset.range (2 ^ logN)) (hl : S.card = l) :
    (positions logN l).dist (some (S.sort (· ≤ ·))) = setMass logN l := by
  rw [positions_some hb, if_pos ⟨asc_sort h, by simpa using hl⟩]

/-- A set as the output that lists it. -/
def sortEmb : Finset ℕ ↪ Option (List ℕ) :=
  ⟨fun S => some (S.sort (· ≤ ·)), fun S T h => by
    have := congrArg List.toFinset (Option.some.inj h); simpa using this⟩

theorem setMass_le {logN} (hb : logN ≤ 64) (l : ℕ) :
    setMass logN l ≤ (((2 ^ logN).choose l : ℕ) : ℝ≥0∞)⁻¹ := by
  have := mass_le_inv_card (positions logN l).dist
    (((Finset.range (2 ^ logN)).powersetCard l).map sortEmb) (setMass logN l) (by
      simp only [Finset.mem_map, Finset.mem_powersetCard]
      rintro _ ⟨S, hS, rfl⟩
      exact positions_sort hb hS.1 hS.2)
  simpa using this

theorem positions_some_le {logN} (hb : logN ≤ 64) (l) (u : List ℕ) :
    (positions logN l).dist (some u) ≤ (((2 ^ logN).choose l : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [positions_some hb]; split
  · exact setMass_le hb l
  · simp

/-- On any stream, if the prefix `v` is ascending and in range, so is an output, and it has `l` more entries. -/
theorem run_positionsFrom {logN l v u s} (h : Asc logN v)
    (hu : ((positionsFrom logN l v).run s).1 = some u) :
    Asc logN u ∧ u.length = v.length + l := by
  have tr : ∀ (f : Word → Option ℕ) t s c, ((tries f t).run s).1 = some c → ∃ w, f w = some c := by
    intro f t
    induction t with
    | zero => intro s c h; cases h
    | succ t ih =>
      intro s c h
      simp only [tries, run] at h
      cases e : f (s 0) with
      | none => rw [e] at h; exact ih _ _ h
      | some a => rw [e] at h; exact ⟨_, e.trans h⟩
  induction l generalizing v s with
  | zero => cases hu; exact ⟨h, rfl⟩
  | succ l ih =>
    rw [positionsFrom, run_bind] at hu
    cases e : ((fresh logN v).run s).1 with
    | none => rw [e] at hu; cases hu
    | some c =>
      rw [e] at hu
      obtain ⟨w, hw⟩ := tr _ _ _ _ e
      split at hw
      · cases hw
      · cases hw
        have := ih (h.insert ‹_› (Nat.mod_lt _ (by positivity))) hu
        rwa [List.orderedInsert_length, Nat.add_assoc, Nat.add_comm 1] at this

theorem run_positions {logN l u s} (hu : ((positions logN l).run s).1 = some u) :
    Asc logN u ∧ u.length = l := by
  simpa using run_positionsFrom (v := []) ⟨.nil, by simp⟩ hu

theorem run_queries {g logN l u s} (hu : ((queries g logN l).run s).1 = some u) :
    low g (s 0) = 0 ∧ Asc logN u ∧ u.length = l := by
  simp only [queries, run] at hu
  split at hu
  · exact ⟨‹_›, run_positions hu⟩
  · cases hu

/-! ## Grinding and positions together -/

theorem queries_some {g logN} (hg : g ≤ 64) (l) (u : List ℕ) :
    (queries g logN l).dist (some u) = ((2 : ℝ≥0∞) ^ g)⁻¹ * (positions logN l).dist (some u) := by
  have : (queries g logN l).dist = ((uniformOfFintype Word).map (low g)).bind fun x =>
      if x = 0 then (positions logN l).dist else PMF.pure none := by
    rw [queries, dist, bind_map]
    congr 1; funext w
    simp only [Function.comp]
    split <;> rfl
  rw [this, bind_apply, tsum_eq_single 0]
  · rw [map_low_apply hg, if_pos (by positivity), if_pos rfl]
  · intro x hx; rw [if_neg hx, pure_apply_of_ne _ _ (Option.some_ne_none u), mul_zero]

theorem queries_some_le {g logN} (hg : g ≤ 64) (hb : logN ≤ 64) (l) (u : List ℕ) :
    (queries g logN l).dist (some u) ≤
      ((2 : ℝ≥0∞) ^ g)⁻¹ * (((2 ^ logN).choose l : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [queries_some hg]; gcongr; exact positions_some_le hb l u

end Sylvanite.Sampler
