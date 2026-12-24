import MoulinMajority.Model.Field
noncomputable section
namespace MoulinMajority.Judge
open Classical Finset
variable {K : Type} [Field K]

abbrev Row (K : Type) := ℕ → K
def solveStep (k : ℕ) (st : List (Row K) × List (ℕ × Row K)) : List (Row K) × List (ℕ × Row K) :=
  match st.1.find? (fun row => row k ≠ 0) with
  | none => st
  | some row0 =>
    let row := (row0 k)⁻¹ • row0
    (st.1.map fun x => x - x k • row, st.2.map (fun d => (d.1, d.2 - d.2 k • row)) ++ [(k, row)])
def solveRun (N : ℕ) (rows : List (Row K)) : List (Row K) × List (ℕ × Row K) :=
  (List.range N).foldl (fun st k => solveStep k st) (rows, [])
def solve (N : ℕ) (rows : List (Row K)) : Option (ℕ → K) :=
  let st := solveRun N rows
  if ∃ row ∈ st.1, ∃ c ∈ range (N + 1), row c ≠ 0 then none
  else some fun k => ((st.2.find? fun d => d.1 = k).map fun d => d.2 N).getD 0
def Solves (N : ℕ) (z : ℕ → K) (row : Row K) : Prop := ∑ c ∈ range N, row c * z c = row N

theorem solves_sub {N : ℕ} {z : ℕ → K} {r r' : Row K} (a : K) (h : Solves N z r) (h' : Solves N z r') :
    Solves N z (r - a • r') := by
  unfold Solves at *
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, h, h']
theorem solves_add {N : ℕ} {z : ℕ → K} {r r' : Row K} (a : K) (h : Solves N z r) (h' : Solves N z r') :
    Solves N z (r + a • r') := by
  unfold Solves at *
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, h, h']
theorem solves_smul {N : ℕ} {z : ℕ → K} {r : Row K} (a : K) (h : Solves N z r) : Solves N z (a • r) := by
  unfold Solves at *
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, h]

structure Inv (N k : ℕ) (rows0 : List (Row K)) (st : List (Row K) × List (ℕ × Row K)) : Prop where
  same : ∀ z, (∀ r ∈ rows0, Solves N z r) ↔ (∀ r ∈ st.1, Solves N z r) ∧ ∀ d ∈ st.2, Solves N z d.2
  clear : ∀ r ∈ st.1, ∀ c < k, r c = 0
  below : ∀ d ∈ st.2, d.1 < k
  keys : (st.2.map Prod.fst).Nodup
  one : ∀ d ∈ st.2, d.2 d.1 = 1
  zero : ∀ d ∈ st.2, ∀ d' ∈ st.2, d.1 ≠ d'.1 → d.2 d'.1 = 0

theorem inv_step {N k : ℕ} {rows0 : List (Row K)} {st : List (Row K) × List (ℕ × Row K)} (h : Inv N k rows0 st) :
    Inv N (k + 1) rows0 (solveStep k st) := by
  unfold solveStep
  split
  · next hnone =>
    refine ⟨h.same, fun r hr c hc => ?_, fun d hd => (h.below d hd).trans (Nat.lt_succ_self k), h.keys, h.one, h.zero⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | rfl
    · exact h.clear r hr c hc
    · simpa using List.find?_eq_none.1 hnone r hr
  · next row0 hsome =>
    have hmem := List.mem_of_find?_eq_some hsome
    have hk : row0 k ≠ 0 := by simpa using List.find?_some hsome
    have hrk : ((row0 k)⁻¹ • row0) k = 1 := by simp [inv_mul_cancel₀ hk]
    have hrc : ∀ c < k, ((row0 k)⁻¹ • row0) c = 0 := fun c hc => by simp [h.clear row0 hmem c hc]
    refine ⟨fun z => (h.same z).trans ?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor
      · rintro ⟨hr, hd⟩
        have hrow := solves_smul (row0 k)⁻¹ (hr row0 hmem)
        refine ⟨fun r' hr' => ?_, fun d hd' => ?_⟩
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr'
          exact solves_sub _ (hr x hx) hrow
        · rcases List.mem_append.1 hd' with hd' | hd'
          · obtain ⟨d0, hd0, rfl⟩ := List.mem_map.1 hd'
            exact solves_sub _ (hd d0 hd0) hrow
          · rw [List.mem_singleton.1 hd']; exact hrow
      · rintro ⟨hr, hd⟩
        have hrow : Solves N z ((row0 k)⁻¹ • row0) := hd (k, (row0 k)⁻¹ • row0) (by simp)
        refine ⟨fun x hx => ?_, fun d0 hd0 => ?_⟩
        · have := solves_add (x k) (hr _ (List.mem_map.2 ⟨x, hx, rfl⟩)) hrow
          rwa [sub_add_cancel] at this
        · have := solves_add (d0.2 k) (hd (d0.1, d0.2 - d0.2 k • ((row0 k)⁻¹ • row0))
            (List.mem_append_left _ (List.mem_map.2 ⟨d0, hd0, rfl⟩))) hrow
          rwa [sub_add_cancel] at this
    · intro r hr c hc
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
      rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | rfl
      · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hrc ⊢
        rw [h.clear x hx c hc, hrc c hc, mul_zero, sub_zero]
      · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hrk ⊢
        rw [hrk, mul_one, sub_self]
    · intro d hd
      rcases List.mem_append.1 hd with hd | hd
      · obtain ⟨d0, hd0, rfl⟩ := List.mem_map.1 hd; exact (h.below d0 hd0).trans (Nat.lt_succ_self k)
      · rw [List.mem_singleton.1 hd]; exact Nat.lt_succ_self k
    · rw [List.map_append, List.map_map]
      refine List.nodup_append.2 ⟨h.keys, List.nodup_singleton _, fun a ha b hb => ?_⟩
      obtain ⟨d0, hd0, rfl⟩ := List.mem_map.1 ha
      rw [List.mem_singleton.1 hb]
      exact (h.below d0 hd0).ne
    · intro d hd
      rcases List.mem_append.1 hd with hd | hd
      · obtain ⟨d0, hd0, rfl⟩ := List.mem_map.1 hd
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hrc ⊢
        rw [h.one d0 hd0, hrc _ (h.below d0 hd0), mul_zero, sub_zero]
      · rw [List.mem_singleton.1 hd]; exact hrk
    · intro d hd d' hd' hne
      rcases List.mem_append.1 hd with hd | hd <;> rcases List.mem_append.1 hd' with hd' | hd'
      · obtain ⟨d0, hd0, rfl⟩ := List.mem_map.1 hd
        obtain ⟨d1, hd1, rfl⟩ := List.mem_map.1 hd'
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hrc hne ⊢
        rw [h.zero d0 hd0 d1 hd1 hne, hrc _ (h.below d1 hd1), mul_zero, sub_zero]
      · obtain ⟨d0, hd0, rfl⟩ := List.mem_map.1 hd
        rw [List.mem_singleton.1 hd']
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hrk ⊢
        rw [hrk, mul_one, sub_self]
      · obtain ⟨d1, hd1, rfl⟩ := List.mem_map.1 hd'
        rw [List.mem_singleton.1 hd]
        exact hrc _ (h.below d1 hd1)
      · rw [List.mem_singleton.1 hd, List.mem_singleton.1 hd'] at hne; exact absurd rfl hne
theorem solveRun_succ (k : ℕ) (rows : List (Row K)) : solveRun (k + 1) rows = solveStep k (solveRun k rows) := by
  simp [solveRun, List.range_succ, List.foldl_append]
theorem inv_run (N : ℕ) (rows : List (Row K)) : ∀ k, Inv N k rows (solveRun k rows)
  | 0 => ⟨fun _ => by simp [solveRun], fun _ _ _ hc => absurd hc (Nat.not_lt_zero _), by simp [solveRun],
      by simp [solveRun], by simp [solveRun], by simp [solveRun]⟩
  | k + 1 => by rw [solveRun_succ]; exact inv_step (inv_run N rows k)
theorem solve_sound {N : ℕ} {rows : List (Row K)} {z : ℕ → K} (h : solve N rows = some z) :
    ∀ row ∈ rows, Solves N z row := by
  have hI := inv_run N rows N
  unfold solve at h
  dsimp only at h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h
  simp only [not_exists, not_and, ne_eq, not_not] at hc
  refine (hI.same _).2 ⟨fun r hr => ?_, fun d hd => ?_⟩
  · unfold Solves
    rw [hc r hr N (mem_range.2 (Nat.lt_succ_self N))]
    exact sum_eq_zero fun c hc' => by rw [hI.clear r hr c (mem_range.1 hc'), zero_mul]
  · have hval : ∀ d' ∈ (solveRun N rows).2,
        ((((solveRun N rows).2.find? fun e => decide (e.1 = d'.1)).map fun e => e.2 N).getD 0) = d'.2 N := by
      intro d' hd'
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun e : ℕ × Row K => decide (e.1 = d'.1))).2 ⟨d', hd', by simp⟩)
      have he1 : e.1 = d'.1 := by have := List.find?_some he; simpa using this
      rw [he, List.inj_on_of_nodup_map hI.keys (List.mem_of_find?_eq_some he) hd' he1]; rfl
    unfold Solves
    have hterm : ∀ c, d.2 c * ((((solveRun N rows).2.find? fun e => decide (e.1 = c)).map fun e => e.2 N).getD 0) =
        if d.1 = c then d.2 N else 0 := fun c => by
      split_ifs with hdc
      · subst hdc; rw [hval d hd, hI.one d hd, one_mul]
      · cases he : ((solveRun N rows).2.find? fun e => decide (e.1 = c)) with
        | none => simp
        | some e =>
          have he1 : e.1 = c := by have := List.find?_some he; simpa using this
          have := hI.zero d hd e (List.mem_of_find?_eq_some he) (by rw [he1]; exact hdc)
          rw [he1] at this
          simp [this]
    simp only [hterm, sum_ite_eq, mem_range, if_pos (hI.below d hd)]
theorem solve_complete {N : ℕ} {rows : List (Row K)} (h : ∃ z, ∀ row ∈ rows, Solves N z row) :
    (solve N rows).isSome := by
  obtain ⟨z, hz⟩ := h
  have hI := inv_run N rows N
  have hs := ((hI.same z).1 hz).1
  unfold solve
  dsimp only
  rw [if_neg]
  · rfl
  · simp only [not_exists, not_and, ne_eq, not_not]
    intro r hr c hc
    rcases Nat.lt_succ_iff_lt_or_eq.1 (mem_range.1 hc) with hc | rfl
    · exact hI.clear r hr c hc
    · have := hs r hr
      unfold Solves at this
      rw [← this]
      exact sum_eq_zero fun c hc' => by rw [hI.clear r hr c (mem_range.1 hc'), zero_mul]
end MoulinMajority.Judge
