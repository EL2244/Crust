import Sylvanite.Proof.Math.Merkle
/-! The number of siblings in an opening: its exact value, maximum and mean. -/
open Finset
namespace Sylvanite.Merkle
variable {D : Type}

/-- The number of siblings sent for the positions `pos`. -/
def nsib (logN : ℕ) (pos : List ℕ) : ℕ := (openFrom logN (pos.map (2 ^ logN + ·))).length

theorem length_siblings_eq (logN : ℕ) (t : ℕ → D) (pos : List ℕ) :
    (siblings logN t pos).length = nsib logN pos := by simp [siblings, nsib]

/-- The number of distinct ancestors `j` levels up. -/
def anc (j : ℕ) (S : Finset ℕ) : ℕ := #(S.image (· / 2 ^ j))

theorem length_openLevel_add (cur : List ℕ) :
    (openLevel cur).1.length + cur.length = 2 * (openLevel cur).2.length := by
  fun_induction openLevel cur <;> simp_all <;> omega

theorem toFinset_openLevel (cur : List ℕ) :
    (openLevel cur).2.toFinset = cur.toFinset.image (· / 2) := by
  ext k; simp [mem_openLevel_snd, eq_comm]

theorem length_openFrom_add (k : ℕ) {cur : List ℕ} (h : cur.Pairwise (· < ·)) :
    (openFrom k cur).length + cur.length
      = ∑ j ∈ range k, anc (j + 1) cur.toFinset + anc k cur.toFinset := by
  induction k generalizing cur with
  | zero => simp [openFrom, anc, List.toFinset_card_of_nodup (h.imp Nat.ne_of_lt)]
  | succ k ih =>
    have h' := openLevel_sorted h
    have e (j : ℕ) : anc j (openLevel cur).2.toFinset = anc (j + 1) cur.toFinset := by
      rw [anc, anc, toFinset_openLevel, image_image]
      congr 2; funext x; simp [Nat.div_div_eq_div_mul, pow_succ']
    have a := ih h'
    have b := length_openLevel_add cur
    have c : (openLevel cur).2.length = anc 1 cur.toFinset := by
      rw [← e, anc]; simp [List.toFinset_card_of_nodup (h'.imp Nat.ne_of_lt)]
    simp only [e] at a
    rw [openFrom, List.length_append, sum_range_succ', Nat.zero_add]
    omega

theorem anc_shift {k j : ℕ} (hj : j ≤ k) (pos : List ℕ) :
    anc j (pos.map (2 ^ k + ·)).toFinset = anc j pos.toFinset := by
  have e : (pos.map (2 ^ k + ·)).toFinset.image (· / 2 ^ j)
      = (pos.toFinset.image (· / 2 ^ j)).image (2 ^ (k - j) + ·) := by
    have (x : ℕ) : (2 ^ k + x) / 2 ^ j = 2 ^ (k - j) + x / 2 ^ j := by
      conv_lhs => rw [← Nat.sub_add_cancel hj, pow_add, mul_comm]
      exact Nat.mul_add_div (by positivity) ..
    ext y; simp [this]
  rw [anc, e, card_image_of_injective _ (add_right_injective _), anc]

theorem nsib_add (k : ℕ) {pos : List ℕ} (h : pos.Pairwise (· < ·)) :
    nsib k pos + pos.length = ∑ j ∈ range k, anc (j + 1) pos.toFinset + anc k pos.toFinset := by
  have := length_openFrom_add k (cur := pos.map (2 ^ k + ·))
    (List.pairwise_map.2 (h.imp fun h => by omega))
  rw [List.length_map, anc_shift le_rfl, sum_congr rfl fun j hj =>
    anc_shift (Nat.succ_le_of_lt (mem_range.1 hj)) pos] at this
  exact this

theorem image_subset {k j : ℕ} (hj : j ≤ k) {S : Finset ℕ} (hS : S ⊆ range (2 ^ k)) :
    S.image (· / 2 ^ j) ⊆ range (2 ^ (k - j)) := fun y hy => by
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
  rw [mem_range, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hj]
  exact mem_range.1 (hS hx)

theorem anc_le {k j : ℕ} (hj : j ≤ k) {S : Finset ℕ} (hS : S ⊆ range (2 ^ k)) :
    anc j S ≤ min #S (2 ^ (k - j)) :=
  le_min card_image_le ((card_le_card (image_subset hj hS)).trans_eq (card_range _))

/-- The most siblings that `l` positions below `2 ^ k` can need. -/
def sibMax (k l : ℕ) : ℕ := ∑ j ∈ range k, min l (2 ^ (k - (j + 1))) + 1 - l

theorem nsib_le {k : ℕ} {pos : List ℕ} (h : pos.Pairwise (· < ·)) (hb : ∀ x ∈ pos, x < 2 ^ k) :
    nsib k pos ≤ sibMax k pos.length := by
  have hS : pos.toFinset ⊆ range (2 ^ k) := fun x hx => mem_range.2 (hb x (by simpa using hx))
  have hc := List.toFinset_card_of_nodup (h.imp Nat.ne_of_lt)
  have a := nsib_add k h
  have b : ∑ j ∈ range k, anc (j + 1) pos.toFinset
      ≤ ∑ j ∈ range k, min pos.length (2 ^ (k - (j + 1))) :=
    sum_le_sum fun j hj => hc ▸ anc_le (mem_range.1 hj) hS
  have c := (anc_le le_rfl hS).trans (min_le_right _ _)
  rw [Nat.sub_self, pow_zero] at c
  unfold sibMax; omega

/-- `n` is the largest number of siblings for `l` ascending positions below `2 ^ k`. -/
def IsSibMax (k l n : ℕ) : Prop :=
  IsGreatest {n | ∃ pos : List ℕ, pos.length = l ∧ pos.Pairwise (· < ·) ∧ (∀ x ∈ pos, x < 2 ^ k) ∧
    nsib k pos = n} n

theorem isSibMax_of {k l : ℕ} (pos : List ℕ) (h : pos.length = l ∧ pos.Pairwise (· < ·) ∧
    (∀ x ∈ pos, x < 2 ^ k) ∧ nsib k pos = sibMax k l) : IsSibMax k l (sibMax k l) :=
  ⟨⟨pos, h⟩, by rintro _ ⟨p, rfl, h1, h2, rfl⟩; exact nsib_le h1 h2⟩

theorem card_block {k j b : ℕ} (hj : j ≤ k) (hb : b < 2 ^ (k - j)) :
    #((range (2 ^ k)).filter fun x => ¬ x / 2 ^ j = b) = 2 ^ k - 2 ^ j := by
  have e : (range (2 ^ k)).filter (fun x => x / 2 ^ j = b) = Ico (b * 2 ^ j) (b * 2 ^ j + 2 ^ j) := by
    have : (b + 1) * 2 ^ j ≤ 2 ^ k := by
      conv_rhs => rw [← Nat.sub_add_cancel hj, pow_add]
      gcongr; omega
    ext x
    rw [mem_filter, mem_range, mem_Ico, Nat.div_eq_iff (by positivity)]
    have : 0 < 2 ^ j := by positivity
    rw [add_mul] at *
    omega
  have := card_filter_add_card_filter_not (s := range (2 ^ k)) fun x => x / 2 ^ j = b
  rw [e, Nat.card_Ico, card_range, Nat.add_sub_cancel_left] at this
  exact Nat.eq_sub_of_add_eq' this

theorem sum_anc {k j : ℕ} (hj : j ≤ k) (l : ℕ) :
    ∑ S ∈ powersetCard l (range (2 ^ k)), anc j S
      = 2 ^ (k - j) * ((2 ^ k).choose l - (2 ^ k - 2 ^ j).choose l) := by
  have e (S) (hS : S ∈ powersetCard l (range (2 ^ k))) : anc j S
      = ∑ b ∈ range (2 ^ (k - j)), if b ∈ S.image (· / 2 ^ j) then 1 else 0 := by
    rw [← card_filter, anc, filter_mem_eq_inter,
      inter_eq_right.2 (image_subset hj (mem_powersetCard.1 hS).1)]
  rw [sum_congr rfl e, sum_comm, ← smul_eq_mul]
  conv_rhs => rw [← card_range (2 ^ (k - j)), ← sum_const]
  refine sum_congr rfl fun b hb => ?_
  rw [← card_filter]
  have := card_filter_add_card_filter_not (s := powersetCard l (range (2 ^ k)))
    fun S => b ∈ S.image (· / 2 ^ j)
  have f : (powersetCard l (range (2 ^ k))).filter (fun S => ¬ b ∈ S.image (· / 2 ^ j))
      = powersetCard l ((range (2 ^ k)).filter fun x => ¬ x / 2 ^ j = b) := by
    ext S
    simp only [mem_filter, mem_powersetCard, mem_image, not_exists, not_and, subset_iff]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨fun x hx => ⟨a hx, c x hx⟩, b⟩,
      fun ⟨a, b⟩ => ⟨⟨fun x hx => (a hx).1, b⟩, fun x hx => (a hx).2⟩⟩
  rw [f, card_powersetCard, card_powersetCard, card_block hj (mem_range.1 hb), card_range] at this
  omega

/-- The siblings of all sets of `l` positions below `2 ^ k`, added up. -/
def sibTotal (k l : ℕ) : ℕ :=
  ∑ j ∈ range k, 2 ^ (k - (j + 1)) * ((2 ^ k).fast_choose l - (2 ^ k - 2 ^ (j + 1)).fast_choose l)
    + (2 ^ k).fast_choose l - l * (2 ^ k).fast_choose l

theorem sum_nsib (k : ℕ) {l : ℕ} (hl : 0 < l) :
    ∑ S ∈ powersetCard l (range (2 ^ k)), nsib k (S.sort (· ≤ ·)) = sibTotal k l := by
  have e (S) (hS : S ∈ powersetCard l (range (2 ^ k))) : nsib k (S.sort (· ≤ ·)) + l
      = ∑ j ∈ range k, anc (j + 1) S + anc k S := by
    have := nsib_add k (pos := S.sort (· ≤ ·))
      (((S.pairwise_sort _).and (S.sort_nodup _)).imp fun h => lt_of_le_of_ne h.1 h.2)
    rwa [length_sort, (mem_powersetCard.1 hS).2, sort_toFinset] at this
  have a := sum_congr rfl e
  rw [sum_add_distrib, sum_add_distrib, sum_comm, sum_const, card_powersetCard, card_range,
    sum_anc le_rfl, sum_congr rfl fun j hj => sum_anc (Nat.succ_le_of_lt (mem_range.1 hj)) l,
    Nat.sub_self, Nat.sub_self, Nat.choose_eq_zero_of_lt hl, smul_eq_mul] at a
  simp only [Nat.succ_eq_add_one] at a
  rw [sibTotal, ← Nat.choose_eq_fast_choose, mul_comm l]
  omega

/-! The verifier uses exactly these many siblings. -/

theorem rootLevel_length {node : ℕ → D → D → Id D} {cur next : List (ℕ × D)} {s s' : List D}
    (h : rootLevel node cur s = some (next, s')) :
    s.length = (openLevel (cur.map (·.1))).1.length + s'.length ∧
      next.map (·.1) = (openLevel (cur.map (·.1))).2 := by
  fun_induction rootLevel node cur s generalizing next s' with
  | case1 => cases h; simp [openLevel]
  | case2 => cases h
  | case3 => cases h; simp [openLevel, add_comm]
  | case4 x y r s hc ih =>
    obtain ⟨o, ho, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    have := ih ho
    simp [openLevel, hc, this.2, ← this.1]
  | case5 => cases h
  | case6 x y r hc c s ih =>
    obtain ⟨o, ho, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    have := ih ho
    simp only [List.map_cons] at this
    simp only [List.map_cons, openLevel, if_neg hc, List.length_cons, this.2, this.1, and_true]
    omega

theorem climb_length {node : ℕ → D → D → Id D} {k : ℕ} {cur fin : List (ℕ × D)} {s s' : List D}
    (h : climb node k cur s = some (fin, s')) :
    s.length = (openFrom k (cur.map (·.1))).length + s'.length := by
  induction k generalizing cur s with
  | zero => cases h; simp [openFrom]
  | succ k ih =>
    rcases e : rootLevel node cur s with _ | ⟨next, t⟩
    · simp only [climb, bind, e] at h; cases h
    · simp only [climb, bind, e] at h
      have a := rootLevel_length e
      have b := ih h
      rw [openFrom, List.length_append, ← a.2]; omega

theorem root_length {node : ℕ → D → D → Id D} {k : ℕ} {o : List (ℕ × D)} {s : List D} {r : D}
    (h : root node k o s = some r) : s.length = nsib k (o.map (·.1)) := by
  simp only [root, bind] at h
  split at h
  · rename_i e
    simpa [nsib, Function.comp_def] using climb_length e
  · cases h

end Sylvanite.Merkle
