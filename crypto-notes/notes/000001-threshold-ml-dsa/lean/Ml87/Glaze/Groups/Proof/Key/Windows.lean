import Ml87.Glaze.Groups.Statement.Hidden
/-! # Windows and counts of copies -/
noncomputable section
namespace Glaze.Game.Joined.Groups
open Classical Finset
variable {ρ : Row} {M : Type} [AddCommMonoid M]

/-- The place of a member in its set. -/
def rank (Z : Finset (Party ρ)) (i : Party ρ) : ℕ := #{j ∈ Z | j < i}
theorem rank_lt {Z : Finset (Party ρ)} {i} (h : i ∈ Z) : rank Z i < #Z :=
  card_lt_card (filter_ssubset.2 ⟨i, h, lt_irrefl i⟩)
theorem rank_mono {Z : Finset (Party ρ)} {i j} (h : i ∈ Z) (l : i < j) : rank Z i < rank Z j :=
  card_lt_card ⟨fun _ hk => mem_filter.2 ⟨(mem_filter.1 hk).1, (mem_filter.1 hk).2.trans l⟩,
    fun s => lt_irrefl i (mem_filter.1 (s (mem_filter.2 ⟨h, l⟩))).2⟩
theorem rank_inj (Z : Finset (Party ρ)) : Set.InjOn (rank Z) Z := fun i hi j hj e => by
  rcases lt_trichotomy i j with l | l | l
  exacts [absurd e (rank_mono hi l).ne, l, absurd e (rank_mono hj l).ne']
theorem rank_image (Z : Finset (Party ρ)) : Z.image (rank Z) = range #Z :=
  eq_of_subset_of_card_le (fun r hr => by obtain ⟨i, hi, rfl⟩ := mem_image.1 hr; exact mem_range.2 (rank_lt hi))
    (by rw [card_range, card_image_of_injOn (rank_inj Z)])
theorem card_rank (Z : Finset (Party ρ)) (P : ℕ → Prop) [DecidablePred P] : #{i ∈ Z | P (rank Z i)} = #{r ∈ range #Z | P r} := by
  rw [← rank_image, filter_image, card_image_of_injOn ((rank_inj Z).mono (by simp +contextual [Set.subset_def]))]

/-- The place `r` lies in window `w`. -/
abbrev Covers (z h w r : ℕ) : Prop := (r + z - w * z.gcd h) % z < h
abbrev count (z h : ℕ) : ℕ := if z ≤ h then 1 else z / z.gcd h
theorem places : ∀ h ∈ Icc 2 5, ∀ z ∈ Icc 1 9, (∀ w < count z h, #{r ∈ range z | Covers z h w r} = min z h ∧
    ∀ w' < count z h, (∀ r < z, Covers z h w r ↔ Covers z h w' r) → w = w') ∧
    ∀ r < z, #{w ∈ range (count z h) | Covers z h w r} = if z ≤ h then 1 else h / z.gcd h := by decide +kernel
theorem mem_window {x : Copy ρ} {i} : i ∈ x.window ↔ i ∈ x.set ∧ Covers #x.set ρ.h x.1.2 (rank x.set i) := mem_filter
theorem window_subset (x : Copy ρ) : x.window ⊆ x.set := filter_subset ..
theorem windows_le {z : ℕ} (h : z ≤ ρ.m) : ρ.windows z ≤ ρ.m := by
  unfold Row.windows; split
  exacts [Nat.succ_pos _, (Nat.div_le_self ..).trans h]
/-- A sum over copies, set by set and window by window. -/
theorem sum_copy (f : Finset (Party ρ) → ℕ → M) :
    ∑ x : Copy ρ, f x.set x.1.2 = ∑ Z with Z.Nonempty ∧ #Z ≤ ρ.m, ∑ w ∈ range (ρ.windows #Z), f Z w := by
  rw [sum_sigma', ← sum_subtype (p := fun x : Finset (Party ρ) × Fin ρ.m => x.1.Nonempty ∧ #x.1 ≤ ρ.m ∧ x.2.val < ρ.windows #x.1)
    {x | x.1.Nonempty ∧ #x.1 ≤ ρ.m ∧ x.2.val < ρ.windows #x.1} (fun x => by simp) fun x => f x.1 x.2]
  refine sum_bij (fun x _ => ⟨x.1, x.2⟩) (fun x hx => by simpa [and_assoc] using hx) (fun x _ y _ e => ?_) (fun y hy => ?_) fun _ _ => rfl
  · obtain ⟨a, b⟩ := Sigma.mk.inj_iff.1 e
    exact Prod.ext a (Fin.ext (eq_of_heq b))
  · simp only [mem_sigma, mem_filter, mem_univ, true_and, mem_range] at hy
    exact ⟨(y.1, ⟨y.2, hy.2.trans_le (windows_le hy.1.2)⟩), by simpa [and_assoc] using hy, rfl⟩
/-- A sum over the sets inside `X`, by their sizes. -/
theorem sum_sizes (X : Finset (Party ρ)) (g : ℕ → M) :
    ∑ Z with (Z.Nonempty ∧ #Z ≤ ρ.m) ∧ Z ⊆ X, g #Z = ∑ z ∈ Icc 1 ρ.m, (#X).choose z • g z := by
  rw [← sum_fiberwise_of_maps_to (t := Icc 1 ρ.m) (g := card) fun Z hZ => by
    simp only [mem_filter, mem_univ, true_and] at hZ; exact mem_Icc.2 ⟨hZ.1.1.card_pos, hZ.1.2⟩]
  refine sum_congr rfl fun z hz => ?_
  rw [sum_congr rfl (g := fun _ => g z) fun Z hZ => by rw [(mem_filter.1 hZ).2], sum_const, ← card_powersetCard]
  refine congrArg (#· • _) (ext fun Z => ?_)
  simp only [mem_filter, mem_univ, true_and, mem_powersetCard, ← card_pos]
  have := mem_Icc.1 hz
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨⟨by omega, by omega⟩, h.1⟩, h.2⟩⟩
theorem card_outside (h : 1 ≤ ρ.T ∧ ρ.T ≤ ρ.N) (U : PieceSet ρ) : #U.1ᶜ = ρ.m := by
  rw [card_compl, U.2, Fintype.card_fin, Row.m]; omega
/-- A sum over the copies of sets inside `X`, by their sizes. -/
theorem sum_inside (X : Finset (Party ρ)) (g : ℕ → M) :
    ∑ x : Copy ρ with x.set ⊆ X, g #x.set = ∑ z ∈ Icc 1 ρ.m, ((#X).choose z * ρ.windows z) • g z := by
  rw [sum_filter, sum_copy fun Z _ => if Z ⊆ X then g #Z else 0]
  simp only [mul_smul, ← sum_sizes X fun z => ρ.windows z • g z, ← filter_filter, sum_filter (s := filter ..) (· ⊆ X), sum_const, card_range, smul_ite, smul_zero]
theorem sum_inner (h : 1 ≤ ρ.T ∧ ρ.T ≤ ρ.N) (U : PieceSet ρ) (g : ℕ → M) :
    ∑ x : Inner U, g #x.1.set = ∑ z ∈ Icc 1 ρ.m, (ρ.m.choose z * ρ.windows z) • g z := by
  rw [← sum_subtype (p := fun x : Copy ρ => Disjoint x.set U.1) {x | x.set ⊆ U.1ᶜ} (fun x => by simp [subset_compl_iff_disjoint_right]) fun x => g #x.set,
    sum_inside, card_outside h]
theorem card_copy : Fintype.card (Copy ρ) = ∑ z ∈ Icc 1 ρ.m, ρ.N.choose z * ρ.windows z := by
  simpa using sum_inside (ρ := ρ) univ fun _ => (1 : ℕ)

variable (c : ρ.Class)
include c
theorem h_mem : ρ.h ∈ Icc 2 5 := mem_Icc.2 ⟨c.sizes.2.2.2.1, c.sizes.2.2.2.2.1.trans (min_le_left ..)⟩
theorem size_mem {Z : Finset (Party ρ)} (ne : Z.Nonempty) (le : #Z ≤ ρ.m) : #Z ∈ Icc 1 9 := mem_Icc.2 ⟨ne.card_pos, le.trans c.sizes.2.2.2.2.2⟩
/-- Each member of a set lies in `κ_z` of its windows. -/
theorem card_covers {Z : Finset (Party ρ)} (le : #Z ≤ ρ.m) {i} (hi : i ∈ Z) :
    #{w ∈ range (ρ.windows #Z) | Covers #Z ρ.h w (rank Z i)} = ρ.fold #Z :=
  (places _ (h_mem c) _ (size_mem c ⟨i, hi⟩ le)).2 _ (rank_lt hi)
/-- A sum over the copies that a party holds, set by set. -/
theorem sum_held (i : Party ρ) (f : Finset (Party ρ) → M) :
    ∑ x : Copy ρ with i ∈ x.window, f x.set = ∑ Z with i ∈ Z ∧ #Z ≤ ρ.m, ρ.fold #Z • f Z := by
  simp only [mem_window]
  rw [sum_filter, sum_copy fun Z w => if i ∈ Z ∧ Covers #Z ρ.h w (rank Z i) then f Z else 0, sum_filter, sum_filter]
  refine sum_congr rfl fun Z _ => ?_
  by_cases a : i ∈ Z ∧ #Z ≤ ρ.m
  · rw [if_pos ⟨⟨i, a.1⟩, a.2⟩, if_pos a, ← card_covers c a.2 a.1, ← sum_filter, sum_const]
    simp only [a.1, true_and]
  · rw [if_neg a]
    split_ifs with b
    · exact sum_eq_zero fun w _ => if_neg fun e => a ⟨e.1, b.2⟩
    · rfl
omit c

theorem windows : Windows := fun ρ c => by
  refine ⟨fun x => ?_, fun x y e e' => ?_, fun Z le i hi => ?_, fun U => ?_⟩
  · exact (card_rank x.set _).trans ((places _ (h_mem c) _ (size_mem c x.2.1 x.2.2.1)).1 _ x.2.2.2).1
  · refine Subtype.ext (Prod.ext e (Fin.ext (((places _ (h_mem c) _ (size_mem c x.2.1 x.2.2.1)).1 _ x.2.2.2).2 _ (show _ < ρ.windows #x.set from e ▸ y.2.2.2) fun r hr => ?_)))
    obtain ⟨i, hi, rfl⟩ := mem_image.1 ((rank_image x.set).symm ▸ mem_range.2 hr)
    have := mem_window.symm.trans ((e' ▸ Iff.rfl : i ∈ x.window ↔ i ∈ y.window).trans mem_window)
    rwa [← e, and_congr_right_iff, forall_prop_of_true hi] at this
  · have := sum_held c i fun Y => if Y = Z then 1 else 0
    rw [← sum_filter, filter_filter, sum_const, smul_eq_mul, mul_one] at this
    simp only [and_comm (a := _ = Z), this, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq', if_pos (by simp [hi, le])]
  · simpa [Row.inner] using sum_inner ⟨c.sizes.1, c.sizes.2.1⟩ U fun _ => (1 : ℕ)

end Glaze.Game.Joined.Groups
