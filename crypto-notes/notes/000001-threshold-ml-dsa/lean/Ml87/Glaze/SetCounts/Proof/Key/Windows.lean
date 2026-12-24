import Ml87.Glaze.SetCounts.Statement.Key
-- A copy of `Glaze.SetCounts.Proof.Key.Windows` at the constants of ML-DSA-87.
/-! # Windows and counts of copies -/
set_option maxRecDepth 2000
noncomputable section
namespace SetCounts.Keys
open Classical Finset Key
variable {n : ℕ} {κ : Key n} {M : Type} [AddCommMonoid M]

/-- The place of a member in its set. -/
def rank (Z : Finset κ.Party) (i : κ.Party) : ℕ := #{j ∈ Z | j < i}
theorem rank_lt {Z : Finset κ.Party} {i} (h : i ∈ Z) : rank Z i < #Z :=
  card_lt_card (filter_ssubset.2 ⟨i, h, lt_irrefl i⟩)
theorem rank_mono {Z : Finset κ.Party} {i j} (h : i ∈ Z) (l : i < j) : rank Z i < rank Z j :=
  card_lt_card ⟨fun _ hk => mem_filter.2 ⟨(mem_filter.1 hk).1, (mem_filter.1 hk).2.trans l⟩,
    fun s => lt_irrefl i (mem_filter.1 (s (mem_filter.2 ⟨h, l⟩))).2⟩
theorem rank_inj (Z : Finset κ.Party) : Set.InjOn (rank Z) Z := fun i hi j hj e => by
  rcases lt_trichotomy i j with l | l | l
  exacts [absurd e (rank_mono hi l).ne, l, absurd e (rank_mono hj l).ne']
theorem rank_image (Z : Finset κ.Party) : Z.image (rank Z) = range #Z :=
  eq_of_subset_of_card_le (fun r hr => by obtain ⟨i, hi, rfl⟩ := mem_image.1 hr; exact mem_range.2 (rank_lt hi))
    (by rw [card_range, card_image_of_injOn (rank_inj Z)])
theorem card_rank (Z : Finset κ.Party) (P : ℕ → Prop) [DecidablePred P] : #{i ∈ Z | P (rank Z i)} = #{r ∈ range #Z | P r} := by
  rw [← rank_image, filter_image, card_image_of_injOn ((rank_inj Z).mono (by simp +contextual [Set.subset_def]))]

/-- The place `r` lies in window `w`. -/
abbrev Covers (z h w r : ℕ) : Prop := (r + z - w * z.gcd h) % z < h
abbrev howMany (z h : ℕ) : ℕ := if z ≤ h then 1 else z / z.gcd h
theorem places : ∀ h ∈ Icc 2 5, ∀ z ∈ Icc 1 9, (∀ w < howMany z h, #{r ∈ range z | Covers z h w r} = min z h) ∧
    ∀ r < z, #{w ∈ range (howMany z h) | Covers z h w r} = if z ≤ h then 1 else h / z.gcd h := by decide +kernel
theorem mem_window {x : κ.Copy} {i} : i ∈ x.window ↔ i ∈ x.set ∧ Covers #x.set κ.h x.1.2 (rank x.set i) := mem_filter
theorem window_subset (x : κ.Copy) : x.window ⊆ x.set := filter_subset ..
theorem windows_le {z : ℕ} (h : z ≤ κ.top) : κ.windows z ≤ κ.top := by
  unfold Glaze.Game.Joined.Counted.Class.windows; split
  exacts [κ.single, (Nat.div_le_self ..).trans h]
/-- A sum over copies, set by set and window by window. -/
theorem sum_copy (f : Finset κ.Party → ℕ → M) :
    ∑ x : κ.Copy, f x.set x.1.2 = ∑ Z with Z.Nonempty ∧ #Z ≤ κ.top, ∑ w ∈ range (κ.windows #Z), f Z w := by
  rw [sum_sigma', ← sum_subtype (p := fun x : Finset κ.Party × Fin κ.top => x.1.Nonempty ∧ #x.1 ≤ κ.top ∧ x.2.val < κ.windows #x.1)
    {x | x.1.Nonempty ∧ #x.1 ≤ κ.top ∧ x.2.val < κ.windows #x.1} (fun x => by simp) fun x => f x.1 x.2]
  refine sum_bij (fun x _ => ⟨x.1, x.2⟩) (fun x hx => by simpa [and_assoc] using hx) (fun x _ y _ e => ?_) (fun y hy => ?_) fun _ _ => rfl
  · obtain ⟨a, b⟩ := Sigma.mk.inj_iff.1 e
    exact Prod.ext a (Fin.ext (eq_of_heq b))
  · simp only [mem_sigma, mem_filter, mem_univ, true_and, mem_range] at hy
    exact ⟨(y.1, ⟨y.2, hy.2.trans_le (windows_le hy.1.2)⟩), by simpa [and_assoc] using hy, rfl⟩
/-- A sum over the sets inside `X`, by their sizes. -/
theorem sum_sizes (X : Finset κ.Party) (g : ℕ → M) :
    ∑ Z with (Z.Nonempty ∧ #Z ≤ κ.top) ∧ Z ⊆ X, g #Z = ∑ z ∈ Icc 1 κ.top, (#X).choose z • g z := by
  rw [← sum_fiberwise_of_maps_to (t := Icc 1 κ.top) (g := card) fun Z hZ => by
    simp only [mem_filter, mem_univ, true_and] at hZ; exact mem_Icc.2 ⟨hZ.1.1.card_pos, hZ.1.2⟩]
  refine sum_congr rfl fun z hz => ?_
  rw [sum_congr rfl (g := fun _ => g z) fun Z hZ => by rw [(mem_filter.1 hZ).2], sum_const, ← card_powersetCard]
  refine congrArg (#· • _) (ext fun Z => ?_)
  simp only [mem_filter, mem_univ, true_and, mem_powersetCard, ← card_pos]
  have := mem_Icc.1 hz
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨⟨by omega, by omega⟩, h.1⟩, h.2⟩⟩
/-- The premises of all claims on the key. -/
structure Fine (κ : Key n) (U : Finset κ.Party) : Prop where (range : κ.InRange) (card : #U = κ.T - 1)
variable {U : Finset κ.Party}
theorem Fine.outside (c : Fine κ U) : #Uᶜ = κ.m := by
  have := c.range.1; have := c.range.2.1
  rw [card_compl, c.card, Fintype.card_fin, Glaze.Game.Joined.Counted.Class.m]; omega
/-- A sum over the copies of sets inside `X`, by their sizes. -/
theorem sum_inside (X : Finset κ.Party) (g : ℕ → M) :
    ∑ x : κ.Copy with x.set ⊆ X, g #x.set = ∑ z ∈ Icc 1 κ.top, ((#X).choose z * κ.windows z) • g z := by
  rw [sum_filter, sum_copy fun Z _ => if Z ⊆ X then g #Z else 0]
  simp only [mul_smul, ← sum_sizes X fun z => κ.windows z • g z, ← filter_filter, sum_filter (s := filter ..) (· ⊆ X), sum_const, card_range, smul_ite, smul_zero]
theorem sum_inner (c : Fine κ U) (g : ℕ → M) : ∑ x : Inner U, g #x.1.set = ∑ z ∈ Icc 1 κ.top, (κ.m.choose z * κ.windows z) • g z := by
  rw [← sum_subtype (p := fun x : κ.Copy => Disjoint x.set U) {x | x.set ⊆ Uᶜ} (fun x => by simp [subset_compl_iff_disjoint_right]) fun x => g #x.set,
    sum_inside, c.outside]
theorem card_inner (c : Fine κ U) : Fintype.card (Inner U) = κ.inner := by simpa [Key.inner] using sum_inner c fun _ => (1 : ℕ)

variable (c : κ.InRange)
include c
theorem h_mem : κ.h ∈ Icc 2 5 := mem_Icc.2 ⟨c.2.2.1, c.2.2.2.1⟩
theorem top_le : κ.top ≤ κ.m := c.2.2.2.2.1.trans (min_le_left ..)
theorem size_mem {Z : Finset κ.Party} (ne : Z.Nonempty) (le : #Z ≤ κ.top) : #Z ∈ Icc 1 9 := mem_Icc.2 ⟨ne.card_pos, le.trans (c.2.2.2.2.1.trans (min_le_right ..))⟩
theorem steps_gt (x : κ.Copy) (k) : (4 : ℝ) < κ.steps #x.set k := by
  exact_mod_cast c.2.2.2.2.2.2 _ (mem_Icc.2 ⟨x.2.1.card_pos, x.2.2.1⟩) k
/-- Each member of a set lies in `κ_z` of its windows. -/
theorem card_covers {Z : Finset κ.Party} (le : #Z ≤ κ.top) {i} (hi : i ∈ Z) :
    #{w ∈ range (κ.windows #Z) | Covers #Z κ.h w (rank Z i)} = κ.fold #Z :=
  (places _ (h_mem c) _ (size_mem c ⟨i, hi⟩ le)).2 _ (rank_lt hi)
/-- A sum over the copies that a party holds, set by set. -/
theorem sum_held (i : κ.Party) (f : Finset κ.Party → M) :
    ∑ x : κ.Copy with i ∈ x.window, f x.set = ∑ Z with i ∈ Z ∧ #Z ≤ κ.top, κ.fold #Z • f Z := by
  simp only [mem_window]
  rw [sum_filter, sum_copy fun Z w => if i ∈ Z ∧ Covers #Z κ.h w (rank Z i) then f Z else 0, sum_filter, sum_filter]
  refine sum_congr rfl fun Z _ => ?_
  by_cases a : i ∈ Z ∧ #Z ≤ κ.top
  · rw [if_pos ⟨⟨i, a.1⟩, a.2⟩, if_pos a, ← card_covers c a.2 a.1, ← sum_filter, sum_const]
    simp only [a.1, true_and]
  · rw [if_neg a]
    split_ifs with b
    · exact sum_eq_zero fun w _ => if_neg fun e => a ⟨e.1, b.2⟩
    · rfl
omit c
theorem precision_eq (c : Fine κ U) (k) : precision U 4 k * κ.ρ k ^ 2 =
    Glaze.Game.Joined.Counted.Class.copies κ.toClass (if k.divNat.val < κ.first then κ.α else κ.α') (κ.ρ k) := by
  rw [precision, sum_inner c fun z => (1024 : ℝ) / (κ.steps z k - 4), Glaze.Game.Joined.Counted.Class.copies, sum_mul]
  push_cast
  exact sum_congr rfl fun z _ => by rw [nsmul_eq_mul, Key.steps]; push_cast; ring

theorem windows : Windows := fun n κ r _ U c _ hU => by
  refine ⟨fun x => ?_, fun Z le i hi => ?_, card_inner ⟨c, hU⟩, precision_eq ⟨c, hU⟩⟩
  · exact (card_rank x.set _).trans ((places _ (h_mem c) _ (size_mem c x.2.1 x.2.2.1)).1 _ x.2.2.2)
  · have := sum_held c i fun Y => if Y = Z then 1 else 0
    rw [← sum_filter, filter_filter, sum_const, smul_eq_mul, mul_one] at this
    simp only [and_comm (a := _ = Z), this, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq', if_pos (by simp [hi, le])]

end SetCounts.Keys
