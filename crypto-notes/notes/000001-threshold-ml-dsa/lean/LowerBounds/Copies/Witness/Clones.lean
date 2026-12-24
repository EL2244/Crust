import LowerBounds.Copies.Proof.Budget
import LowerBounds.Copies.Witness.Draws
import LowerBounds.Leak.Open.Witness
/-! # A witness: clones of one backup

A process keeps a counter and stops at a cap `X`. A backup holds the count `k`. Each of `M` processes starts from this
backup and gives `X - k` responses alone. So the block `s₂` falls once `M (X - k)` reaches `2^26`, for each cap and each stored count
below it. With no clone the key shows at most `X - k` responses after the backup. -/
noncomputable section
namespace LowerBounds.Copies.Clones
open Classical Common LowerBounds.Leak Function Finset
open scoped ENNReal NNReal
variable (M X k : ℕ) [NeZero M] (s : Vec 6 ℤ) (d : PMF (Vec 6 ℤ)) (ν : PMF Poly)
attribute [local irreducible] LowerBounds.Leak.Ball

/-- `M` processes that start from the count `k`. Process `i` acts in the steps from `i X` up to `(i + 1) X`. On a request it
draws a nonce piece from `d` and responds, as long as its counter is below `X`. -/
def key : Capped Unit Unit (Fin M) ℕ Bool Unit 6 where
  start := PMF.pure ()
  key _ := s
  first _ _ := k
  record _ := ()
  who t := Fin.ofNat M (t / X)
  code := ⟨fun _ st m => if m = true ∧ st < X then d.map fun y => (st + 1, (), some y) else PMF.pure (st, (), none),
    fun st _ => st⟩
  chal := ν

/-- Each process is a world of its own. -/
def apart : Worlds (Fin M) (Fin M) := ⟨fun _ i => i, fun _ _ _ h => h⟩

theorem short {v : ℝ≥0} {η B : ℕ} (hs : size s ≤ η) (hd : Draws d v B) : (key M X k s d ν).Short v η B := by
  refine ⟨fun _ => hs, fun t st m r hr y hy => ?_, fun t st m j => ?_⟩
  · simp only [key] at hr
    split_ifs at hr
    · obtain ⟨y', h, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact Option.some.inj hy ▸ hd.size y' h
    · rw [(PMF.mem_support_pure_iff _ _).1 hr] at hy; simp at hy
  · simp only [key]
    split_ifs
    · exact hd.drawn _ j
    · simp [Copies.mean_pure]

/-- The counter is the stored count plus the number of responses, and keeps pace with the steps of the process up to the cap. -/
def Inv (i : Fin M) (x : Config (Fin M) ℕ (Seen Unit 6)) : Prop :=
  x.1 i = k + (key M X k s d ν).answers i x.2 ∧ min X #{t ∈ range x.2.length | (key M X k s d ν).who t = i} ≤ x.1 i

theorem inv_run (i : Fin M) : ∀ n x, Inv M X k s d ν i x → ∀ x' ∈ (((key M X k s d ν).net s).run
    ((apart M).alone (key M X k s d ν).who (fun _ _ => true) false i) n x).support,
    Inv M X k s d ν i x' ∧ x'.2.length = x.2.length + n
  | 0, x, h, x', hx => by simp [Net.run] at hx; simp [hx, h]
  | n + 1, x, h, x', hx => by
    have step : ∀ st o, (if (key M X k s d ν).who x.2.length = i then
          st = x.1 i + (if o.isSome then 1 else 0) ∧ min X (x.1 i + 1) ≤ st else True) →
        Inv M X k s d ν i ((key M X k s d ν).after x (st, (), o)) := by
      intro st o ho
      have h1 := h.1
      have h2 := h.2
      simp only [Inv, Capped.after, Capped.answers, List.mapIdx_append, List.length_append, List.length_singleton,
        range_add_one, filter_insert] at h1 ⊢
      by_cases hw : (key M X k s d ν).who x.2.length = i
      · rw [if_pos hw] at ho
        have := card_insert_le x.2.length {t ∈ range x.2.length | (key M X k s d ν).who t = i}
        simp only [hw, update_self, if_true, List.sum_append, ← add_assoc, ← h1]
        refine ⟨by simpa [hw] using ho.1, by omega⟩
      · simp only [hw, Function.update, Ne.symm hw, dite_false, if_false, List.sum_append, ← add_assoc, ← h1]
        exact ⟨by simp [hw], h2⟩
    rw [Capped.run_succ, PMF.mem_support_bind_iff] at hx
    obtain ⟨r, hr, hx⟩ := hx
    have len : ∀ r, ((key M X k s d ν).after x r).2.length + n = x.2.length + (n + 1) := fun r => by
      simp [Capped.after]; omega
    simp only [key] at hr
    split_ifs at hr with hc
    · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      obtain ⟨c, -, hx⟩ := (PMF.mem_support_bind_iff _ _ _).1 hx
      rw [← len]
      refine inv_run i n _ (step _ _ ?_) x' hx
      split_ifs with hw
      · subst hw; exact ⟨rfl, min_le_right _ _⟩
      · simp at *
    · rw [(PMF.mem_support_pure_iff _ _).1 hr] at hx
      rw [← len]
      refine inv_run i n _ (step _ _ ?_) x' hx
      split_ifs with hw
      · simp at *
      · subst hw
        refine ⟨rfl, (min_le_left _ _).trans (not_lt.1 fun hlt => hc ⟨?_, hlt⟩)⟩
        simp [Worlds.alone, apart, key]

/-- Under any attacker a process gives at most what the backup leaves of its cap. -/
theorem capped (i : Fin M) (A : List (Seen Unit 6) → Bool) : ∀ n (x : Config (Fin M) ℕ (Seen Unit 6)),
    k + (key M X k s d ν).answers i x.2 = x.1 i ∧ x.1 i ≤ X → ∀ x' ∈ (((key M X k s d ν).net s).run A n x).support,
    k + (key M X k s d ν).answers i x'.2 ≤ X
  | 0, x, h, x', hx => by simp [Net.run] at hx; rw [hx, h.1]; exact h.2
  | n + 1, x, h, x', hx => by
    rw [Capped.run_succ, PMF.mem_support_bind_iff] at hx
    obtain ⟨r, hr, hx⟩ := hx
    have step : ∀ st o, st = x.1 ((key M X k s d ν).who x.2.length) + (if o.isSome then 1 else 0) → (o.isSome → st ≤ X) →
        k + (key M X k s d ν).answers i ((key M X k s d ν).after x (st, (), o)).2 = ((key M X k s d ν).after x (st, (), o)).1 i ∧
          ((key M X k s d ν).after x (st, (), o)).1 i ≤ X := by
      intro st o h1 h2
      have h3 := h.1
      have h4 := h.2
      simp only [Capped.after, Capped.answers, List.mapIdx_append, List.sum_append, ← add_assoc] at h3 ⊢
      by_cases hw : (key M X k s d ν).who x.2.length = i
      · cases o <;> simp_all
      · simp [hw, Function.update, Ne.symm hw, h3, h4]
    simp only [key] at hr
    split_ifs at hr with hc
    · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      obtain ⟨c, -, hx⟩ := (PMF.mem_support_bind_iff _ _ _).1 hx
      exact capped i A n _ (step (_ + 1) (some _) rfl fun _ => hc.2) x' hx
    · rw [(PMF.mem_support_pure_iff _ _).1 hr] at hx
      exact capped i A n _ (step _ none rfl (by simp)) x' hx

/-- Asked at each step, each process alone gives at least `X - k` responses. -/
theorem lone_sure (i : Fin M) :
    ((key M X k s d ν).lone (apart M) (fun _ _ _ => true) false (M * X) i).toOuterMeasure {x | x < X - k} = 0 := by
  rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  intro a ha hlt
  simp only [Capped.lone, Capped.play, PMF.mem_support_map_iff, PMF.mem_support_bind_iff] at ha
  obtain ⟨_, ⟨ω, -, x, hx, rfl⟩, rfl⟩ := ha
  obtain ⟨⟨h1, h2⟩, h3⟩ := inv_run M X k s d ν i _ _ ⟨by simp [key, Capped.answers], by simp⟩ x hx
  have h4 : X ≤ #{t ∈ range x.2.length | (key M X k s d ν).who t = i} := by
    refine le_trans (by simp [add_mul]) (card_le_card (s := Ico (i * X) ((i + 1) * X)) fun t ht => ?_)
    rw [mem_Ico] at ht
    have := Nat.mul_le_mul_right X (show i.val + 1 ≤ M from i.isLt)
    simp only [mem_filter, mem_range, h3, key, List.length_nil]
    exact ⟨by omega, by rw [Nat.div_eq_of_lt_le ht.1 ht.2]; simp⟩
  simp only [Set.mem_ofPred_eq] at hlt
  omega

/-- **Witness.** If `M (X - k) ≥ 2^26`, the rounded mean is the block `s₂` of size at most 68 with chance at least 15/16, for
nonce pieces of root mean square at most 6,000 and size at most 48,000 and the uniform challenges of ML-DSA-65. This is `SureBudget` with equal first states. -/
theorem falls (hs : size s ≤ 68) (hd : Draws d (6000 ^ 2) 48000) (h : 2 ^ 26 ≤ M * (X - k)) :
    15 / 16 ≤ (key M X k s d Witness.uniform).win (apart M) (fun _ _ _ => true) (M * X) (average 49) (2 ^ 26) := by
  have h1 := sureBudget _ _ _ _ _ _ _ 6 (2 ^ 26) (M * X) _ _ _ _ _ (key M X k s d Witness.uniform) (apart M)
    (fun _ _ _ => true) false (fun _ => X - k) (short M X k s d _ hs hd)
    (meanIsCeiling 6 49 _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) Witness.uniform_fair Witness.uniform_ball)
    (by simpa using h)
  simp only [lone_sure, sum_const_zero, add_zero] at h1
  have h3 : ENNReal.ofReal (bound 6 49 (2 ^ 26) ((6000 ^ 2 : ℝ≥0) : ℝ) 68 48000) ≤ 1 / 16 := by
    refine (ENNReal.ofReal_le_ofReal bound_17_25).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have h4 : (15 / 16 : ℝ≥0∞) + 1 / 16 = 1 := by
    rw [ENNReal.div_add_div_same, show (15 + 1 : ℝ≥0∞) = 16 by norm_num, ENNReal.div_self] <;> simp
  exact (ENNReal.add_le_add_iff_right (a := 1 / 16) (by simp)).1 (h4.le.trans (h1.trans (add_le_add le_rfl h3)))

/-- **Control.** With no clone, the key shows at most `X - k` responses after the backup, under any attacker. -/
theorem alone (hk : k ≤ X) (A : List (Seen Unit 6) → Bool) (n : ℕ) :
    ∀ x ∈ (((key 1 X k s d ν).net s).run A n (fun _ => k, [])).support, (samples x.2).length ≤ X - k := fun x hx => by
  rw [← (key 1 X k s d ν).sum_answers, Fin.sum_univ_one]
  exact Nat.le_sub_of_add_le' (capped 1 X k s d ν 0 A n _ ⟨by simp [Capped.answers], hk⟩ x hx)

/-- **Control.** A process that answers once, on a fixed nonce of size 49 and a fixed challenge of weight 49, keeps the key 0 from the rounded mean. -/
theorem one_answer : (key 1 1 0 0 (PMF.pure Open.Witness.spike) (PMF.pure Witness.first)).win (apart 1) (fun _ _ _ => true) 1
    (average 49) 1 = 0 := by
  rw [Capped.win, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  intro z hz h
  simp only [Capped.together, Capped.play, Capped.net, key, Net.run, Net.tick, Worlds.merged, PMF.pure_bind, PMF.pure_map,
    Nat.lt_one_iff, and_self, if_true, PMF.mem_support_pure_iff] at hz
  subst hz
  exact absurd (Open.Witness.average_spike.symm.trans (congrFun h 0)) one_ne_zero
end LowerBounds.Copies.Clones
