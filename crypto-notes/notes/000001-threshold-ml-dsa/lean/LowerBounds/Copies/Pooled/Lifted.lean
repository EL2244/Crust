import LowerBounds.Copies.Pooled.Main
import LowerBounds.Copies.Witness.Counter
/-! # A cap that a coin can lift

Nine processes count their own responses and stop at `X`, unless a coin at the key's birth lifts all caps to `Y`. The cap on
the key then fails with the chance of the coin, so the premise of `Mean` is false, while `MeanBut` still bounds the counts. -/
noncomputable section
namespace LowerBounds.Copies.Pooled.Lifted
open Classical Common LowerBounds.Leak Function Finset
open scoped ENNReal
variable (X Y : ℕ) (coin : PMF Bool) (s : Vec 6 ℤ) (d : PMF (Vec 6 ℤ)) (ν : PMF Poly)

/-- The counters of `Counter.key` with the cap `Y`. They start at 0 if the coin shows `true`, and else at `Y - X`. -/
def key : Capped Bool Unit (Fin 9) ℕ Bool Unit 6 where
  start := coin
  key _ := s
  first b _ := bif b then 0 else Y - X
  record _ := ()
  who := (Counter.key Y s d ν).who
  code := (Counter.key Y s d ν).code
  chal := ν

/-- A counter that starts at `k` runs `k` ahead of the responses, and keeps pace with the steps of its process up to the cap. -/
def Inv (k : ℕ) (i : Fin 9) (x : Config (Fin 9) ℕ (Seen Unit 6)) : Prop :=
  x.1 i = k + (Counter.key Y s d ν).answers i x.2 ∧
    min Y #{t ∈ range x.2.length | (Counter.key Y s d ν).who t = i} ≤ x.1 i

theorem inv_run (k : ℕ) (i : Fin 9) : ∀ n x, Inv Y s d ν k i x → ∀ x' ∈ (((Counter.key Y s d ν).net s).run
    (Counter.apart.alone (Counter.key Y s d ν).who (fun _ _ => true) false i) n x).support,
    Inv Y s d ν k i x' ∧ x'.2.length = x.2.length + n
  | 0, x, h, x', hx => by simp [Net.run] at hx; simp [hx, h]
  | n + 1, x, h, x', hx => by
    have step : ∀ st o, (if (Counter.key Y s d ν).who x.2.length = i then
          st = x.1 i + (if o.isSome then 1 else 0) ∧ min Y (x.1 i + 1) ≤ st else True) →
        Inv Y s d ν k i ((Counter.key Y s d ν).after x (st, (), o)) := by
      intro st o ho
      have h1 := h.1
      have h2 := h.2
      simp only [Inv, Capped.after, Capped.answers, List.mapIdx_append, List.length_append, List.length_singleton,
        range_add_one, filter_insert] at h1 ⊢
      by_cases hw : (Counter.key Y s d ν).who x.2.length = i
      · rw [if_pos hw] at ho
        have := card_insert_le x.2.length {t ∈ range x.2.length | (Counter.key Y s d ν).who t = i}
        simp only [hw, update_self, if_true, List.sum_append, ← add_assoc, ← h1]
        refine ⟨by simpa [hw] using ho.1, by omega⟩
      · simp only [hw, Function.update, Ne.symm hw, dite_false, if_false, List.sum_append, ← add_assoc, ← h1]
        exact ⟨by simp [hw], h2⟩
    rw [Capped.run_succ, PMF.mem_support_bind_iff] at hx
    obtain ⟨r, hr, hx⟩ := hx
    have len : ∀ r, ((Counter.key Y s d ν).after x r).2.length + n = x.2.length + (n + 1) := fun r => by
      simp [Capped.after]; omega
    simp only [Counter.key] at hr
    split_ifs at hr with hc
    · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      obtain ⟨c, -, hx⟩ := (PMF.mem_support_bind_iff _ _ _).1 hx
      rw [← len]
      refine inv_run k i n _ (step _ _ ?_) x' hx
      split_ifs with hw
      · subst hw; exact ⟨rfl, min_le_right _ _⟩
      · simp at *
    · rw [(PMF.mem_support_pure_iff _ _).1 hr] at hx
      rw [← len]
      refine inv_run k i n _ (step _ _ ?_) x' hx
      split_ifs with hw
      · simp at *
      · subst hw
        refine ⟨rfl, (min_le_left _ _).trans (not_lt.1 fun hlt => hc ⟨?_, hlt⟩)⟩
        simp [Worlds.alone, Counter.apart, Counter.key]

/-- Under any attacker a counter that starts at `k` gives at most `Y - k` responses. -/
theorem capped (k : ℕ) (i : Fin 9) (A : List (Seen Unit 6) → Bool) : ∀ n (x : Config (Fin 9) ℕ (Seen Unit 6)),
    k + (Counter.key Y s d ν).answers i x.2 = x.1 i ∧ x.1 i ≤ Y →
      ∀ x' ∈ (((Counter.key Y s d ν).net s).run A n x).support, k + (Counter.key Y s d ν).answers i x'.2 ≤ Y
  | 0, x, h, x', hx => by simp [Net.run] at hx; rw [hx, h.1]; exact h.2
  | n + 1, x, h, x', hx => by
    rw [Capped.run_succ, PMF.mem_support_bind_iff] at hx
    obtain ⟨r, hr, hx⟩ := hx
    have step : ∀ st o, st = x.1 ((Counter.key Y s d ν).who x.2.length) + (if o.isSome then 1 else 0) →
        (o.isSome → st ≤ Y) →
        k + (Counter.key Y s d ν).answers i ((Counter.key Y s d ν).after x (st, (), o)).2 =
            ((Counter.key Y s d ν).after x (st, (), o)).1 i ∧
          ((Counter.key Y s d ν).after x (st, (), o)).1 i ≤ Y := by
      intro st o h1 h2
      have h3 := h.1
      have h4 := h.2
      simp only [Capped.after, Capped.answers, List.mapIdx_append, List.sum_append, ← add_assoc] at h3 ⊢
      by_cases hw : (Counter.key Y s d ν).who x.2.length = i
      · cases o <;> simp_all
      · simp [hw, Function.update, Ne.symm hw, h3, h4]
    simp only [Counter.key] at hr
    split_ifs at hr with hc
    · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      obtain ⟨c, -, hx⟩ := (PMF.mem_support_bind_iff _ _ _).1 hx
      exact capped k i A n _ (step (_ + 1) (some _) rfl fun _ => hc.2) x' hx
    · rw [(PMF.mem_support_pure_iff _ _).1 hr] at hx
      exact capped k i A n _ (step _ none rfl (by simp)) x' hx

/-- Alone, a counter that starts at `k` reaches the cap. -/
theorem reaches (k : ℕ) (i : Fin 9) : ∀ x ∈ (((Counter.key Y s d ν).net s).run
    (Counter.apart.alone (Counter.key Y s d ν).who (fun _ _ => true) false i) (9 * Y) (fun _ => k, [])).support,
    Y ≤ k + (Counter.key Y s d ν).answers i x.2 := by
  intro x hx
  obtain ⟨⟨h1, h2⟩, h3⟩ := inv_run Y s d ν k i _ _ ⟨rfl, by simp⟩ x hx
  have h4 : Y ≤ #{t ∈ range x.2.length | (Counter.key Y s d ν).who t = i} := by
    refine le_trans (by simp [add_mul]) (card_le_card (s := Ico (i * Y) ((i + 1) * Y)) fun t ht => ?_)
    rw [mem_Ico] at ht
    have := Nat.mul_le_mul_right Y (show i.val + 1 ≤ 9 from i.isLt)
    simp only [mem_filter, mem_range, h3, Counter.key, List.length_nil]
    exact ⟨by omega, by rw [Nat.div_eq_of_lt_le ht.1 ht.2]; simp⟩
  omega

/-- Alone, each process gives `X` responses for certain. -/
theorem lone_sure (h : X ≤ Y) (i : Fin 9) :
    ∀ a ∈ ((key X Y coin s d ν).lone Counter.apart (fun _ _ _ => true) false (9 * Y) i).support, X ≤ a := by
  intro a ha
  simp only [Capped.lone, Capped.play, PMF.mem_support_map_iff, PMF.mem_support_bind_iff] at ha
  obtain ⟨_, ⟨ω, -, x, hx, rfl⟩, rfl⟩ := ha
  have := reaches Y s d ν (bif ω then 0 else Y - X) i x hx
  change X ≤ (Counter.key Y s d ν).answers i x.2
  cases ω <;> simp only [cond_true, cond_false] at this <;> omega

/-- The cap on the key fails only if the coin lifts it. -/
theorem seldom (h : X ≤ Y) (A : Unit → Fin 9 → List (Option (Seen Unit 6)) → Bool) (n : ℕ) :
    ((key X Y coin s d ν).together Counter.apart A n).toOuterMeasure {z | 9 * X + 1 ≤ (samples z.2).length} ≤
      coin true := by
  rw [Capped.together, Capped.play, prob_bind]
  refine le_trans (mean_mono (g' := fun b => ind (b ∈ ({true} : Set Bool))) fun b _ => ?_) ?_
  · cases b
    · refine le_of_eq_of_le ?_ zero_le'
      rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
      intro z hz hQ
      obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
      have h1 : ∑ i, (Counter.key Y s d ν).answers i x.2 ≤ 9 * X :=
        (sum_le_card_nsmul _ _ X fun i _ => by
          have := capped Y s d ν (Y - X) i _ n (fun _ => Y - X, []) ⟨rfl, Nat.sub_le _ _⟩ x hx
          omega).trans (by simp)
      rw [(Counter.key Y s d ν).sum_answers] at h1
      exact absurd (le_trans hQ h1) (by omega)
    · simp only [ind, Set.mem_singleton_iff, if_true]
      exact le_of_le_of_eq le_self_add (prob_compl _ _)
  · rw [← prob_eq, PMF.toOuterMeasure_apply_singleton]
    exact le_rfl

/-- If the coin can lift the caps, some run of all worlds passes the cap on the key. -/
theorem passes (h : X < Y) (hc : coin true ≠ 0) :
    ∃ z ∈ ((key X Y coin s d ν).together Counter.apart (fun _ _ _ => true) (9 * Y)).support,
      9 * X + 1 ≤ (samples z.2).length := by
  have h0 := sure _ _ _ _ _ _ _ 6 (9 * Y) (Counter.key Y s d ν) Counter.apart (fun _ _ _ => true) false fun _ => Y
  simp only [Counter.lone_sure, sum_const_zero, nonpos_iff_eq_zero, PMF.toOuterMeasure_apply_eq_zero_iff,
    Set.disjoint_left] at h0
  obtain ⟨z, hz⟩ := ((Counter.key Y s d ν).together Counter.apart (fun _ _ _ => true) (9 * Y)).support_nonempty
  have h1 := h0 hz
  simp only [Set.mem_ofPred_eq, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
  simp only [Capped.together, Capped.play, PMF.mem_support_map_iff, PMF.mem_support_bind_iff] at hz ⊢
  obtain ⟨ω, -, x, hx, rfl⟩ := hz
  exact ⟨_, ⟨true, hc, x, hx, rfl⟩, by simp only at h1 ⊢; omega⟩

/-- **Witness.** Let a coin of chance `2^-128` lift the nine caps from 7,456,540 to any larger `Y`, and put `Q = 9 · 7456540 + 1`. Some run
of all worlds shows `Q` responses, so the premise of `Mean` is false. Each process gives 7,456,540 responses alone, and the right side of
`MeanBut` at the cut `Q` is at most `2^26` under any attacker. -/
theorem in_numbers (hY : 7456540 < Y) : ∃ coin : PMF Bool, coin true = 1 / 2 ^ 128 ∧
    (∃ z ∈ ((key 7456540 Y coin s d ν).together Counter.apart (fun _ _ _ => true) (9 * Y)).support,
      67108861 ≤ (samples z.2).length) ∧
    (∀ i, ∀ a ∈ ((key 7456540 Y coin s d ν).lone Counter.apart (fun _ _ _ => true) false (9 * Y) i).support,
      7456540 ≤ a) ∧
    ∀ A n, (67108861 : ℕ) + Fintype.card (Fin 9) * (67108861 : ℕ) *
      ((key 7456540 Y coin s d ν).together Counter.apart A n).toOuterMeasure {z | 67108861 ≤ (samples z.2).length} ≤
        2 ^ 26 := by
  have hδ : (1 / 2 ^ 128 : ℝ≥0∞) ≤ 1 := by
    rw [one_div]; exact ENNReal.inv_le_one.2 (one_le_pow₀ one_le_two)
  let coin : PMF Bool := PMF.ofFintype (fun b => if b then 1 / 2 ^ 128 else 1 - 1 / 2 ^ 128)
    (by simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]; exact add_tsub_cancel_of_le hδ)
  have hc : coin true = 1 / 2 ^ 128 := rfl
  refine ⟨coin, hc, passes _ Y coin s d ν hY (by rw [hc]; simp), lone_sure _ Y coin s d ν hY.le, fun A n => ?_⟩
  have h1 := (seldom 7456540 Y coin s d ν hY.le A n).trans_eq hc
  have h2 : (Fintype.card (Fin 9) : ℝ≥0∞) * (67108861 : ℕ) * (1 / 2 ^ 128) ≤ 3 := by
    rw [mul_one_div, ENNReal.div_le_iff (by simp) (by simp), Fintype.card_fin]
    exact_mod_cast (by norm_num : 9 * 67108861 ≤ 3 * 2 ^ 128)
  refine le_trans (add_le_add le_rfl ((mul_le_mul' le_rfl h1).trans h2)) (le_of_eq ?_)
  norm_num

/-- **Control.** The cut is needed: uncut, the mean lone count of each process is at least the chance of the coin times `Y`,
which has no bound as `Y` grows, while the chance that the cap fails stays that of the coin. -/
theorem uncut (i : Fin 9) : coin true * (Y : ℝ≥0∞) ≤
    Common.mean ((key X Y coin s d ν).lone Counter.apart (fun _ _ _ => true) false (9 * Y) i) fun x : ℕ => (x : ℝ≥0∞) := by
  rw [Capped.lone, mean_map, Capped.play, mean_bind, mul_comm, ← PMF.toOuterMeasure_apply_singleton, prob_eq, ← mean_mul]
  refine mean_mono fun b _ => ?_
  cases b
  · simp [ind]
  · simp only [ind, Set.mem_singleton_iff, if_true, mul_one]
    rw [mean_map, ← mean_const _ (Y : ℝ≥0∞)]
    refine mean_mono fun x hx => ?_
    have := reaches Y s d ν 0 i x hx
    rw [zero_add] at this
    exact_mod_cast this

end LowerBounds.Copies.Pooled.Lifted
