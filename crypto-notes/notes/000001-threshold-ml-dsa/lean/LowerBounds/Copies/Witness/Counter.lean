import LowerBounds.Copies.Proof.Budget
import LowerBounds.Copies.Witness.Draws
/-! # A witness: each party counts its own responses

Each honest process keeps a counter and stops at a cap `X`. This key lies in the class, and each process alone gives `X`
responses for certain. So at 17 of 25 a cap of a ninth of `2^26` for each party loses the key, though no party passes
its own cap. -/
noncomputable section
namespace LowerBounds.Copies.Counter
open Classical Common LowerBounds.Leak Function Finset
open scoped ENNReal NNReal
variable (X : ℕ) (s : Vec 6 ℤ) (d : PMF (Vec 6 ℤ)) (ν : PMF Poly)
attribute [local irreducible] LowerBounds.Leak.Ball

/-- Nine processes with counters. Process `i` acts in the steps from `i X` to `(i + 1) X`. On a request it draws a nonce
piece from `d` and responds, as long as its counter is below `X`. -/
def key : Capped Unit Unit (Fin 9) ℕ Bool Unit 6 where
  start := PMF.pure ()
  key _ := s
  first _ _ := 0
  record _ := ()
  who t := Fin.ofNat 9 (t / X)
  code := ⟨fun _ st m => if m = true ∧ st < X then d.map fun y => (st + 1, (), some y) else PMF.pure (st, (), none),
    fun st _ => st⟩
  chal := ν

/-- Each process is a world of its own. -/
def apart : Worlds (Fin 9) (Fin 9) := ⟨fun _ i => i, fun _ _ _ h => h⟩

theorem short {v : ℝ≥0} {η B : ℕ} (hs : size s ≤ η) (hd : Draws d v B) : (key X s d ν).Short v η B := by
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

/-- The counter equals the number of responses, and keeps pace with the steps of the process up to the cap. -/
def Inv (i : Fin 9) (x : Config (Fin 9) ℕ (Seen Unit 6)) : Prop :=
  x.1 i = (key X s d ν).answers i x.2 ∧ min X #{t ∈ range x.2.length | (key X s d ν).who t = i} ≤ x.1 i

theorem inv_run (i : Fin 9) : ∀ n x, Inv X s d ν i x → ∀ x' ∈ (((key X s d ν).net s).run
    (apart.alone (key X s d ν).who (fun _ _ => true) false i) n x).support,
    Inv X s d ν i x' ∧ x'.2.length = x.2.length + n
  | 0, x, h, x', hx => by simp [Net.run] at hx; simp [hx, h]
  | n + 1, x, h, x', hx => by
    have step : ∀ st o, (if (key X s d ν).who x.2.length = i then
          st = x.1 i + (if o.isSome then 1 else 0) ∧ min X (x.1 i + 1) ≤ st else True) →
        Inv X s d ν i ((key X s d ν).after x (st, (), o)) := by
      intro st o ho
      have h1 := h.1
      have h2 := h.2
      simp only [Inv, Capped.after, Capped.answers, List.mapIdx_append, List.length_append, List.length_singleton,
        range_add_one, filter_insert] at h1 ⊢
      by_cases hw : (key X s d ν).who x.2.length = i
      · rw [if_pos hw] at ho
        have := card_insert_le x.2.length {t ∈ range x.2.length | (key X s d ν).who t = i}
        simp only [hw, update_self, if_true, List.sum_append, ← h1]
        refine ⟨by simpa [hw] using ho.1, by omega⟩
      · simp only [hw, Function.update, Ne.symm hw, dite_false, if_false, List.sum_append, ← h1]
        exact ⟨by simp [hw], h2⟩
    rw [Capped.run_succ, PMF.mem_support_bind_iff] at hx
    obtain ⟨r, hr, hx⟩ := hx
    have len : ∀ r, ((key X s d ν).after x r).2.length + n = x.2.length + (n + 1) := fun r => by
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

/-- Under any attacker no process passes its cap. -/
theorem capped (i : Fin 9) (A : List (Seen Unit 6) → Bool) : ∀ n (x : Config (Fin 9) ℕ (Seen Unit 6)),
    (key X s d ν).answers i x.2 = x.1 i ∧ x.1 i ≤ X → ∀ x' ∈ (((key X s d ν).net s).run A n x).support,
    (key X s d ν).answers i x'.2 ≤ X
  | 0, x, h, x', hx => by simp [Net.run] at hx; rw [hx, h.1]; exact h.2
  | n + 1, x, h, x', hx => by
    rw [Capped.run_succ, PMF.mem_support_bind_iff] at hx
    obtain ⟨r, hr, hx⟩ := hx
    have step : ∀ st o, st = x.1 ((key X s d ν).who x.2.length) + (if o.isSome then 1 else 0) → (o.isSome → st ≤ X) →
        (key X s d ν).answers i ((key X s d ν).after x (st, (), o)).2 = ((key X s d ν).after x (st, (), o)).1 i ∧
          ((key X s d ν).after x (st, (), o)).1 i ≤ X := by
      intro st o h1 h2
      have h3 := h.1
      have h4 := h.2
      simp only [Capped.after, Capped.answers, List.mapIdx_append, List.sum_append] at h3 ⊢
      by_cases hw : (key X s d ν).who x.2.length = i
      · cases o <;> simp_all
      · simp [hw, Function.update, Ne.symm hw, h3, h4]
    simp only [key] at hr
    split_ifs at hr with hc
    · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      obtain ⟨c, -, hx⟩ := (PMF.mem_support_bind_iff _ _ _).1 hx
      exact capped i A n _ (step (_ + 1) (some _) rfl fun _ => hc.2) x' hx
    · rw [(PMF.mem_support_pure_iff _ _).1 hr] at hx
      exact capped i A n _ (step _ none rfl (by simp)) x' hx

/-- Alone, each process gives `X` responses for certain. -/
theorem lone_sure (i : Fin 9) :
    ((key X s d ν).lone apart (fun _ _ _ => true) false (9 * X) i).toOuterMeasure {x | x < X} = 0 := by
  rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  intro a ha hlt
  simp only [Capped.lone, Capped.play, PMF.mem_support_map_iff, PMF.mem_support_bind_iff] at ha
  obtain ⟨_, ⟨ω, -, x, hx, rfl⟩, rfl⟩ := ha
  obtain ⟨⟨h1, h2⟩, h3⟩ := inv_run X s d ν i _ _ ⟨rfl, by simp⟩ x hx
  have h4 : X ≤ #{t ∈ range x.2.length | (key X s d ν).who t = i} := by
    refine le_trans (by simp [add_mul]) (card_le_card (s := Ico (i * X) ((i + 1) * X)) fun t ht => ?_)
    rw [mem_Ico] at ht
    have := Nat.mul_le_mul_right X (show i.val + 1 ≤ 9 from i.isLt)
    simp only [mem_filter, mem_range, h3, key, List.length_nil]
    exact ⟨by omega, by rw [Nat.div_eq_of_lt_le ht.1 ht.2]; simp⟩
  simp only [Set.mem_ofPred_eq, ← h1] at hlt
  omega

/-- The key with local counters falls, under the uniform challenges of ML-DSA-65. -/
theorem falls (hs : size s ≤ 68) (hd : Draws d (6000 ^ 2) 48000) :
    15 / 16 ≤ (key 7456541 s d Witness.uniform).win apart (fun _ _ _ => true) (9 * 7456541) (average 49) (2 ^ 26) := by
  have := shareAt17Of25 _ _ _ _ _ _ _ 0 (key 7456541 s d Witness.uniform) apart _ false (short _ s d _ hs hd)
    Witness.uniform_fair Witness.uniform_ball fun i => (lone_sure _ s d _ i).le
  rwa [mul_zero, add_zero] at this
end LowerBounds.Copies.Counter
