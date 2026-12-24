import LowerBounds.Copies.Proof.OracleBudget
import LowerBounds.Copies.Proof.Budget
import LowerBounds.Copies.Witness.Draws
/-! # A witness and a control for the random oracle

Nine processes act in turn, `X` steps each. In each step the process reads the oracle at the point 0 and then makes an
attempt at the point `pt t`. If the points are new, the key falls. If a process names the point that it has just read,
the run is stale. -/
noncomputable section
namespace LowerBounds.Copies.OracleWitness
open Classical Common LowerBounds.Leak Function Finset
open scoped ENNReal NNReal
attribute [local irreducible] LowerBounds.Leak.Ball
variable (X P : ℕ) (pt : ℕ → Fin (P + 1)) (s : Vec 6 ℤ) (d : PMF (Vec 6 ℤ)) (ν : PMF Leak.Poly)

def key : Hashed Unit Unit (Fin 9) Unit Unit Unit 6 (P + 1) where
  start := PMF.pure ()
  key _ := s
  first _ _ := ()
  record _ := ()
  who t := Fin.ofNat 9 (t / X)
  act t _ _ := .ask 0 fun _ => .draw d fun y => .ret ((), (), some (y, pt t))
  learn _ _ := ()
  chal := ν

def apart : Worlds (Fin 9) (Fin 9) := ⟨fun _ i => i, fun _ _ _ h => h⟩

theorem mem_act {H t st m r} (hr : r ∈ (logged H ((key X P pt s d ν).act t st m)).support) :
    ∃ y ∈ d.support, r = (((), (), some (y, pt t)), [0]) := by
  simp only [key, logged, PMF.mem_support_map_iff, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
  obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hr
  exact ⟨y, hy, rfl⟩

theorem short (hs : size s ≤ 68) (hd : Draws d (6000 ^ 2) 48000) : (key X P pt s d ν).Short (6000 ^ 2) 68 48000 := by
  refine ⟨fun _ => hs, fun H t st m r hr a ha => ?_, fun H t st m k => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := mem_act X P pt s d ν hr
    cases ha; exact hd.size y hy
  · rw [prob_eq]
    simp only [key, logged, Copies.mean_map, Copies.mean_bind, Copies.mean_pure]
    simpa [ind, Copies.mean_const] using hd.square k

/-- Step `t` shows a response, reads the point 0 and names `pt t`. -/
def Shape (h : List (Entry Unit 6 (P + 1))) : Prop :=
  ∀ t (ht : t < h.length), h[t].1.2.isSome ∧ h[t].2 = ([0], some (pt t))

theorem shape_run (H A) : ∀ n x, Shape P pt x.2 → ∀ x' ∈ (((key X P pt s d ν).net s H).run A n x).support,
    Shape P pt x'.2 ∧ x'.2.length = x.2.length + n
  | 0, x, h, x', hx => by simp [Net.run] at hx; simp [hx, h]
  | n + 1, x, h, x', hx => by
    rw [Hashed.run_succ, PMF.mem_support_bind_iff] at hx
    obtain ⟨r, hr, hx⟩ := hx
    obtain ⟨y, -, rfl⟩ := mem_act X P pt s d ν hr
    have := shape_run H A n _ (fun t ht => by
      simp only [Hashed.after, Hashed.result, List.length_append, List.length_singleton] at ht ⊢
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht' | rfl
      · rw [List.getElem_append_left ht']; exact h t ht'
      · simp) x' hx
    exact ⟨this.1, by rw [this.2]; simp [Hashed.after]; omega⟩

theorem shape_play {A n z} (hz : z ∈ ((key X P pt s d ν).play A n).support) : Shape P pt z.2 ∧ z.2.length = n := by
  simp only [Hashed.play, PMF.mem_support_map_iff, PMF.mem_support_bind_iff] at hz
  obtain ⟨ω, -, H, -, x, hx, rfl⟩ := hz
  simpa using shape_run X P pt s d ν H _ n _ (fun t ht => by simp at ht) x hx

theorem lone_sure (i : Fin 9) :
    ((key X P pt s d ν).lone apart (fun _ _ _ => ()) () (9 * X) i).toOuterMeasure {x | x < X} = 0 := by
  rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  intro a ha hlt
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
  obtain ⟨h1, h2⟩ := shape_play X P pt s d ν hz
  have h3 : (key X P pt s d ν).answers i z.2 = #{t ∈ range z.2.length | (key X P pt s d ν).who t = i} := by
    rw [Hashed.answers, card_filter]
    refine (congrArg List.sum (List.ext_getElem (l₂ := (List.range z.2.length).map fun t =>
      if (key X P pt s d ν).who t = i then 1 else 0) (by simp) fun t a b => ?_)).trans rfl
    simp [(h1 t (by simpa using a)).1]
  have h4 : X ≤ #{t ∈ range z.2.length | (key X P pt s d ν).who t = i} := by
    refine le_trans (by simp [add_mul]) (card_le_card (s := Ico (i * X) ((i + 1) * X)) fun t ht => ?_)
    rw [mem_Ico] at ht
    have := Nat.mul_le_mul_right X (show i.val + 1 ≤ 9 from i.isLt)
    simp only [mem_filter, mem_range, h2, key]
    exact ⟨by omega, by rw [Nat.div_eq_of_lt_le ht.1 ht.2]; simp⟩
  simp only [Set.mem_ofPred_eq, h3] at hlt
  omega

theorem fresh {h : List (Entry Unit 6 (P + 1))} (hh : Shape P pt h) (h0 : ∀ t < h.length, pt t ≠ 0)
    (hi : ∀ t < h.length, ∀ t' < t, pt t' ≠ pt t) (Q : ℕ) : Fresh Q h := by
  rintro h₀ e ⟨rest, rfl⟩ - p hp
  have hl : h₀.length < (h₀ ++ [e] ++ rest).length := by simp
  have he := (hh _ hl).2
  simp only [List.append_assoc, List.singleton_append, List.getElem_append_right le_rfl, Nat.sub_self,
    List.getElem_cons_zero] at he
  rw [he] at hp ⊢
  cases hp
  refine ⟨by simpa using h0 _ hl, fun hu => ?_⟩
  obtain ⟨e', he', hu⟩ := List.mem_flatMap.1 hu
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem he'
  have := (hh t (ht.trans hl)).2
  simp only [List.append_assoc, List.getElem_append_left ht] at this
  rw [this] at hu
  rcases by simpa using hu with h | h
  · exact h0 _ hl h
  · exact hi _ hl t ht h.symm

/-- With new points the run is never stale, and the key falls under uniform challenges from a random oracle. -/
theorem falls (hs : size s ≤ 68) (hd : Draws d (6000 ^ 2) 48000) (h0 : ∀ t < 9 * 7456541, pt t ≠ 0)
    (hi : ∀ t < 9 * 7456541, ∀ t' < t, pt t' ≠ pt t) :
    1 ≤ (key 7456541 P pt s d Witness.uniform).win apart (fun _ _ _ => ()) (9 * 7456541) (average 49) (2 ^ 26) +
      .ofReal (1 / 16) := by
  have h1 := oracleSure _ _ _ _ _ _ _ 6 _ (2 ^ 26) (9 * 7456541) _ _ _ _ _ (key 7456541 P pt s d Witness.uniform) apart
    (fun _ _ _ => ()) () (fun _ => 7456541) (short _ P pt s d _ hs hd) (meanIsCeiling 6 49 _ _ _ _ _ (by norm_num)
      (by norm_num) (by norm_num) Witness.uniform_fair Witness.uniform_ball) (by simp)
  have h2 : (key 7456541 P pt s d Witness.uniform).stale apart (fun _ _ _ => ()) (9 * 7456541) (2 ^ 26) = 0 := by
    rw [Hashed.stale, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    intro z hz hf
    obtain ⟨a, b⟩ := shape_play _ P pt s d _ hz
    exact hf (fresh P pt a (b ▸ h0) (b ▸ hi) _)
  rw [h2, add_zero, sum_congr rfl fun i _ => lone_sure _ P pt s d _ i, sum_const_zero, add_zero] at h1
  exact h1.trans (add_le_add_right (ENNReal.ofReal_le_ofReal bound_17_25) _)

/-- Such points exist. -/
theorem points (n : ℕ) : ∃ pt : ℕ → Fin (n + 1), (∀ t < n, pt t ≠ 0) ∧ ∀ t < n, ∀ t' < t, pt t' ≠ pt t :=
  ⟨fun t => ⟨min (t + 1) n, by omega⟩, fun t ht h => by have := congrArg Fin.val h; simp at this; omega,
    fun t ht t' ht' h => by have := congrArg Fin.val h; simp only at this; omega⟩

/-- Control: an attempt at a point that was just read is stale in every run. -/
theorem stale_of_read (A) (n Q : ℕ) : ∀ z ∈ ((key X P (fun _ => 0) s d ν).play A (n + 1)).support,
    ¬ Fresh (Q + 1) z.2 := by
  intro z hz hf
  obtain ⟨h1, h2⟩ := shape_play X P _ s d ν hz
  obtain ⟨k, _ | ⟨e, l⟩⟩ := z
  · simp at h2
  · have he : e.2 = ([0], some 0) := (h1 0 (by simp)).2
    have := (hf [] e (by simp) (by simp [responses, samples]) 0 (by simp [he])).1
    simp [he] at this
end LowerBounds.Copies.OracleWitness
