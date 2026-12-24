import Selection.Proof.Single.Defs
/-! Conditional distributions are programs. -/
namespace Selection.Single
open Faest
open Faest.Prog hiding pure bind
variable {α U : Type}

theorem lsum_repeat (l : List α) (c : Nat) (F : α → Rat) :
    lsum ((List.range c).flatMap fun _ => l) F = c * lsum l F := by
  rw [lsum_flatMap, lsum_const, List.length_range]

theorem exists_list_sum (n : Nat) (e : Fin n → (α → Rat) → Rat)
    (h : ∀ i, ∃ (l : List α) (m : Nat), 0 < m ∧ ∀ F, lsum l F = m * e i F) :
    ∃ (l : List α) (m : Nat), 0 < m ∧ ∀ F, lsum l F = m * sumFin n fun i => e i F := by
  induction n with
  | zero => exact ⟨[], 1, by decide, fun F => by simp [sumFin]⟩
  | succ n ih =>
    obtain ⟨l, m, hm, hl⟩ := ih (fun i => e i.castSucc) fun i => h _
    obtain ⟨l', m', hm', hl'⟩ := h (Fin.last n)
    refine ⟨((List.range m').flatMap fun _ => l) ++ (List.range m).flatMap fun _ => l', m * m',
      Nat.mul_pos hm hm', fun F => ?_⟩
    rw [lsum_append, lsum_repeat, lsum_repeat, hl, hl', sumFin, Rat.natCast_mul]
    grind

theorem exists_list (p : P0 α) : ∃ (l : List α) (m : Nat), 0 < m ∧ ∀ F, lsum l F = m * p.expect F := by
  induction p with
  | pure a => exact ⟨[a], 1, by decide, fun F => by simp⟩
  | query q => exact nomatch q
  | unif n k ih =>
    obtain ⟨l, m, hm, hl⟩ := exists_list_sum (n + 1) (fun i => (k i).expect) ih
    refine ⟨l, m * (n + 1), Nat.mul_pos hm (Nat.succ_pos n), fun F => ?_⟩
    have : ((n + 1 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.2 (Nat.succ_pos n))
    rw [hl, expect, Rat.natCast_mul]
    grind

theorem exists_pick (l : List α) (h : l ≠ []) : ∃ p : P0 α, ∀ F, p.expect F = lsum l F / l.length := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t =>
    refine ⟨.unif t.length fun i => .pure ((a :: t).get i), fun F => ?_⟩
    simp only [expect, sumFin_eq]
    rw [← lsum_map (List.finRange (t.length + 1)) ((a :: t).get ·) F]
    congr 2
    exact List.ext_getElem (by simp) fun i _ _ => by simp

open Classical in
theorem exists_cond (p : P0 α) (key : α → U) : ∃ D : U → P0 α,
    (∀ F : U → α → Rat, p.expect (fun t => F (key t) t) = p.expect fun t => (D (key t)).expect (F (key t))) ∧
    ∀ (P : α → Prop) (c : Rat), (∀ u, p.expect (fun t => ind (key t = u ∧ P t)) ≤ c * p.expect fun t => ind (key t = u)) →
      ∀ u, (D u).expect (fun t => ind (P t)) ≤ c := by
  obtain ⟨l, m, hm, hl⟩ := exists_list p
  have hm' : (0 : Rat) < m := Rat.natCast_pos.2 hm
  let N : U → Rat := fun u => lsum l fun t => ind (key t = u)
  have hN : ∀ t ∈ l, 0 < N (key t) := fun t ht => by
    have := le_lsum_of_mem (l := l) (f := fun s => ind (key s = key t)) (fun _ _ => ind_nonneg _) ht
    rw [ind_true rfl] at this; show 0 < lsum _ _; grind
  have hpick : ∀ t ∈ l, ∃ d : P0 α, ∀ F, d.expect F = lsum l (fun s => ind (key s = key t) * F s) / N (key t) := by
    intro t ht
    obtain ⟨d, hd⟩ := exists_pick (l.filter fun s => key s = key t)
      (List.ne_nil_of_mem (List.mem_filter.2 ⟨ht, by simp⟩))
    have e : ∀ F : α → Rat, lsum (l.filter fun s => key s = key t) F = lsum l fun s => ind (key s = key t) * F s := by
      intro F; rw [lsum_filter]; refine lsum_congr fun s _ => ?_
      by_cases h : key s = key t <;> simp [h, ind]
    refine ⟨d, fun F => ?_⟩
    have e1 := e fun _ => 1
    simp only [lsum_const, Rat.mul_one] at e1
    rw [hd, e, e1]
  have hne : ∃ t, t ∈ l := by
    cases l with
    | nil => have := hl fun _ => 1; simp only [lsum, expect_const] at this; grind
    | cons a t => exact ⟨a, by simp⟩
  have hD : ∀ u, ∃ d : P0 α, ∃ t ∈ l, ((∃ s ∈ l, key s = u) → key t = u) ∧
      ∀ F, d.expect F = lsum l (fun s => ind (key s = key t) * F s) / N (key t) := by
    intro u
    by_cases h : ∃ s ∈ l, key s = u
    · obtain ⟨t, ht, e⟩ := h
      obtain ⟨d, hd⟩ := hpick t ht
      exact ⟨d, t, ht, fun _ => e, hd⟩
    · obtain ⟨t, ht⟩ := hne
      obtain ⟨d, hd⟩ := hpick t ht
      exact ⟨d, t, ht, fun h' => absurd h' h, hd⟩
  refine ⟨fun u => (hD u).choose, fun F => ?_, fun P c hc u => ?_⟩
  · have e : lsum l (fun t => (hD (key t)).choose.expect (F (key t))) = lsum l fun t => F (key t) t := by
      have : ∀ t ∈ l, (hD (key t)).choose.expect (F (key t)) =
          lsum l fun s => ind (key t = key s) * (F (key s) s / N (key s)) := by
        intro t ht
        obtain ⟨t', _, e, hd⟩ := (hD (key t)).choose_spec
        rw [hd, e ⟨t, ht, rfl⟩, ← lsum_div]
        refine lsum_congr fun s _ => ?_
        by_cases h : key s = key t
        · rw [h, ind_true rfl]; grind
        · rw [ind_false h, ind_false (Ne.symm h)]; grind
      rw [lsum_congr this, lsum_comm]
      refine lsum_congr fun s hs => ?_
      rw [lsum_mul_right]
      have := hN s hs
      show N (key s) * _ = _
      grind
    rw [hl, hl] at e
    grind
  · obtain ⟨t, ht, _, hd⟩ := (hD u).choose_spec
    have h1 := hc (key t)
    have h2 := hN t ht
    have h3 : N (key t) = m * p.expect fun s => ind (key s = key t) := hl _
    have h4 := hl fun s => ind (key s = key t ∧ P s)
    simp only [ind_and] at h4 h1
    have := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt hm')
    have h5 := div_le_div_right' (Rat.le_of_lt h2) this
    rw [hd, h4]
    refine Rat.le_trans h5 ?_
    rw [h3] at h2 ⊢
    have key : ∀ x y : Rat, 0 < x * y → x * (c * y) / (x * y) = c := fun x y h => by grind
    rw [key _ _ h2]; exact Rat.le_refl

end Selection.Single
