import ExactSeeds.SlotRuns.Proof.Sched
import ExactSeeds.SlotRuns.Proof.CheckLevels
/-! How the clock of a check moves from one view to the next, and what a round leaves as it was. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Checks
open Classical Finset Function Common Engine Setup
open ExactSeeds.Proof
variable {X : Setup} {u : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {a g m n : ℕ} {z : X.G.Spot} {c : Rg}

theorem grown_next (h : X.Grown u) (t : X.Takes u e y) : X.Grown (X.next u e y) :=
  let ⟨u₀, f, p⟩ := h; ⟨u₀, f, p.tail ⟨e, y, t, rfl⟩⟩
theorem fair_grown {V : X.Vals} (h : V.Fair u) : X.Grown u := by
  induction h with
  | first f => exact ⟨_, f, .refl⟩
  | next _ t _ ih => exact grown_next ih t
theorem view_ne (n : u.step X.t ≠ .top) : u.view ≠ [] := fun h => n (step_top.2 h)
/-- After Top the challenges stay. -/
theorem ch_eq (h : X.Grown u) (n : u.view ≠ []) (a : ℕ) : (X.ch u e a).2 = (u.seen a).c := by
  obtain ⟨x, v, p⟩ := List.exists_cons_of_ne_nil n
  have := h.chal a
  rw [p] at this
  rw [Setup.ch, p]
  exact (congrArg Prod.snd this).symm
theorem took_step (h : X.Grown u) (n : u.view ≠ []) : (u.took X.t e (X.ch u e)).step X.t =
    step X.Γ u.req (fun a => scale (u.seen a).c (low X.t)) (u.took X.t e (X.ch u e)).view := by
  simp only [← ch_eq (e := e) h n]; rfl
theorem next_step (h : X.Grown u) (n : u.view ≠ []) : (X.next u e y).step X.t =
    step X.Γ u.req (fun a => scale (u.seen a).c (low X.t)) (X.next u e y).view := by
  simp only [← ch_eq (e := e) h n]; rfl
theorem next_sub : (X.next u e y).sub = if u.Ends X.t then 0 else u.sub + 1 := rfl
theorem next_view' : (X.next u e y).view =
    (if u.Ends X.t then u.view ++ [u.said X.t e] else u.view) ++ (u.took X.t e (X.ch u e)).skips X.t := rfl
/-- A round inside a step leaves the step. -/
theorem step_stays (h : X.Grown u) (n : ¬ u.Ends X.t) : (X.next u e y).step X.t = u.step X.t := by
  have v : u.view ≠ [] := view_ne fun p => n (by rw [Sight.Ends, p]; trivial)
  have s : (u.took X.t e (X.ch u e)).step X.t = u.step X.t := by
    rw [took_step h v]; simp only [Sight.took, if_neg n]; rfl
  rw [next_step h v, next_view', if_neg n, Sight.skips, s, ← Sight.skips, h.skips, List.append_nil]; rfl
/-- With folds each step takes a round. -/
theorem skips_nil (f : X.Γ.fast = false) : u.skips X.t = [] := by
  unfold Sight.skips
  split
  · simp [f]
  · rename_i p; simpa [Profile.short, f] using (step_early_short p).1
  · rfl
theorem view_ends (f : X.Γ.fast = false) (n : u.Ends X.t) : (X.next u e y).view = u.view ++ [u.said X.t e] := by
  rw [next_view', if_pos n, skips_nil f, List.append_nil]

theorem clock_iff : u.clock X.t = some (a, m) ↔ (u.step X.t = .mark true ∧ u.one = true ∧ X.Γ.fast = false ∧ a = 0 ∧ m = 0) ∨
    ∃ g, u.step X.t = .levels a g ∧ m = u.sub + 1 := by
  unfold Sight.clock
  generalize u.step X.t = s
  rcases s with _ | _ | (_ | _) | _ | _ | _ | _ | _ | _ <;> simp <;> tauto
theorem level_iff : u.level X.t c = some (a, n) ↔ ∃ m, u.clock X.t = some (a, m) ∧ c ≠ .long ∧
    X.G.levels u.one + 1 ≤ m + (X.G.blocks u.one c).length ∧ m ≤ X.G.levels u.one ∧
      n = m + (X.G.blocks u.one c).length - (X.G.levels u.one + 1) := by
  simp only [Sight.level, Option.bind_eq_some_iff, Prod.exists, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
  exact ⟨fun ⟨_, m, p, q, r, s⟩ => ⟨m, r ▸ p, q.1, q.2.1, q.2.2, s.symm⟩, fun ⟨m, p, q, r, s, t⟩ => ⟨a, m, p, ⟨q, r, s⟩, rfl, t.symm⟩⟩
theorem clock_fast (h : X.Grown u) (p : u.clock X.t = some (a, m)) : X.Γ.fast = false := by
  obtain p | ⟨g, p, -⟩ := clock_iff.1 p
  · exact p.2.2.1
  · simpa [Sight.skips, p] using h.skips
theorem ends_levels (p : u.step X.t = .levels a g) : u.Ends X.t ↔ u.sub = X.G.levels u.one := by rw [Sight.Ends, p]
/-- The round after a level holds no Verdict, and the clock goes on. -/
theorem clock_next (h : X.Grown u) (p₀ : u.clock X.t = some (a, m)) (l : m ≤ X.G.levels u.one) :
    (X.next u e y).check X.t = none ∧ ((X.next u e y).clock X.t = none ∨ (X.next u e y).clock X.t = some (a, m + 1)) := by
  obtain ⟨p, one, f, rfl, rfl⟩ | ⟨g, p, rfl⟩ := clock_iff.1 p₀
  · have n : u.Ends X.t := by rw [Sight.Ends, p]; trivial
    obtain ⟨w, x, φ, x', v, -⟩ := step_mark_true.1 p
    have s := next_step (e := e) (y := y) h (by simp [v])
    rw [view_ends f n, Sight.said, p, v] at s
    have k : (X.next u e y).step X.t = .stop ∨ (X.next u e y).step X.t = .levels 0 0 := by
      rw [s]
      simp only [List.cons_append, List.nil_append, step_five]
      generalize q : unmarked u.req _ = l
      rcases l with _ | ⟨b, l⟩
      · exact .inl rfl
      · obtain rfl : b = 0 := by
          have := (mem_unmarked.1 (q ▸ List.mem_cons_self)).1
          simp only [Sight.one, beq_iff_eq] at one
          omega
        rw [tail_eq]
        by_cases c : u.req.gates.length ≤ 0 <;> simp [c, Profile.short, f, bodyLong]
    rcases k with k | k
    · exact ⟨by rw [Sight.check, k], .inl (by rw [Sight.clock, k])⟩
    · exact ⟨by rw [Sight.check, k], .inr (clock_iff.2 (.inr ⟨0, k, by rw [next_sub, if_pos n]⟩))⟩
  · have n : ¬ u.Ends X.t := by rw [ends_levels p]; omega
    have k := (step_stays (e := e) (y := y) h n).trans p
    exact ⟨by rw [Sight.check, k], .inr (clock_iff.2 (.inr ⟨g, k, by rw [next_sub, if_neg n]⟩))⟩
/-- The clock of the round before. In a run of one attempt the levels follow the last Mark. -/
theorem clock_back (h : X.Grown u) (t : u.Goes X.t) (f : X.Γ.fast = false) (p₀ : (X.next u e y).clock X.t = some (a, m + 1))
    (o : m = 0 → u.one = true) : u.clock X.t = some (a, m) := by
  obtain p | ⟨g, p, q⟩ := clock_iff.1 p₀
  · omega
  by_cases n : u.Ends X.t
  · rw [next_sub, if_pos n] at q
    obtain rfl : m = 0 := by omega
    have one : u.req.attempts.length = 1 := by simpa [Sight.one] using o rfl
    obtain ⟨base, hd, w1, a', g', v, A, H⟩ := step_at' p trivial
    cases H
    obtain ⟨s1, φ, s2, φ', bs, rfl, hb, hk, -⟩ := A
    have l : (unmarked (X.next u e y).req [φ, φ']).length ≤ 1 :=
      (List.length_filter_le _ (List.range u.req.attempts.length)).trans (by rw [List.length_range, one])
    have := (List.getElem?_eq_some_iff.1 hk).1
    obtain rfl : g = 0 := by omega
    obtain rfl : a = 0 := by
      have : a < u.req.attempts.length := (mem_unmarked.1 (List.mem_of_getElem? hk)).1
      omega
    rw [blocks_zero hb, view_ends f n] at v
    have v : u.view = [.tops w1, .shifts s1, .marks φ, .shifts s2] := (List.append_inj' (s₂ := [_, _, _, _]) (t₂ := [_]) v rfl).1
    refine clock_iff.2 (.inl ⟨?_, o rfl, f, rfl, rfl⟩)
    have := t.1
    rw [Sight.step, v, step_four] at this ⊢
    split_ifs at this ⊢
    · exact absurd rfl this
    · rfl
  · rw [next_sub, if_neg n] at q
    exact clock_iff.2 (.inr ⟨g, (step_stays h n).symm.trans p, by omega⟩)
/-- The Verdict of check 1 follows Open. -/
theorem first_back (h : X.Grown u) (f : X.Γ.fast = false) (p : (X.next u e y).step X.t = .verdict .first a g) :
    u.clock X.t = some (a, X.G.levels u.one + 1) := by
  have n : u.Ends X.t := by
    by_contra n
    exact n (by rw [Sight.Ends, ← step_stays (e := e) (y := y) h n, p]; trivial)
  have v : u.view ≠ [] := fun v => by
    have := (step_tail (congrArg spot p)).length
    rw [view_ends f n, v] at this
    simp at this
  rw [next_step h v] at p
  obtain ⟨base, hd, w1, a', g', q, A, H⟩ := step_at' p trivial
  cases H with | first c =>
  rw [view_ends f n] at q
  obtain ⟨rfl, -⟩ := List.append_inj' q rfl
  have s : u.step X.t = .levels a g := by rw [Sight.step, ← u.view.append_nil]; exact A.step (.levels c)
  exact clock_iff.2 (.inr ⟨g, s, by rw [(ends_levels s).1 n]⟩)

theorem on_zero (t : X.Takes u e y) (n : ¬ u.Holds X.t a z) : e.on a z = 0 := by
  unfold Msg.on
  split_ifs with l
  · rw [← t.2.1]; exact if_neg n
  · rfl
theorem got_stays (t : X.Takes u e y) (n : ¬ u.Holds X.t a z) : (u.seen a).got z = ((X.next u e y).seen a).got z :=
  (add_zero _).symm.trans (congrArg _ (on_zero t n).symm)
theorem next_wt : ((X.next u e y).seen a).wt c =
    if (X.next u e y).level X.t c = some (a, 0) then (y.2 c).1 else (u.seen a).wt c := rfl
theorem next_z : ((X.next u e y).seen a).z c n = if u.level X.t c = some (a, n) then (y.2 c).2 else (u.seen a).z c n := rfl
/-- A round of a check leaves the rows, the weights and the earlier levels. -/
theorem same_next (h : X.Grown u) (t : X.Takes u e y) (p : u.clock X.t = some (a, m)) (l : c ≠ .long) (s : m = 0 → c = .short)
    (w : (X.next u e y).level X.t c ≠ some (a, 0)) (k : ∀ i < n, u.level X.t c ≠ some (a, i)) :
    Same c n n (u.seen a) ((X.next u e y).seen a) := by
  have f := clock_fast h p
  have short (x) : ¬ u.Holds X.t a (.plain .short x) := by
    obtain p | ⟨g, p, -⟩ := clock_iff.1 p
    · cases x <;> simp [Sight.Holds, p.1, f]
    · cases x <;> simp [Sight.Holds, p]
  have v : u.view ≠ [] := view_ne fun q => by simp [Sight.clock, q] at p
  refine ⟨rfl, rfl, rfl, rfl, rfl, (ch_eq h v a).symm, fun x => got_stays t ?_, fun x => got_stays t (short _), ?_, fun i j => ?_,
    fun i j b => got_stays t fun q => k i b q.1⟩
  · cases c
    · obtain p | ⟨g, p, -⟩ := clock_iff.1 p
      · cases s p.2.2.2.2
      · cases x <;> simp [Sight.Holds, p]
    · exact short x
    · exact absurd rfl l
  · rw [next_wt, if_neg w]
  · rw [next_z, if_neg (k i j)]
end ExactSeeds.SlotRuns.Proof.Checks
