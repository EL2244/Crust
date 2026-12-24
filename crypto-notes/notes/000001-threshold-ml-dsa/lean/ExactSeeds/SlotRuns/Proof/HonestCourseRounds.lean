import ExactSeeds.SlotRuns.Proof.HonestDefs
/-! Bounds on the number of rounds before a view. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Course
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof.Runs (Scene liveOf)
open scoped ENNReal
open Setup Sched
open ExactSeeds.Proof (step_at' step_early step_early_short Late Blocks Head Closed pre spot)
variable {X : Setup} {u : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {c : Rg}

theorem next_round : (X.next u e y).round = u.round + 1 := rfl
/-- The step at the end of which a round adds its reply. -/
theorem last_cases (h : X.Grown u) (n : u.Ends X.t) : u.sub = 0 ∨ (u.sub ≤ 1 ∧ (u.view.length = 1 ∨ u.view.length = 3)) ∨
    (u.sub = X.G.levels u.one ∧ 5 ≤ u.view.length ∧ ∀ e, u.said X.t e = .tick) := by
  have l := (ends h).1 n
  rcases s : u.step X.t with _ | side | _ | ⟨a, g⟩ | _ | _ | _ | _ | _ <;> rw [s] at l <;> try exact .inl l
  · refine .inr (.inl ⟨by rw [l, lastOf]; split <;> omega, ?_⟩)
    have := shift_length s
    cases side <;> simp_all
  · exact .inr (.inr ⟨l, spot_length (show spot (u.step X.t) = some (a, g) by rw [s]; rfl), fun e => by
      unfold Sight.said; rw [s]⟩)
theorem length_next (n : u.Ends X.t) : u.view.length < (X.next u e y).view.length := by rw [moves n]; simp

/-- If check 1 folds, each reply takes a round. -/
theorem length_le (h : X.Grown u) (f : X.Γ.fast = false) : u.view.length ≤ u.round := by
  refine grown_ind (I := fun u => u.view.length ≤ u.round) h (fun u i => by simp [first_view i]) fun u e y G t ih => ?_
  rw [next_round]
  by_cases n : u.Ends X.t
  · rw [moves n]
    rcases skip_cases (Γ := X.Γ) (stepOn (X.next u e y) (u.view ++ [u.said X.t e])) with j | ⟨j, -⟩ | ⟨-, a, g, j⟩
    · simpa [j] using ih
    · exact absurd (f.symm.trans j) (by decide)
    · simpa [short_eq, f] using (step_early_short j).1
  · rw [(stays G t n).1]; omega
theorem round_early (h : X.Grown u) : u.view.length ≤ 3 → u.round ≤ u.view.length + u.view.length / 2 + u.sub := by
  refine grown_ind (I := fun u => u.view.length ≤ 3 → u.round ≤ u.view.length + u.view.length / 2 + u.sub) h
    (fun u ⟨_, _, m, i⟩ _ => by rw [i]; exact Nat.zero_le _) fun u e y G t ih l => ?_
  rw [next_round, next_sub]
  split_ifs with n
  · have := length_next (e := e) (y := y) n
    have := last_cases G n
    omega
  · rw [(stays G t n).1] at l ⊢
    omega

/-! ## All rounds -/

/-- The number of replies that end the levels of a check. -/
def ticks (v : List Reply) : ℕ := v.countP fun | .tick => true | _ => false
theorem ticks_append (v w : List Reply) : ticks (v ++ w) = ticks v + ticks w := List.countP_append
theorem round_le (h : X.Grown u) :
    u.round ≤ u.view.length + min 2 (u.view.length / 2) + X.G.levels u.one * ticks u.view + u.sub := by
  refine grown_ind (I := fun u => u.round ≤ u.view.length + min 2 (u.view.length / 2) + X.G.levels u.one * ticks u.view + u.sub) h
    (fun u ⟨_, _, m, i⟩ => by rw [i]; exact Nat.zero_le _) fun u e y G t ih => ?_
  rw [next_round, next_sub, next_one]
  split_ifs with n
  · have l := length_next (e := e) (y := y) n
    have k : ticks u.view + ticks [u.said X.t e] ≤ ticks (X.next u e y).view := by
      rw [moves n, ticks_append, ticks_append]; omega
    have k' := Nat.mul_le_mul_left (X.G.levels u.one) k
    rw [mul_add] at k'
    rcases last_cases G n with s | s | ⟨s, -, s'⟩
    · omega
    · omega
    · rw [s' e, show ticks [.tick] = 1 from rfl] at k'
      omega
  · rw [(stays G t n).1]; omega
theorem blocks_le {B short w1 E as bs k} (h : Blocks B short w1 E as bs k) : bs.length ≤ 5 * k ∧ ticks bs ≤ k := by
  induction h with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | @cons _ _ blk _ _ b _ ih =>
    have : blk.length ≤ 5 ∧ ticks blk ≤ 1 := by cases b <;> cases short <;> simp [pre, ticks]
    rw [List.length_append, ticks_append]
    omega
theorem head_le {B short w E a g hd s} (h : Head B short w E a g hd s) (n : ∀ a, s ≠ .release a) :
    hd.length ≤ 5 ∧ ticks hd ≤ 1 ∧ ((∃ a g, s = .levels a g) → hd = []) := by
  cases h <;> cases short <;> simp_all [pre, ticks]
/-- A view after which the run goes on comes before the last round that the coordinator allows. -/
theorem round_lt (h : X.Grown u) (g : u.Goes X.t) : u.round < 7 + u.req.attempts.length * (X.G.levels u.one + 7) := by
  have R := round_le h
  have S := sub_le h
  by_cases l : Late (u.step X.t)
  · obtain ⟨base, hd, w1, a, i, e, ⟨x, φ, x', φ', bs, rfl, hb, hk, -⟩, H⟩ := step_at' (s := u.step X.t) rfl l
    obtain ⟨b1, b2⟩ := blocks_le hb
    obtain ⟨h1, h2, h3⟩ := head_le H g.2
    have i1 := (List.getElem?_eq_some_iff.1 hk).1
    have i2 : (unmarked u.req [φ, φ']).length ≤ u.req.attempts.length := by
      simpa [unmarked] using List.length_filter_le _ (List.range u.req.attempts.length)
    have e1 : u.view.length = 5 + bs.length + hd.length := by rw [e]; simp; omega
    have e2 : ticks u.view = ticks bs + ticks hd := by rw [e, ticks_append]; simp [ticks]
    have e3 : X.G.levels u.one * ticks hd + u.sub ≤ X.G.levels u.one := by
      by_cases c : ∃ a g, u.step X.t = .levels a g
      · obtain ⟨a, g, c'⟩ := id c
        rw [h3 c, show ticks [] = 0 from rfl]
        simpa [c', lastOf] using S
      · have : u.sub = 0 := by
          refine sub_zero h rfl ?_
          generalize u.step X.t = s at l c
          cases s <;> simp_all [lastOf, Late]
        simpa [this] using Nat.mul_le_mul_left (X.G.levels u.one) h2
    have e4 := Nat.mul_le_mul_left (X.G.levels u.one) b2
    have e5 := Nat.mul_le_mul_right (X.G.levels u.one + 7) (show i + 1 ≤ u.req.attempts.length by omega)
    rw [e2, mul_add] at R
    nlinarith [min_le_left 2 (u.view.length / 2)]
  · have key : u.view.length + u.sub ≤ 4 ∧ ticks u.view = 0 := by
      rcases step_early (s := u.step X.t) rfl l with s | ⟨v, s⟩ | ⟨_, v, s⟩ | ⟨_, _, v, s⟩ | ⟨_, _, _, v, -, s⟩ | ⟨_, _, _, _, v, -, s⟩
      · exact absurd s g.1
      all_goals
        rw [s] at S
        simp only [lastOf] at S
        rw [v]
        refine ⟨?_, rfl⟩
        first | (simp; omega) | (split at S <;> simp <;> omega)
    rw [key.2] at R
    omega
end ExactSeeds.SlotRuns.Proof.Course
