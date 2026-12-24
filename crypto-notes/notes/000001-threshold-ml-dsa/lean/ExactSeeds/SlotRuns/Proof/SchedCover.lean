import ExactSeeds.SlotRuns.Proof.SchedGot
/-! The rounds that lie before a check. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Sched
open Classical Finset Function Common Engine Relation Setup
open ExactSeeds.Proof hiding Holds Facts Shape.length
open SeedEngine (Meets)
variable {X : Setup} {u u' u₀ v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {a a' g g' : ℕ} {z : X.G.Spot} {k k' : Check} {c : Rg}
  {w : List Reply}

/-- The round `n` of the step at shorter replies lies before the view. -/
theorem step_before (h : X.First u₀) (p : X.After u₀ v) {s : Step} {n : ℕ} (q : w <+: v.view) (lt : w.length < v.view.length)
    (e : stepOn v w = s) (k : skipOf X.Γ s = []) (l : n ≤ lastOf X.G v.one s) :
    ∃ u, X.After u₀ u ∧ TransGen X.Follows u v ∧ u.step X.t = s ∧ u.sub = n := by
  subst e
  obtain ⟨u, a, b, -, c, d⟩ := reach h p q k l (.inl lt)
  exact ⟨u, a, b, d, c⟩
/-- A view with a check holds the replies up to Shift on the nonce. -/
theorem check_four (q : v.check X.t = some (k, a)) :
    ∃ w s φ s' rest, v.view = .tops w :: .shifts s :: .marks φ :: .shifts s' :: rest ∧ ∃ a < v.req.attempts.length, φ a = 0 := by
  rcases check_iff.1 q with ⟨g, q⟩ | ⟨q, -⟩
  · obtain ⟨w, s, φ, s', φ', rest, e, -, -, l, z, -⟩ := spot_shape (a := a) (g := g) (by rw [q]; rfl)
    exact ⟨w, s, φ, s', _, e, a, l, z⟩
  · obtain ⟨w, s, φ, s', e, z⟩ := step_mark_true.1 q
    exact ⟨w, s, φ, s', _, e, z⟩
theorem check_verdict (q : v.check X.t = some (k, a)) (n : k ≠ .early) : ∃ g, v.step X.t = .verdict k a g :=
  (check_iff.1 q).resolve_right fun q => n q.2.2.1
theorem side_of (P : Part) : ∃ side, OnSide side P := ⟨decide (P ≠ .low), by simp [OnSide]⟩

section Before
variable (h : X.First u₀) (p : X.After u₀ v) (q : v.check X.t = some (k, a))
include h p q
theorem top_before : ∃ u, X.After u₀ u ∧ TransGen X.Follows u v ∧ u.step X.t = .top := by
  obtain ⟨w, s, φ, s', rest, e, -⟩ := check_four q
  obtain ⟨u, a, b, c, -⟩ := step_before (w := []) (s := .top) (n := 0) h p List.nil_prefix (by simp [e]) rfl rfl le_rfl
  exact ⟨u, a, b, c⟩
theorem shift_before (side : Bool) {n : ℕ} (l : n ≤ if X.Γ.fast then 0 else 1) :
    ∃ u, X.After u₀ u ∧ TransGen X.Follows u v ∧ u.step X.t = .shift side ∧ u.sub = n := by
  obtain ⟨w, s, φ, s', rest, e, z⟩ := check_four q
  cases side
  · exact step_before (w := [.tops w]) h p (by simp [e]) (by simp [e]) rfl rfl l
  · exact step_before (w := [.tops w, .shifts s, .marks φ]) h p (by simp [e]) (by simp [e])
      (step_shift_true.2 ⟨w, s, φ, rfl, z⟩) rfl l
theorem mark_before (side : Bool) (l : side = true → k ≠ .early) :
    ∃ u, X.After u₀ u ∧ TransGen X.Follows u v ∧ u.step X.t = .mark side := by
  obtain ⟨w, s, φ, s', rest, e, z⟩ := check_four q
  suffices ∃ u, X.After u₀ u ∧ TransGen X.Follows u v ∧ u.step X.t = .mark side ∧ u.sub = 0 from
    let ⟨u, a, b, c, _⟩ := this; ⟨u, a, b, c⟩
  cases side
  · exact step_before (w := [.tops w, .shifts s]) h p (by simp [e]) (by simp [e]) rfl rfl le_rfl
  · obtain ⟨g, t⟩ := check_verdict q (l rfl)
    have := (spot_shape (a := a) (g := g) (by rw [t]; rfl)).length
    exact step_before (w := [.tops w, .shifts s, .marks φ, .shifts s']) h p (by simp [e]) (by simp; omega)
      (step_mark_true.2 ⟨w, s, φ, s', rfl, z⟩) rfl le_rfl
end Before
theorem low_before (h : X.First u₀) (p : X.After u₀ v) (q : v.check X.t = some (.second, a)) :
    ∃ u g, X.After u₀ u ∧ TransGen X.Follows u v ∧ u.step X.t = .low a g := by
  obtain ⟨g, t⟩ := check_verdict q (by simp)
  obtain ⟨w, V, -, e, s, -⟩ := step_second t
  obtain ⟨u, a, b, c, -⟩ := step_before (w := w) (n := 0) h p (by simp [e]) (by simp [e]) s rfl le_rfl
  exact ⟨u, g, a, b, c⟩
theorem band_before (h : X.First u₀) (p : X.After u₀ v) (q : v.check X.t = some (.third, a)) :
    ∃ u g, X.After u₀ u ∧ TransGen X.Follows u v ∧ u.step X.t = .band a g (v.seen a).doubt := by
  obtain ⟨g, t⟩ := check_verdict q (by simp)
  obtain ⟨w, V, m, w1, e, -, -, s, -⟩ := step_third t
  have r : w ++ [.low V] ++ [.pass] <+: v.view := e ▸ List.prefix_append _ _
  obtain ⟨u, a, b, c, -⟩ := step_before (n := 0) h p r (by simp [e]) s rfl le_rfl
  exact ⟨u, g, a, b, by rw [doubt_of (grown_of h p) r s]; exact c⟩
theorem fetch_before (h : X.First u₀) (p : X.After u₀ v) (q : v.check X.t = some (k, a)) {x i}
    (w : Covers (Γ := X.Γ) (X.Γ.short v.req) k .short (.fetch x i)) :
    ∃ u, X.After u₀ u ∧ TransGen X.Follows u v ∧ u.Holds X.t a (.plain .short (.fetch x i)) := by
  have act {u : X.G.Sight} (b : TransGen X.Follows u v) : u.Active a := active_back b.to_reflTransGen (check_lt q).1
  cases f : X.Γ.fast
  · obtain ⟨side, o⟩ := side_of x.1
    obtain ⟨u, a, b, c, d⟩ := shift_before h p q side (Nat.zero_le _)
    exact ⟨u, a, b, act b, by simp [c, f, d, o]⟩
  by_cases l : x.1 = .low
  · obtain ⟨u, a, b, c, -⟩ := shift_before h p q true (Nat.zero_le _)
    exact ⟨u, a, b, act b, by simp [c, f, l]⟩
  have n : k ≠ .early := by rintro rfl; exact l w
  cases o : v.one
  · obtain ⟨u, a, b, c⟩ := mark_before h p q true fun _ => n
    exact ⟨u, a, b, act b, by simp [c, f, l, ← after_one b.to_reflTransGen, o]⟩
  · cases k with
    | first =>
      obtain ⟨g, t⟩ := check_verdict q n
      have := step_first t
      simp [short_eq, f, o] at this
    | early => exact (n rfl).elim
    | second =>
      obtain ⟨u, g, a, b, c⟩ := low_before h p q
      exact ⟨u, a, b, act b, by simp [c, f, l, ← after_one b.to_reflTransGen, o]⟩
    | third => exact w.elim
theorem covered (h : X.First u₀) (p : X.After u₀ v) (q : v.check X.t = some (k, a)) {x} (w : Covers (X.Γ.short v.req) k c x) :
    (∃ u, X.After u₀ u ∧ TransGen X.Follows u v ∧ u.Holds X.t a (.plain c x)) ∨
      ∃ i, (.plain c x : X.G.Spot) = .plain .long (.band i) ∧ i ∉ (v.seen a).doubt ∧
        ∀ u, X.After u₀ u → X.After u v → ¬ u.Holds X.t a (.plain c x) := by
  have act {u : X.G.Sight} (b : TransGen X.Follows u v) : u.Active a := active_back b.to_reflTransGen (check_lt q).1
  cases c with
  | two =>
    left
    cases x with
    | top j i =>
      obtain ⟨u, a, b, c⟩ := top_before h p q
      exact ⟨u, a, b, c, act b⟩
    | mark x =>
      obtain ⟨side, o⟩ := side_of x.1
      obtain ⟨u, a, b, c⟩ := mark_before h p q side (by rintro rfl rfl; simpa using Iff.mp o w)
      exact ⟨u, a, b, act b, side, c, o⟩
  | short =>
    left
    cases x with
    | fetch x i => exact fetch_before h p q w
    | shift x =>
      obtain ⟨side, o⟩ := side_of x.1
      obtain ⟨u, a, b, c, d⟩ := shift_before h p q side le_rfl
      exact ⟨u, a, b, act b, by cases f : X.Γ.fast <;> simp [d, f], side, c, o⟩
  | long =>
    cases x with
    | low i =>
      obtain rfl : k = .second := by cases k <;> first | rfl | exact w.elim
      obtain ⟨u, g, a, b, c⟩ := low_before h p q
      exact .inl ⟨u, a, b, g, c⟩
    | band i =>
      obtain rfl : k = .third := by cases k <;> first | rfl | exact w.elim
      by_cases m : i ∈ (v.seen a).doubt
      · obtain ⟨u, g, a, b, c⟩ := band_before h p q
        exact .inl ⟨u, a, b, g, _, c, m⟩
      · refine .inr ⟨i, rfl, m, fun u a b ⟨g, D, c, d⟩ => m ?_⟩
        rwa [doubt_of (grown_of h p) (after_view b) ((step_on (grown_of h a) b).symm.trans c)]
    | release i => cases k <;> exact w.elim

/-! ## The levels -/

theorem first_back {Γ : Profile} {r : RunReq Γ.N} {E : ℕ → Vec 6 ℤ} (h : step Γ r E w = .verdict .first a g) :
    ∃ b, w = b ++ [.tick] ∧ step Γ r E b = .levels a g := by
  obtain ⟨base, hd, w1, a', g', rfl, A, H⟩ := step_at' h trivial
  cases H with | first c => exact ⟨base, rfl, by simpa using A.step (.levels c)⟩
section Levels
variable (h : X.First u₀) (p : X.After u₀ v) (q : w <+: v.view) (hs : stepOn v w = .levels a g) (f : X.Γ.fast = false)
include h p q hs f
/-- Each earlier value of the clock lies before a view at or after the levels. -/
theorem clock_before {i : ℕ} (o : i = 0 → v.one = true) (l : i ≤ X.G.levels v.one + 1) (lt : w.length < v.view.length ∨ i ≤ v.sub) :
    ∃ u, X.After u₀ u ∧ TransGen X.Follows u v ∧ u.clock X.t = some (a, i) := by
  rcases i with _ | i
  · have S : Shape X.Γ v.req w a g := step_tail (congrArg spot hs)
    have := S.length
    have := q.length_le
    obtain ⟨u, b, c, d, -⟩ := step_before (w := w.take 4) (s := .mark true) (n := 0) h p ((List.take_prefix ..).trans q)
      (by simp; omega) S.mark rfl le_rfl
    obtain ⟨_, _, _, _, _, _, -, -, -, m, -⟩ := S
    have := one_iff.1 (o rfl)
    exact ⟨u, b, c, clock_iff.2 (.inl ⟨d, (after_one c.to_reflTransGen).symm.trans (o rfl), f, by omega, rfl⟩)⟩
  · obtain ⟨u, b, c, -, d, s⟩ := reach (s := i) h p q (by simp [hs, skipOf, f]) (by rw [hs]; exact Nat.le_of_succ_le_succ l) lt
    exact ⟨u, b, c, clock_iff.2 (.inr ⟨g, s.trans hs, by rw [d]⟩)⟩
/-- Each level lies before Open. -/
theorem level_before (n : c ≠ .long) {i : ℕ} (l : i < (X.G.blocks v.one c).length)
    (lt : w.length < v.view.length ∨ X.G.levels v.one ≤ v.sub) :
    ∃ u, X.After u₀ u ∧ TransGen X.Follows u v ∧ u.level X.t c = some (a, i) := by
  have F := (X.fits.engine.folds f v.one c n).2.2.2.1
  have F' : (X.G.blocks v.one c).length ≤ X.G.levels v.one + 1 := by split at F <;> omega
  obtain ⟨u, b, d, s⟩ := clock_before (i := i + (X.G.levels v.one + 1) - (X.G.blocks v.one c).length) h p q hs f
    (fun z => by
      split at F
      · exact ‹_ ∧ _›.1
      · omega) (by omega) (by omega)
  refine ⟨u, b, d, level_iff.2 ⟨n, _, s, ?_⟩⟩
  rw [← after_one d.to_reflTransGen]
  omega
end Levels
theorem folded_held (h : X.First u₀) (p : X.After u₀ v) (q : v.check X.t = some (k, a)) (f : Folds X.Γ k c) :
    (∀ (n : Fin X.G.deep) (m : Fin 14), (n.val < (X.G.blocks v.one c).length ∧ m.val + 2 < 2 * (X.G.blocks v.one c).getD n 0) ↔
      ∃ u, X.After u₀ u ∧ TransGen X.Follows u v ∧ u.Holds X.t a (.level c n m)) ∧
    ∀ n, (v.seen a).lay.1.Busy X.Γ.σ c n ↔ ∃ u, X.After u₀ u ∧ TransGen X.Follows u v ∧ u.Holds X.t a (.opened c n) := by
  obtain ⟨f, rfl, n⟩ := f
  obtain ⟨g, t⟩ := check_verdict q (by simp)
  obtain ⟨w, e, s⟩ := first_back t
  have r : w <+: v.view := e ▸ List.prefix_append _ _
  have lt : w.length < v.view.length := by simp [e]
  refine ⟨fun i m => ⟨fun ⟨l, l'⟩ => ?_, fun ⟨u, _, d, l, l'⟩ => ?_⟩, fun i => ⟨fun z => ?_, fun ⟨u, _, d, l⟩ => ?_⟩⟩
  · obtain ⟨u, b, d, j⟩ := level_before h p r s f n l (.inl lt)
    exact ⟨u, b, d, j, by rwa [← after_one d.to_reflTransGen]⟩
  · obtain ⟨-, j, -, l⟩ := level_iff.1 l
    rw [after_one d.to_reflTransGen]
    exact ⟨by omega, l'⟩
  · obtain ⟨u, b, d, j⟩ := clock_before h p r s f (by omega) le_rfl (.inl lt)
    exact ⟨u, b, d, n, by rwa [← after_one d.to_reflTransGen], by rwa [← after_lay d.to_reflTransGen]⟩
  · rw [after_lay d.to_reflTransGen]; exact l.2.2
/-- The coin of a level stays while no round holds the level. -/
theorem coin_stays {n : ℕ} (p : X.After u v) (k : ∀ w, X.After u w → TransGen X.Follows w v → w.level X.t c ≠ some (a, n)) :
    (v.seen a).z c n = (u.seen a).z c n := by
  induction p with
  | refl => rfl
  | tail p s ih =>
    obtain ⟨e, y, t, rfl⟩ := id s
    rw [next_z, if_neg (k _ p (.single s))]
    exact ih fun w a b => k w a (b.tail s)
theorem clear {s} (h : X.Grown u) (q : u.Holds X.t a (.opened c s)) :
    ∀ n < (X.G.blocks u.one c).length, ¬ Meets (X.G.node c) ((u.seen a).z c n) := by
  intro n l
  obtain ⟨u₀, f, p⟩ := id h
  obtain ⟨g, s, i⟩ := (clock_iff.1 q.2.1).resolve_left fun j => by simpa using j.2.2.2.2
  obtain ⟨v, b, d, j⟩ := level_before f p List.prefix_rfl s (levels_slow h s) q.1 l (.inr (by omega))
  obtain ⟨e, y, t, r⟩ := opens d
  have F : X.Follows v (X.next v e y) := ⟨e, y, t, rfl⟩
  rw [coin_stays r fun w x _ j' => ?_, next_z, if_pos j]
  · exact fun m => t.2.2 ⟨c, by simp [j], m⟩
  · obtain ⟨-, i, k, -, o⟩ := level_iff.1 j
    obtain ⟨-, i', k', -, o'⟩ := level_iff.1 j'
    have := clock_rises (grown_of f b) (.head' F x) k k'
    rw [after_one (.head F x)] at o'
    omega
end ExactSeeds.SlotRuns.Proof.Sched
