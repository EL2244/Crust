import ExactSeeds.Robust.Proof.SchedCover
/-! The levels and Open lie before the commit of a test that folds. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Sched
open Classical Finset Function Common Engine Relation Setup
open Shares (Rg Seat Place Product Wire)
open SeedEngine (Meets)
variable {X : Setup} {u u' u₀ v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {a a' g g' : ℕ} {z : X.G.Spot} {k k' : Check} {c : Rg}
  {w : List Reply} {r : Request X.Γ} {l : List (Refusal X.Γ)} {s : Step}

section Levels
variable (h : X.First u₀) (p : X.After u₀ v) (q : w <+: v.view) (hs : stepOn v w = .levels a g) (f : Fold v c)
include h p q hs f
/-- Each earlier value of the clock lies before a view at or after the levels. -/
theorem clock_before {i : ℕ} (o : i = 0 → v.mode = .one) (l : i ≤ v.levels + 1) (lt : w.length < v.view.length ∨ i ≤ v.sub) :
    ∃ u, X.After u₀ u ∧ TransGen X.Follows u v ∧ u.clock X.t = some (a, i) := by
  rcases i with _ | i
  · obtain ⟨r, k⟩ : ∃ r, v.key = .inl r := by
      rcases k : v.key with r | l
      · exact ⟨r, rfl⟩
      · cases (audit_mode k).symm.trans (o rfl)
    have S : Shape r w a g := step_tail (congrArg spot ((on_run k).symm.trans hs))
    have := S.length
    have := q.length_le
    obtain ⟨u, b, c, d, -⟩ := step_before (w := w.take 4) (s := .mark true) (n := 0) h p ((List.take_prefix ..).trans q)
      (by simp; omega) ((on_run k).trans S.mark) rfl le_rfl
    obtain ⟨_, _, _, _, _, _, -, -, m, -⟩ := S
    have := (run_one k).1 (o rfl)
    exact ⟨u, b, c, clock_iff.2 (.inl ⟨d, (task_eq (after_task c.to_reflTransGen)).2.2.2.1.symm.trans (o rfl), by omega, rfl⟩)⟩
  · obtain ⟨u, b, c, -, d, s⟩ := reach (s := i) h p q (by rw [hs]; exact if_neg fun n => n _ f) (by rw [hs]; exact Nat.le_of_succ_le_succ l) lt
    exact ⟨u, b, c, clock_iff.2 (.inr ⟨g, s.trans hs, by rw [d]⟩)⟩
/-- Each level lies before Open. -/
theorem level_before {i : ℕ} (l : i < (blocks v c).length) (lt : w.length < v.view.length ∨ v.levels ≤ v.sub) :
    ∃ u, X.After u₀ u ∧ TransGen X.Follows u v ∧ u.level X.t c = some (a, i) := by
  have F : (blocks v c).length ≤ v.levels + _ := (X.fits.engine.folds #v.O v.mode c f.2.1).2.2.2.1
  have F' : (blocks v c).length ≤ v.levels + 1 := by split at F <;> omega
  obtain ⟨u, b, d, s⟩ := clock_before (i := i + (v.levels + 1) - (blocks v c).length) h p q hs f
    (fun z => by
      split at F
      · exact ‹_ ∧ _›.1
      · omega) (by omega) (by omega)
  have T := after_task d.to_reflTransGen
  refine ⟨u, b, d, level_iff.2 ⟨fold_eq T ▸ f, _, s, ?_⟩⟩
  rw [← blocks_eq T, ← (task_eq T).2.2.2.2.2.2]
  omega
end Levels
theorem folded_held (h : X.First u₀) (p : X.After u₀ v) (q : v.check X.t = some (v.test k a)) (f : (v.test k a).Folds c)
    (o : v.au = true → a = 0) :
    (∀ (n : Fin X.G.deep) (m : Fin 14), (n.val < ((v.test k a).blocks c).length ∧ m.val + 2 < 2 * ((v.test k a).blocks c).getD n 0) ↔
      ∃ u, X.After u₀ u ∧ TransGen X.Follows u v ∧ u.Holds X.t a (.level v.au c n m)) ∧
    ∀ n, (v.test k a).Busy c n ↔ ∃ u, X.After u₀ u ∧ TransGen X.Follows u v ∧ u.Holds X.t a (.opened v.au c n) := by
  obtain ⟨e, w, g, r, lt, s⟩ : v.test k a = v.test .first a ∧ ∃ w g, w <+: v.view ∧ w.length < v.view.length ∧ stepOn v w = .levels a g := by
    rcases n : v.key with r | l
    · obtain ⟨k', C, e⟩ := check_at (grown_of h p) n q
      obtain rfl := folds_first n (e ▸ f)
      obtain ⟨g, t⟩ := checks_commit C (by simp)
      obtain ⟨-, b, j, s⟩ := step_commit_first ((step_run n).symm.trans t)
      exact ⟨e, b, g, by simp [j], by simp [j], (on_run n).trans s⟩
    · obtain ⟨k', a', C, -⟩ := checks_iff.1 q
      obtain rfl := o (audit_au n)
      exact ⟨test_audit n, [], 0, List.nil_prefix, by simp [(checks_audit n C).1], on_audit n⟩
  rw [e] at f ⊢
  rw [folds_iff] at f
  rw [test_blocks]
  refine ⟨fun i m => ⟨fun ⟨l, l'⟩ => ?_, fun ⟨u, _, d, l⟩ => ?_⟩, fun i => ⟨fun z => ?_, fun ⟨u, _, d, l⟩ => ?_⟩⟩
  · obtain ⟨u, b, d, j⟩ := level_before h p r s f l (.inl lt)
    exact ⟨u, b, d, holds_level.2 ⟨after_au d.to_reflTransGen, j, blocks_eq (after_task d.to_reflTransGen) ▸ l'⟩⟩
  · obtain ⟨-, l, l'⟩ := holds_level.1 l
    obtain ⟨-, j, -, l⟩ := level_iff.1 l
    rw [blocks_eq (after_task d.to_reflTransGen)]
    exact ⟨by omega, l'⟩
  · obtain ⟨u, b, d, j⟩ := clock_before h p r s f (by omega) le_rfl (.inl lt)
    have T := after_task d.to_reflTransGen
    exact ⟨u, b, d, holds_opened.2 ⟨after_au d.to_reflTransGen, (task_eq T).2.2.2.2.2.2 ▸ j, fold_eq T ▸ f,
      (busy_eq T (after_lay d.to_reflTransGen)).1 z⟩⟩
  · exact (busy_eq (after_task d.to_reflTransGen) (after_lay d.to_reflTransGen)).2 (holds_opened.1 l).2.2.2
/-- The coin of a level stays while no round holds the level. -/
theorem coin_stays {n : ℕ} (p : X.After u v) (k : ∀ w, X.After u w → TransGen X.Follows w v → w.level X.t c ≠ some (a, n)) :
    (v.seen a).z c n = (u.seen a).z c n := by
  induction p with
  | refl => rfl
  | tail p s ih =>
    obtain ⟨e, y, t, rfl⟩ := id s
    rw [next_z, if_neg (k _ p (.single s))]
    exact ih fun w a b => k w a (b.tail s)
theorem clear {au s} (h : X.Grown u) (q : u.Holds X.t a (.opened au c s)) :
    ∀ n < ((u.test .first a).blocks c).length, ¬ Meets (X.G.node c) ((u.seen a).z c n) := by
  intro n l
  rw [test_blocks] at l
  obtain ⟨u₀, f, p⟩ := id h
  obtain ⟨g, s, i⟩ := (clock_iff.1 q.2.1).resolve_left fun j => by simpa using j.2.2.2
  obtain ⟨v, b, d, j⟩ := level_before f p List.prefix_rfl s (holds_opened.1 q).2.2.1 l (.inr (by omega))
  obtain ⟨e, y, t, r⟩ := opens d
  have F : X.Follows v (X.next v e y) := ⟨e, y, t, rfl⟩
  rw [coin_stays r fun w x _ j' => ?_, next_z, if_pos j]
  · exact fun m => t.2.2 ⟨c, by simp [j], m⟩
  · obtain ⟨-, i, k, -, o⟩ := level_iff.1 j
    obtain ⟨-, i', k', -, o'⟩ := level_iff.1 j'
    have := clock_rises (grown_of f b) (.head' F x) k k'
    rw [blocks_eq (after_task (.head F x)), (task_eq (after_task (.head F x))).2.2.2.2.2.2] at o'
    omega
end ExactSeeds.Robust.Proof.Sched
