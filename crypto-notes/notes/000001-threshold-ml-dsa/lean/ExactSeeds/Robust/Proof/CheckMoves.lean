import ExactSeeds.Robust.Proof.Sched
import ExactSeeds.Robust.Proof.RulesStep
/-! How the clock of a test moves from one view to the next. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Checks
open Classical Finset Function Common Engine Setup
open Shares (Rg Seat Place Product Wire)

section Peers
variable {Γ : Profile} {G : Engine Γ} {t : Vec 6 Fq} {u v : G.Sight} {a b g m n : ℕ} {c : Rg} {k : Check} {r : Request Γ} {l : List G.Lay}
variable (u c) in
/-- The first check of the run, or the audit, folds in the ring. -/
def Bends : Prop := (u.test .first 0).Folds c
variable (u c) in
/-- The number of its levels. -/
def height : ℕ := (G.blocks #u.O u.mode c).length
theorem folds_task (h : v.task = u.task) : (v.test k a).Folds c ↔ (u.test k b).Folds c := by
  unfold Test.Folds Test.Uses Sight.test Sight.full Sight.O
  rw [h]
  cases u.task <;> rfl
theorem test_blocks : (u.test k a).blocks c = G.blocks #u.O u.mode c := by
  unfold Test.blocks Sight.test Sight.mode
  cases u.task <;> rfl
theorem test_height : ((u.test k a).blocks c).length = height u c := by rw [test_blocks, height]
theorem test_au : (u.test k a).au = u.au := by
  unfold Test.au Sight.au Sight.test Sight.mode
  cases u.task <;> rfl
theorem au_run (h : u.task = .run r l) : u.au = false := by
  simp only [Sight.au, Sight.mode, h]
  split_ifs <;> rfl
theorem au_audit {l} (h : u.task = .audit l) : u.au = true := by simp only [Sight.au, Sight.mode, h, decide_true]
theorem test_seen (i : Fin 5) : (u.test k a).seen i = u.seen (if u.au then i.val else a) := by
  rcases h : u.task with ⟨r, l⟩ | l
  · simp only [Sight.test, h, au_run h, Bool.false_eq_true, if_false]
  · simp only [Sight.test, h, au_audit h, if_true]
theorem Bends.long (f : Bends u c) : c ≠ .long := f.2.1
theorem Bends.task (f : Bends u c) (h : v.task = u.task) : Bends v c := (folds_task h).2 f
theorem Bends.short (f : Bends u c) (h : u.task = .run r l) : r.short = false := by
  have := f.1
  simp only [Sight.test, h, Sight.full, Sight.O] at this
  simp only [Request.short, Request.full, Bool.and_eq_false_imp]
  exact fun q => by simp at q this; omega
theorem step_run (h : u.task = .run r l) : u.step t = r.step (u.hints t) u.view := by simp only [Sight.step, h]
theorem one_run (h : u.mode = .one) : ∃ r l, u.task = .run r l ∧ r.attempts.length = 1 := by
  rcases q : u.task with ⟨r, l⟩ | l
  · refine ⟨r, l, rfl, by_contra fun n => ?_⟩
    simp [Sight.mode, q, n] at h
  · simp [Sight.mode, q] at h
theorem audit_levels {l} (h : u.task = .audit l) (p : u.step t = .levels a g) : a = 0 ∧ u.view = [] := by
  rcases q : u.view with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp [Sight.step, h, q] at p
  exact ⟨p.1.symm, rfl⟩
theorem audit_commit {l} (h : u.task = .audit l) (p : u.step t = .commit k a g) : k = .first ∧ a = 0 ∧ u.view.length = 1 := by
  rcases q : u.view with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp [Sight.step, h, q] at p
  exact ⟨p.1.symm, p.2.1.symm, rfl⟩

theorem clock_iff : u.clock t = some (a, m) ↔ (u.step t = .mark true ∧ u.mode = .one ∧ a = 0 ∧ m = 0) ∨
    ∃ g, u.step t = .levels a g ∧ m = u.sub + 1 := by
  unfold Sight.clock
  generalize u.step t = s
  rcases s with _ | _ | (_ | _) | _ | _ | _ | _ | _ | _ | _ <;> simp <;> tauto
theorem level_iff : u.level t c = some (a, n) ↔ ∃ m, u.clock t = some (a, m) ∧ Bends u c ∧
    u.levels + 1 ≤ m + height u c ∧ m ≤ u.levels ∧ n = m + height u c - (u.levels + 1) := by
  have f : (u.folding t).Folds c ↔ Bends u c := folds_task rfl
  have b : ((u.folding t).blocks c).length = height u c := test_height
  simp only [Sight.level,
    Option.bind_eq_some_iff, Prod.exists, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, f, b]
  exact ⟨fun ⟨_, m, p, q, r, s⟩ => ⟨m, r ▸ p, q.1, q.2.1, q.2.2, s.symm⟩, fun ⟨m, p, q, r, s, t⟩ => ⟨a, m, p, ⟨q, r, s⟩, rfl, t.symm⟩⟩
theorem folding_clock (p : u.clock t = some (a, m)) : u.folding t = u.test .first a := by rw [Sight.folding, p]; rfl
/-- The masks of a test that folds are those of the attempt on the clock. -/
theorem seen_clock (q : v.task = u.task) (p : u.clock t = some (a, m)) : (v.test k a).seen 0 = v.seen a := by
  rw [test_seen]
  rcases h : u.task with ⟨r, l⟩ | l
  · rw [au_run (q.trans h)]; rfl
  · obtain p | ⟨g, p, -⟩ := clock_iff.1 p
    · rw [p.2.2.1, au_audit (q.trans h)]; rfl
    · rw [(audit_levels h p).1, au_audit (q.trans h)]; rfl
theorem test_frame (h : v.task = u.task) : (v.test k a).T = (u.test k a).T ∧ (v.test k a).mode = (u.test k a).mode ∧
    (v.test k a).covers = (u.test k a).covers := by
  unfold Sight.test Sight.mode Sight.O
  rw [h]
  cases u.task <;> exact ⟨rfl, rfl, rfl⟩
/-- With folds each step takes a round. -/
theorem skips_nil (f : Bends u c) : u.skips t = [] := if_neg fun h => h.2 c ((folds_task rfl).2 f)
theorem ends_levels (p : u.step t = .levels a g) : u.Ends t ↔ u.sub = u.levels := by rw [Sight.Ends, p]
variable (t u) in
/-- The check and the attempt of the commit in this round. -/
def due : Option (Check × ℕ) :=
  match u.step t with
  | .commit k a _ => some (k, a)
  | .mark true => if u.full ∧ u.mode = .one then some (.early, 0) else none
  | _ => none
theorem check_eq : u.check t = (due t u).map fun p => u.test p.1 p.2 := by
  unfold Sight.check due
  generalize u.step t = s
  rcases s with _ | _ | (_ | _) | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | (dsimp only; split_ifs <;> rfl)
/-- A test that folds at its commit is the first check of a run, or the audit. -/
theorem check_folds {x} (q : u.check t = some x) (f : x.Folds c) : ∃ a g, u.step t = .commit .first a g ∧ x = u.test .first a := by
  unfold Sight.check at q
  split at q
  · rename_i k a g p
    obtain rfl := Option.some.inj q
    rcases h : u.task with ⟨r, l⟩ | l
    · have := f.1
      simp only [Sight.test, h] at this
      obtain rfl := this.2
      exact ⟨a, g, p, rfl⟩
    · obtain rfl := (audit_commit h p).1
      exact ⟨a, g, p, rfl⟩
  · split_ifs at q with w
    obtain rfl := Option.some.inj q
    obtain ⟨r, l, h, -⟩ := one_run w.2
    have := f.1
    simp [Sight.test, h] at this
  · cases q

variable (u v) in
/-- Two views stand at the same round of the same task, under the same challenges. -/
structure Peer : Prop where
  task : v.task = u.task
  view : v.view = u.view
  sub : v.sub = u.sub
  chal : ∀ a, (v.seen a).c = (u.seen a).c
section
variable (h : Peer u v)
include h
theorem Peer.step : v.step t = u.step t := by
  have : v.hints t = u.hints t := funext fun a => by rw [Sight.hints, Sight.hints, h.chal]
  rw [Sight.step, Sight.step, h.task, h.view, this]
theorem Peer.mode : v.mode = u.mode := by rw [Sight.mode, Sight.mode, h.task]
theorem Peer.online : v.O = u.O := by rw [Sight.O, Sight.O, h.task]
theorem Peer.clock : v.clock t = u.clock t := by rw [Sight.clock, Sight.clock, h.step, h.mode, h.sub]
theorem Peer.level : v.level t c = u.level t c := by
  refine Option.ext fun ⟨a, n⟩ => ?_
  have : Bends v c ↔ Bends u c := folds_task h.task
  simp only [level_iff, h.clock, this, Sight.levels, height, h.mode, h.online]
theorem Peer.skips : v.skips t = u.skips t := by
  have (c : Rg) : (v.folding t).Folds c ↔ (u.folding t).Folds c := folds_task h.task
  simp only [Sight.skips, h.step, this]
theorem Peer.due : due t v = due t u := by rw [Checks.due, Checks.due, h.step, h.mode, Sight.full, Sight.full, h.online]
theorem Peer.arm (y y') : Peer (u.arm t y) (v.arm t y') := ⟨h.task, by simp only [Sight.arm, h.view, h.skips], h.sub, h.chal⟩
end
theorem arm_wt (y) : ((u.arm t y).seen a).wt c = if (u.arm t y).level t c = some (a, 0) then (y.2 c).1 else (u.seen a).wt c := by
  rw [Peer.level (u := { u with view := u.view ++ u.skips t, prev := u.g, g := y.1, last := fun c => (y.2 c).1 }) (v := u.arm t y)
    ⟨rfl, rfl, rfl, fun _ => rfl⟩]
  rfl
end Peers

variable {X : Setup} {u : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {a g m n : ℕ} {z : X.G.Spot} {c : Rg} {k : Check}
theorem grown_next (h : X.Grown u) (t : X.Takes u e y) : X.Grown (X.next u e y) :=
  let ⟨u₀, f, p⟩ := h; ⟨u₀, f, p.tail ⟨e, y, t, rfl⟩⟩
theorem fair_grown {V : X.Vals} (h : V.Fair u) : X.Grown u := by
  induction h with
  | first f => exact ⟨_, f, .refl⟩
  | next _ t _ ih => exact grown_next ih t
theorem fair_hidden {V : X.Vals} (h : V.Fair u) : ¬ V.Hidden u := by
  cases h with
  | first _ n => exact n
  | next _ _ n => exact fun w => n (.inl w)
/-- After Top the challenges stay. -/
theorem next_chal (h : X.Grown u) (n : u.step X.t ≠ .top) (a : ℕ) : ((X.next u e y).seen a).c = (u.seen a).c := by
  change (if u.au then ((u.seen a).ct, (u.seen a).c) else X.ch u e a).2 = _
  rcases q : u.task with ⟨r, l⟩ | l
  · have k : u.key = .inl r := by rw [Sight.key, q]
    obtain ⟨x, v, p⟩ := List.exists_cons_of_ne_nil fun p : u.view = [] => n (by rw [step_run q, p]; rfl)
    have := h.chal k a
    rw [p] at this
    rw [au_run q, if_neg Bool.false_ne_true, Setup.ch, k, p]
    exact (congrArg Prod.snd this).symm
  · rw [au_audit q, if_pos rfl]
theorem next_hints (h : X.Grown u) (n : u.step X.t ≠ .top) : (X.next u e y).hints X.t = u.hints X.t :=
  funext fun a => by rw [Sight.hints, Sight.hints, next_chal h n]
theorem next_sub : (X.next u e y).sub = if u.Ends X.t then 0 else u.sub + 1 := rfl
theorem next_plain (f : Bends u c) : (X.next u e y).view = if u.Ends X.t then u.view ++ [u.said X.t e] else u.view := by
  rw [next_view, Sight.replies, skips_nil (f.task (v := u.took X.t e (X.ch u e)) rfl), List.append_nil]
  split_ifs
  · rfl
  · exact List.append_nil _
/-- A round inside a step leaves the step. -/
theorem step_stays (h : X.Grown u) (f : Bends u c) (n : ¬ u.Ends X.t) : (X.next u e y).step X.t = u.step X.t := by
  have v : u.step X.t ≠ .top := fun p => n (by rw [Sight.Ends, p]; trivial)
  rw [Sight.step, Sight.step, next_hints h v, next_plain f, if_neg n]
  rfl
/-- The round after a level holds no commit, and the clock goes on. -/
theorem clock_next (h : X.Grown u) (f : Bends u c) (p₀ : u.clock X.t = some (a, m)) (l : m ≤ u.levels) :
    (X.next u e y).check X.t = none ∧ ((X.next u e y).clock X.t = none ∨ (X.next u e y).clock X.t = some (a, m + 1)) := by
  obtain ⟨p, one, rfl, rfl⟩ | ⟨g, p, rfl⟩ := clock_iff.1 p₀
  · have n : u.Ends X.t := by rw [Sight.Ends, p]; trivial
    obtain ⟨r, l, q, one⟩ := one_run one
    obtain ⟨w, x, φ, x', v, -⟩ := step_mark_true.1 ((step_run q).symm.trans p)
    have s := step_run (u := X.next u e y) (t := X.t) q
    rw [next_plain f, if_pos n, Sight.said, p, v] at s
    have k : (X.next u e y).step X.t = .stop ∨ ∃ g, (X.next u e y).step X.t = .levels 0 g := by
      rw [s]
      simp only [List.cons_append, List.nil_append, step_five]
      generalize q' : r.unmarked _ = l
      rcases l with _ | ⟨b, l⟩
      · exact .inl rfl
      · obtain rfl : b = 0 := by
          have := (mem_unmarked.1 (q' ▸ List.mem_cons_self)).1
          omega
        rcases w : pick r (List.range r.gates.length) 0 with _ | g
        · exact .inl (tail_none w _)
        · exact .inr ⟨g, tail_head w (.levels (f.short q))⟩
    rcases k with k | ⟨g, k⟩
    · exact ⟨by rw [Sight.check, k], .inl (by rw [Sight.clock, k])⟩
    · exact ⟨by rw [Sight.check, k], .inr (clock_iff.2 (.inr ⟨g, k, by rw [next_sub, if_pos n]⟩))⟩
  · have n : ¬ u.Ends X.t := by rw [ends_levels p]; omega
    have k := (step_stays (e := e) (y := y) h f n).trans p
    exact ⟨by rw [Sight.check, k], .inr (clock_iff.2 (.inr ⟨g, k, by rw [next_sub, if_neg n]⟩))⟩
/-- The clock of the round before. In a run of one attempt the levels follow the last Mark. -/
theorem clock_back (h : X.Grown u) (t : u.Goes X.t) (f : Bends u c) (p₀ : (X.next u e y).clock X.t = some (a, m + 1))
    (o : m = 0 → u.mode = .one) : u.clock X.t = some (a, m) := by
  obtain p | ⟨g, p, q⟩ := clock_iff.1 p₀
  · omega
  by_cases n : u.Ends X.t
  · rw [next_sub, if_pos n] at q
    obtain rfl : m = 0 := by omega
    obtain ⟨r, l, q, one⟩ := one_run (o rfl)
    obtain ⟨-, w1, s1, φ, s2, φ', bs, k, rest, v, hb, hk, -⟩ := step_levels ((step_run (u := X.next u e y) q).symm.trans p)
    have l : (r.unmarked [φ, φ']).length ≤ 1 :=
      (List.length_filter_le _ (List.range r.attempts.length)).trans (by rw [List.length_range, one])
    have := (List.getElem?_eq_some_iff.1 hk).1
    obtain rfl : k = 0 := by omega
    obtain rfl : a = 0 := by
      have := (mem_unmarked.1 (List.mem_of_getElem? hk)).1
      omega
    rw [(blocks_zero hb).1, next_plain f, if_pos n] at v
    have v : u.view = [.tops w1, .shifts s1, .marks φ, .shifts s2] := (List.append_inj' (s₂ := [_, _, _, _]) (t₂ := [_]) v rfl).1
    refine clock_iff.2 (.inl ⟨?_, o rfl, rfl, rfl⟩)
    have := t.1
    rw [step_run q, v, step_four] at this ⊢
    split_ifs at this ⊢
    · exact absurd rfl this
    · rfl
  · rw [next_sub, if_neg n] at q
    exact clock_iff.2 (.inr ⟨g, (step_stays h f n).symm.trans p, by omega⟩)
/-- The commit of a test that folds follows Open. -/
theorem first_back (h : X.Grown u) (f : Bends u c) (p : (X.next u e y).step X.t = .commit .first a g) :
    u.clock X.t = some (a, u.levels + 1) := by
  have n : u.Ends X.t := by
    by_contra n
    exact n (by rw [Sight.Ends, ← step_stays (e := e) (y := y) h f n, p]; trivial)
  suffices s : ∃ g, u.step X.t = .levels a g from s.elim fun g s => clock_iff.2 (.inr ⟨g, s, by rw [(ends_levels s).1 n]⟩)
  rcases q : u.task with ⟨r, l⟩ | l
  · obtain ⟨-, v, w, s⟩ := step_commit_first ((step_run (u := X.next u e y) q).symm.trans p)
    rw [next_plain f, if_pos n] at w
    obtain ⟨rfl, -⟩ := List.append_inj' w rfl
    have top : u.step X.t ≠ .top := fun b => by
      rw [step_top.1 ((step_run q).symm.trans b)] at s
      cases s
    exact ⟨g, by rw [step_run q, ← next_hints (e := e) (y := y) h top, s]⟩
  · obtain ⟨-, rfl, w⟩ := audit_commit (u := X.next u e y) q p
    rw [next_plain f, if_pos n, List.length_append, List.length_singleton] at w
    have w : u.view = [] := List.length_eq_zero_iff.1 (by omega)
    exact ⟨0, by simp only [Sight.step, q, w]⟩

theorem on_zero (t : X.Takes u e y) (n : ¬ u.Holds X.t a z) : e.on a z = 0 := by
  unfold Msg.on
  split_ifs with l
  · rw [← t.2.1]; exact if_neg n
  · rfl
theorem got_stays (t : X.Takes u e y) (n : ¬ u.Holds X.t a z) : (u.seen a).got z = ((X.next u e y).seen a).got z :=
  (add_zero _).symm.trans (congrArg _ (on_zero t n).symm)
theorem next_wt : ((X.next u e y).seen a).wt c =
    if (X.next u e y).level X.t c = some (a, 0) then (y.2 c).1 else (u.seen a).wt c := arm_wt y
theorem next_z : ((X.next u e y).seen a).z c n = if u.level X.t c = some (a, n) then (y.2 c).2 else (u.seen a).z c n := rfl
end ExactSeeds.Robust.Proof.Checks
