import MoulinHelped.Adaptive.Witness.Three
import MoulinHelped.Proof.Invariants.All
/-! # The caps are read at the end -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Witness.Caps
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Witness (trio trio_ok)

theorem key_heads (g : Correct.Tables) (s : Pair) (rng : InRange s) (hb : bits Class.c32.row s = (true, true)) :
    ∃ (xs : _) (z : Stand three) (key : KeyInfo) (c : _), Path g .init xs z ∧ z.falls = [] ∧ Holds g z key s c ∧ key.committee = 0 ∧ z.opened = [] ∧
      (∀ a ∈ heads z.w, a.2 = .keygen 0) ∧ z.w.runs.length = 3 ∧ ∀ j, ((heads z.w).map (·.1)).count j = 1 := by
  obtain ⟨T, δ, r, N, κ, wd, key, he, hl, hT, c, h0, tags, hc⟩ := MoulinHelped.Witness.Keyed.key_made g s rng hb
  obtain ⟨xs, w, sM, hp, len, tasks, hst, -, -, hfrom, -, M, I, cut⟩ := MoulinHelped.Witness.Across.key_cut he hl
  obtain ⟨ys, z, a, b, st, -, o, -⟩ := reach_three hp
  have ew : z.w.runs = w.runs.map (upPrep (G := three) (C := ∅)) := congrArg (·.1.runs) st
  have sane := MoulinHelped.Witness.More.sane_reached (trio_ok 1) ⟨xs, hp.1⟩
  obtain ⟨a₀, m₀, -, r₀⟩ := (sane.passed.2 I).1 (by rw [show w.committed = _ from cut.passed]; simp [MoulinHelped.Witness.passedAfter, MoulinHelped.Witness.Play.init, MoulinHelped.World.empty])
  obtain ⟨κ₀, k₀⟩ := Option.isSome_iff_exists.1 r₀
  have each (j : Party three) : j ∈ (heads z.w).map (·.1) := by
    obtain ⟨u, mu, -⟩ := MoulinHelped.passed _ _ w (trio_ok 1) (MoulinHelped.planned _ (trio_ok 1)) sane a₀ m₀ κ₀ k₀ j (by
      rw [(tasks a₀ m₀).1]; exact mem_sdiff.2 ⟨mem_union_left _ (by rw [show (MoulinHelped.Task.keygen 0 : MoulinHelped.Task (trio 1)).parties = univ from MoulinHelped.Witness.trio_on_zero]; exact mem_univ _), notMem_empty _⟩)
    have := List.find?_some mu
    simp only [decide_eq_true_eq] at this
    rw [heads, ew]
    exact List.mem_map.2 ⟨_, List.mem_map_of_mem (List.mem_map_of_mem (List.mem_of_find?_eq_some mu)), this.1⟩
  have l3 : z.w.runs.length = 3 := by rw [ew]; exact (List.length_map _).trans len
  refine ⟨ys, z, key.up, c, a, b, holds_up ⟨hl.home, ⟨rng, hT⟩, h0, tags, fun j v => ⟨fun m => (hfrom _ m).trans (hc j), ?_⟩⟩ (congrArg (·.2.stored) st), hl.home, o,
    fun y my => ?_, l3, ?_⟩
  · rintro rfl
    obtain ⟨v, hv⟩ := hst j (mem_sdiff.2 ⟨by rw [MoulinHelped.Witness.trio_on_zero]; exact mem_univ _, notMem_empty _⟩)
    exact ((hfrom _ hv).trans (hc j) : v = _) ▸ hv
  · rw [heads, ew] at my
    obtain ⟨_, mu, rfl⟩ := List.mem_map.1 my
    obtain ⟨u, mu', rfl⟩ := List.mem_map.1 mu
    exact congrArg (MoulinHelped.Task.up (G := three) (C := ∅)) (tasks u mu').1
  · have : ((heads z.w).map (·.1)).length = 3 := by simp [heads, l3]
    generalize (heads z.w).map (·.1) = l at each this
    obtain ⟨p, q, u, rfl⟩ := List.length_eq_three.1 this
    revert p q u; decide
theorem cappedAt_iff {z : Stand three} {F : Finset (Party three)} {i : Party three} (h : ∀ a ∈ heads z.w, a.2 = .keygen 0) (o : z.opened = [])
    (hi : (univ \ F).min = some i) : CappedAt z F ↔ ((heads z.w).map (·.1)).count i ≤ 1 := by
  let _ := Bad.of F
  have e (t : Task three) : z.w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) =
      if t.cap.1 = 0 then ((heads z.w).map (·.1)).count i else 0 := by
    rw [count_heads, List.count_eq_countP, List.countP_map]
    split
    · rename_i u
      refine List.countP_congr fun a m => ?_
      rw [u]
      simp only [h a m, Task.IsLeader, Task.holders, Task.parties, three_members, corrupt_at, hi, Task.cap, and_true, comp_apply, decide_eq_true_eq, beq_iff_eq]
      exact ⟨fun v => (Option.some.inj v).symm, fun v => congrArg some v.symm⟩
    · rename_i u
      exact List.countP_eq_zero.2 fun a m => by simp only [h a m, Task.cap, decide_eq_true_eq]; exact fun v => u v.2.symm
  refine ⟨fun c => (e (.keygen 0)).ge.trans (c.1 (.keygen 0)), fun c => ⟨fun t => (e t).le.trans ?_, by simp [o]⟩⟩
  cases t <;> simp [Task.cap, c]
theorem key_verdict {g : Correct.Tables} {z : Stand three} {no i key v s} (hy : z.s.stored[no]? = some (i, key, v)) (hi : i ∉ z.fallen)
    (hs : Box.Finds (g (Ora.a key.rho)) key.t s) (onMu : Bool) : fixed g (stock true onMu (.key no s) z) = .pure (decide z.Capped) := by
  have e : z.Counts (.key no s) ↔ z.Capped := ⟨fun c => c.1, fun c => ⟨c, fun y u => Option.some.inj (hy.symm.trans u) ▸ hi⟩⟩
  by_cases c : z.Capped
  · simp only [stock, Stand.wins, if_pos (e.2 c), adversaryWins, hy, Option.elim_some, Up.fixed_map, Up.fixed_call, PMF.pure_map, Win.Stock,
      decide_eq_true hs, decide_true, Bool.and_self, decide_eq_true c]
  · simp only [stock, Stand.wins, if_neg (mt e.1 c), Up.fixed_map, Up.fixed_pure, PMF.pure_map, Bool.false_and, decide_eq_false c]
theorem capped_none {z : Stand three} (f : z.fallen = ∅) : z.Capped ↔ CappedAt z ∅ :=
  ⟨fun c => c ∅ (empty_subset _), fun c D hD => by obtain rfl := subset_empty.1 (f ▸ hD); exact c⟩
theorem capped_one {z : Stand three} {i} (f : z.fallen = {i}) : z.Capped ↔ CappedAt z ∅ ∧ CappedAt z {i} :=
  ⟨fun c => ⟨c ∅ (empty_subset _), c {i} f.ge⟩, fun c D hD => by obtain rfl | rfl := subset_singleton_iff.1 (f ▸ hD); exacts [c.1, c.2]⟩
theorem caps_at_the_end : CapsAtTheEnd := ⟨three, three_fit, fun g s rng hb => by
  obtain ⟨xs, z, key, c, hp, h0, hk, home, o, tasks, len, once⟩ := key_heads g s rng hb
  have m : three.members key.committee = univ := home ▸ three_members
  obtain ⟨no, hno⟩ := List.getElem?_of_mem ((hk.2.2 1 (m ▸ mem_univ _) _).2 rfl)
  have f0 : z.fallen = ∅ := by rw [Stand.fallen, h0]; rfl
  let _ := Bad.of z.fallen
  have start (i : Party three) : ∃ r w, z.answer (.move (.start i (.keygen 0))) = pure (r, { z with w := w }) ∧ heads w = heads z.w ++ [(i, .keygen 0)] := by
    refine ⟨_, _, congrArg (_ <$> StateT.run · _) (if_pos ⟨⟨subset_rfl, ?_, ?_, trivial⟩, ?_, by rw [len]; decide, rfl⟩), by simp [heads, Run.send]⟩ <;>
      simp [Task.parties, Task.Enough, Setup.minBatch, three_members, corrupt_at, f0]
  have gives {w : World three} (t : ∀ a ∈ heads w, a.2 = .keygen 0) : let y : Stand three := { z with w := w }
      let n (i : Party three) := ((heads w).map (·.1)).count i
      (∀ onMu, fixed g (stock true onMu (.key no s) y) = .pure (decide (n 0 ≤ 1))) ∧
      (∀ onMu, fixed g (stock true onMu (.key no s) (y.without 0)) = .pure (decide (n 0 ≤ 1 ∧ n 1 ≤ 1))) ∧ (n 1 ≤ 1 → CappedAt (y.without 0) {0}) := by
    intro y n
    have e : heads (y.without 0).w = heads w := without_runs _ _
    have f1 : (y.without 0).fallen = {0} := by rw [without_fallen]; exact congrArg (insert 0) f0
    have a := cappedAt_iff (z := y.without 0) (F := ∅) (i := 0) (e ▸ t) o rfl
    have b := cappedAt_iff (z := y.without 0) (F := {0}) (i := 1) (e ▸ t) o rfl
    rw [e] at a b
    refine ⟨fun onMu => ?_, fun onMu => ?_, b.2⟩
    · rw [key_verdict (z := y) hno (by simp [show y.fallen = ∅ from f0]) hk.1]
      exact congrArg PMF.pure (decide_eq_decide.2 ((capped_none (z := y) f0).trans (cappedAt_iff (z := y) (i := 0) t o rfl)))
    · rw [key_verdict (z := y.without 0) hno (by rw [f1]; decide) hk.1]
      exact congrArg PMF.pure (decide_eq_decide.2 ((capped_one f1).trans (and_congr a b)))
  have more {i w} (hw : heads w = heads z.w ++ [(i, .keygen 0)]) : ∀ a ∈ heads w, a.2 = .keygen 0 := fun a u =>
    (List.mem_append.1 (hw ▸ u)).elim (tasks a) fun v => by rw [List.mem_singleton.1 v]
  obtain ⟨r, w, e, hw⟩ := start 0
  obtain ⟨r', w', e', hw'⟩ := start 1
  obtain ⟨a₀, a₁, -⟩ := gives tasks
  obtain ⟨b₀, b₁, b₂⟩ := gives (more hw)
  obtain ⟨c₀, c₁, -⟩ := gives (more hw')
  simp only [hw, hw', List.map_append, List.count_append, once] at a₀ a₁ b₀ b₁ b₂ c₀ c₁
  exact ⟨xs, z, { z with w := w }, { z with w := w' }, key, c, 0, 1, no, hp, h0, hk, by rw [m]; rfl, by rw [m]; rfl,
    ⟨_, hno, show (1 : Party three) ≠ 0 by decide, rfl⟩, a₀, a₁,
    by rw [home]; exact .cons _ _ r _ _ _ (by rw [e]; exact (PMF.mem_support_pure_iff _ _).2 rfl) (.nil _), rfl, Path.fall (may_three h0 0), b₀, b₁, b₂ (by decide),
    by rw [home]; exact .cons _ _ r' _ _ _ (by rw [e']; exact (PMF.mem_support_pure_iff _ _).2 rfl) (.nil _), rfl, Path.fall (may_three h0 0), c₀, c₁,
    fun F hF => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      obtain rfl | rfl | rfl := hF
      · exact (cappedAt_iff (z := { z with w := w' }) (i := 0) (more hw') o rfl).2 (by simp [hw', once])
      · exact (cappedAt_iff (z := { z with w := w' }) (i := 0) (more hw') o rfl).2 (by simp [hw', once])
      · exact (cappedAt_iff (z := { z with w := w' }) (i := 2) (more hw') o rfl).2 (by simp [hw', once]),
    fun u => absurd ((cappedAt_iff (z := { z with w := w', falls := [1, 0] }) (F := {0}) (i := 1) (more hw') o rfl).1 (u {0} (by simp [Stand.fallen]))) (by simp [hw', once])⟩⟩
end MoulinHelped.Adaptive.Witness.Caps
