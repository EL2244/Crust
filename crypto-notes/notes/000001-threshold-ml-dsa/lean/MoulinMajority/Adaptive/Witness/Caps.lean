import MoulinMajority.Adaptive.Witness.Three
import MoulinMajority.Proof.Invariants.All
/-! # The caps are read at the end -/
noncomputable section
namespace MoulinMajority.Adaptive.Witness.Caps
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open MoulinMajority.Witness (trio trio_ok)

theorem key_heads (g : Correct.Tables) (s : Pair) (rng : InRange s) (hb : bits Class.c32.row s = (true, true)) :
    ∃ (xs : _) (z : Stand three) (key : KeyInfo) (c : _), Path g .init xs z ∧ z.falls = [] ∧ Holds g z key s c ∧ key.committee = 0 ∧ z.opened = [] ∧
      (∀ a ∈ heads z.w, a.2 = .keygen 0) ∧ z.w.runs.length = 3 ∧ ∀ j, ((heads z.w).map (·.1)).count j = 1 := by
  obtain ⟨T, δ, r, N, κ, wd, key, he, hl, hT, c, h0, hc⟩ := MoulinMajority.Witness.Keyed.key_made g s rng hb
  obtain ⟨xs, w, sM, hp, len, tasks, hst, -, -, hfrom, -, M, I, cut⟩ := MoulinMajority.Witness.Across.key_cut he hl
  obtain ⟨ys, z, a, b, st, -, o⟩ := reach_three hp
  have ew : z.w.runs = w.runs.map (upPrep (G := three) (C := ∅)) := congrArg (·.1.runs) st
  have sane := MoulinMajority.Witness.More.sane_reached (trio_ok 1) ⟨xs, hp.1⟩
  obtain ⟨a₀, m₀, -, r₀⟩ := (sane.passed.2 I).1 (by rw [show w.committed = _ from cut.passed]; simp [MoulinMajority.Witness.passedAfter, MoulinMajority.Witness.Play.init, MoulinMajority.World.empty])
  obtain ⟨κ₀, k₀⟩ := Option.isSome_iff_exists.1 r₀
  have each (j : Party three) : j ∈ (heads z.w).map (·.1) := by
    obtain ⟨u, mu, -⟩ := MoulinMajority.passed _ _ w (trio_ok 1) (MoulinMajority.planned _ (trio_ok 1)) sane a₀ m₀ κ₀ k₀ j (by
      rw [(tasks a₀ m₀).1]; exact mem_sdiff.2 ⟨mem_union_left _ (by rw [show (MoulinMajority.Task.keygen 0 : MoulinMajority.Task (trio 1)).parties = univ from MoulinMajority.Witness.trio_on_zero]; exact mem_univ _), notMem_empty _⟩)
    have := List.find?_some mu
    simp only [decide_eq_true_eq] at this
    rw [heads, ew]
    exact List.mem_map.2 ⟨_, List.mem_map_of_mem (List.mem_map_of_mem (List.mem_of_find?_eq_some mu)), this.1⟩
  have l3 : z.w.runs.length = 3 := by rw [ew]; exact (List.length_map _).trans len
  refine ⟨ys, z, key.up, c, a, b, holds_up ⟨hl.home, ⟨rng, hT⟩, h0, fun j v => ⟨fun m => (hfrom _ m).trans (hc j), ?_⟩⟩ (congrArg (·.2.stored) st), hl.home, o,
    fun y my => ?_, l3, ?_⟩
  · rintro rfl
    obtain ⟨v, hv⟩ := hst j (mem_sdiff.2 ⟨by rw [MoulinMajority.Witness.trio_on_zero]; exact mem_univ _, notMem_empty _⟩)
    exact ((hfrom _ hv).trans (hc j) : v = _) ▸ hv
  · rw [heads, ew] at my
    obtain ⟨_, mu, rfl⟩ := List.mem_map.1 my
    obtain ⟨u, mu', rfl⟩ := List.mem_map.1 mu
    exact congrArg (MoulinMajority.Task.up (G := three) (C := ∅)) (tasks u mu').1
  · have : ((heads z.w).map (·.1)).length = 3 := by simp [heads, l3]
    generalize (heads z.w).map (·.1) = l at each this
    obtain ⟨p, q, u, rfl⟩ := List.length_eq_three.1 this
    revert p q u; decide
theorem capped_iff {z : Stand three} {i : Party three} (h : ∀ a ∈ heads z.w, a.2 = .keygen 0) (o : z.opened = []) (hi : (univ \ z.fallen).min = some i) :
    z.Capped ↔ ((heads z.w).map (·.1)).count i ≤ 1 := by
  let _ := Bad.of z.fallen
  have e (t : Task three) : z.w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) =
      if t.cap.1 = 0 then ((heads z.w).map (·.1)).count i else 0 := by
    rw [count_heads, List.count_eq_countP, List.countP_map]
    split
    · rename_i u
      refine List.countP_congr fun a m => ?_
      rw [u]
      simp only [h a m, Task.IsLeader, Task.parties, three_members, corrupt_at, hi, Task.cap, and_true, comp_apply, decide_eq_true_eq, beq_iff_eq]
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
theorem caps_at_the_end : CapsAtTheEnd := ⟨three, three_fit, fun g s rng hb => by
  obtain ⟨xs, z, key, c, hp, h0, hk, home, o, tasks, len, once⟩ := key_heads g s rng hb
  have m : three.members key.committee = univ := home ▸ three_members
  obtain ⟨no, hno⟩ := List.getElem?_of_mem ((hk.2.2 1 (m ▸ mem_univ _) _).2 rfl)
  have f0 : z.fallen = ∅ := by rw [Stand.fallen, h0]; rfl
  let _ := Bad.of z.fallen
  obtain ⟨r, w, e, hw⟩ : ∃ r w, z.answer (.move (.start 0 (.keygen 0))) = pure (r, { z with w := w }) ∧ heads w = heads z.w ++ [(0, .keygen 0)] := by
    refine ⟨_, _, congrArg (_ <$> StateT.run · _) (if_pos ⟨⟨subset_rfl, ?_, ?_, trivial⟩, ?_, by rw [len]; decide, rfl⟩), by simp [heads, Run.send]⟩ <;>
      simp [Task.parties, three_members, corrupt_at, f0]
  have t' : ∀ a ∈ heads w, a.2 = .keygen 0 := fun a u => (List.mem_append.1 (hw ▸ u)).elim (tasks a) fun v => by rw [List.mem_singleton.1 v]
  have f1 : (Stand.without { z with w := w } 0).fallen = {0} := by rw [without_fallen]; exact congrArg (insert 0) f0
  refine ⟨xs, z, { z with w := w }, key, c, 0, no, hp, h0, hk, by rw [m]; rfl, ⟨_, hno, show (1 : Party three) ≠ 0 by decide, rfl⟩,
    by rw [home]; exact .cons _ _ r _ _ _ (by rw [e]; exact (PMF.mem_support_pure_iff _ _).2 rfl) (.nil _), rfl, Path.fall (may_three h0 0), fun onMu => ⟨?_, ?_, ?_⟩⟩
  · rw [key_verdict hno (by simp [f0]) hk.1, decide_eq_true ((capped_iff (i := 0) tasks o (by rw [f0]; rfl)).2 (once 0).le)]
  · rw [key_verdict (z := { z with w := w }) hno (by simp [show Stand.fallen { z with w := w } = ∅ from f0]) hk.1, decide_eq_false
      ((capped_iff (z := { z with w := w }) (i := 0) t' o (by rw [show Stand.fallen { z with w := w } = ∅ from f0]; rfl)).not.2 (by simp [hw, once]))]
  · have e : heads (Stand.without { z with w := w } 0).w = heads w := without_runs _ _
    rw [key_verdict (z := Stand.without { z with w := w } 0) hno (by rw [f1]; decide) hk.1, decide_eq_true
      ((capped_iff (z := Stand.without { z with w := w } 0) (i := 1) (e ▸ t') o (by rw [f1]; rfl)).2 (by simp [e, hw, once]))]⟩
end MoulinMajority.Adaptive.Witness.Caps
