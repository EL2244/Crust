import PremiseInstances.FoldPremiseNeeded
import Twins.UnfoldingLastStep
open Classical LazyTwins LazyTwins.Sys
namespace LazyTwins.FoldNeeded
variable {K : Type} [Fintype K] [Inhabited K] {a : Par K} {D : L (T K)}
theorem unfLast_light (h : a.ln) {u} (x : (S a).UnfLast D u) : ∃ y, a.F y = u.root := by
  induction x with
  | @mk u W z f _ ih =>
    have x : run _ (ap a _ u.id _) = _ := f.app
    unfold ap at x
    split at x
    · rw [if_pos h] at x; exact ⟨_, Option.some.inj x⟩
    · rename_i e
      obtain ⟨c, m, rfl⟩ := List.mem_map.1 (e ▸ List.mem_cons_self)
      exact Option.some.inj x ▸ ih c m
    · cases x
/-- needs_HFold for the events EvLast and the unfolding UnfLast -/
theorem needs_HFold' (ln : a.ln) (fb : ¬ a.fb) {r} (n : ∀ y, a.F y ≠ r) :
    1 - (kapRows (1 / Fintype.card K) (fun _ : Unit => 1 / Fintype.card K) (fun _ => 2) (1 / Fintype.card K) 1 19 + (19 : ℕ) * (1 / Fintype.card K)) ≤
    pr (cheat a r : P (T K) _) [] fun E => Free (S a).EvLast E ∧ ∃ u, (S a).AccBoth (b a) E u ∧ ¬ (S a).UnfLast E u := by
  refine le_trans ?_ (pr_mono (E := Free (S a).EvLast) fun o E e f => ⟨f, ?_⟩)
  · have := eventLast_le (P := cheat a r) (D0 := []) (Q := 19) (rare (K := K) (a := a) fb) trivial fun r E x D s _ =>
      (List.countP_le_length.trans s.length_le).trans (by simpa using ((cheat_tot _).ends x).2)
    rw [pr_not] at this
    linarith
  · obtain ⟨s, rfl⟩ := Option.isSome_iff_exists.1 ((cheat_tot r).ends e).1
    obtain ⟨z, c⟩ := cheat_ok e.ran
    exact ⟨_, c, fun u => let ⟨y, h⟩ := unfLast_light ln u; n y (h.trans z)⟩
end LazyTwins.FoldNeeded
#print axioms LazyTwins.FoldNeeded.needs_HFold'
