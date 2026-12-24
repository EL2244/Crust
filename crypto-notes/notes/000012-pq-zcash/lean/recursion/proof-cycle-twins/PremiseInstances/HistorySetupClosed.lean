import PremiseInstances.HonestJointInstance
import Twins.HistorySetUp
open Classical LazyTwins LazyTwins.Sys
namespace LazyTwins.JointSetup
variable {K : Type} [Fintype K] [Inhabited K] {a : Par K}
/-- twin_verifier_history_setup, closed -/
theorem closed (c0 : ¬ a.cm 0) {W : WorldMemo (T K)} {q n : ℕ} (w : W.Bound q n) {Q : ℕ} (hQ : Q = 0 + q + n * (8 + 1)) :
    pr (W.prog ((S a).plus [H K]) (b a) ∅) [] (fun E => ¬ ((S a).AlwaysLast (((S a).plus [H K]).AccBoth (b a)) [] E ∧
      (S a).HistsLast [H K] (((S a).plus [H K]).AccBoth (b a)) [] E)) ≤
    kapRows (1 / Fintype.card K) (fun _ : Unit => 1 / Fintype.card K) (fun _ => 2) (1 / Fintype.card K) 1 Q + Q * (1 / Fintype.card K) +
      (1 : ℕ) * (Q * (1 / Fintype.card K) + Q ^ 2 * (1 / Fintype.card K) / 2) := by
  have ch : W.Cheap (S a) 8 := by
    clear w
    induction W with
    | stop => trivial
    | call _ _ ih => exact ih
    | check _ _ _ ih => exact ⟨len_ver_all (k := 8) (fun _ _ => le_of_eq rfl) _, ih⟩
  have := twin_verifier_hist_setup (su := (.ret () : P (T K) Unit)) (Sig := fun _ => S a) (k := 8) (s0 := 0) (m := 1) (εh := 1 / Fintype.card K)
    ⟨fun _ _ x => by cases x; exact nofun, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩ (fun _ => b a) (fun _ => [H K]) (fun _ => W) (by positivity)
    (fun _ => ⟨sound, soundH c0, rare, rfl, fun X m t b x => by obtain rfl := List.mem_singleton.1 m; exact (rare (a := a)).dg default, ch, w⟩)
    (fun _ _ x => by cases x; exact ⟨le_rfl, fun _ _ => nofun⟩) hQ
  rwa [pr_zero fun _ _ _ => not_not.2 keys, add_zero] at this
end LazyTwins.JointSetup
#print axioms LazyTwins.JointSetup.closed
