import Pingo.Game.Inner.Locks.Real
import Pingo.Game.Inner.Locks.Sim
import Pingo.Seeds.Proof.Rows

/-! # Pingo: the hop from true parts to simulated parts -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation
open scoped ENNReal
namespace Locks
open Seeds.Lock
variable {Γ : Family} {C : Finset (Party Γ)} (few : #C ≤ Γ.row.f) (key : KeyOnly.Public) (part : Parts Γ) (r : Lasting.OnLine Γ.row)
  (D : Outer Γ (Bytes × Sig)) (T : Tapes Γ) (E : Fair Γ) (H : Hid Γ)
include r

theorem real_run : mean (Common.unif (Streams Γ)) (fun t => mean (lawWith (hostAt 8 C key part) D (first T E (plant H t))) (verdict 8 key)) =
    mean ((Seeds.Lock.real (Label Γ) Γ.places Γ.row.f id).law (D.serve (front few key part) (first T E H))) (verdict 8 key) := by
  rw [Env.mean_law]
  simp only [Seeds.Lock.real, realOn, mean_map]
  refine congrArg _ (funext fun t => ?_)
  have a := law_abs (h := under (realHost t) (front few key part)) (h' := hostAt 8 C key part)
    (Inv := fun u => Tied few (first T E H).1.2.2 u.1.1.1 u.1.1.2.2 u.2) (fun u => strip (first T E H).1.2.2 t u.1)
    (fun z _ h => (real_step r z h).2) (fun z _ h => (real_step r z h).1) D (s := (first T E H, ⟨fun _ => none, fun _ => ∅⟩))
    ⟨rfl, rfl, .nil, nofun, nofun⟩
  have b := lawWith_abs (h := realHost t) (fun ρ => (id ∘ t, ρ)) (h' := (realOn Γ.places Γ.row.f (Common.unif _)).answer)
    (fun _ _ => PMF.pure_map _ _) (D.serve (front few key part) (first T E H)) ⟨fun _ => none, fun _ => ∅⟩
  refine (congrArg (mean · _) a).symm.trans (.trans ?_ (congrArg (mean · _) b))
  rw [mean_map, mean_map, mean_lawWith_serve]
  rfl

theorem sim_run : mean ((Seeds.Lock.simulated (Label Γ) Γ.places Γ.row.f).law (D.serve (front few key part) (first T E H))) (verdict 8 key) =
    mean (lawWith (hostAt 9 C key part) D (first T E H)) (verdict 9 key) := by
  rw [Env.mean_law]
  simp only [Seeds.Lock.simulated, mean_pure]
  have a := law_abs (h := under simulate (front few key part)) (h' := hostAt 9 C key part)
    (Inv := fun u => (Kept C u.1.1.1 u.1.1.2.2 ∧ Proofs C part u.1.1.1 u.1.1.2.2) ∧ Booked few (first T E H).1.2.2 u.1.1.1 u.1.1.2.2 u.2)
    Prod.fst (fun z u h v hv => ⟨?_, (sim_step r z h.1.1 h.1.2 h.2).2 v hv⟩) (fun z _ h => (sim_step r z h.1.1 h.1.2 h.2).1) D
    (s := (first T E H, ⟨fun _ => none, fun _ _ => none, fun _ => none⟩))
    ⟨⟨⟨.nil, by simp [first], nofun⟩, .nil _⟩, rfl, rfl, nofun, fun _ _ => rfl, fun _ _ => rfl, by simp [first]⟩
  · rw [← a, mean_map, mean_lawWith_serve]
    simp only [verdict, Nat.reduceLeDiff]
  · have m : (v.1, v.2.1) ∈ (hostAt 9 C key part z u.1).support := by
      rw [← (sim_step (key := key) r z h.1.1 h.1.2 h.2).1]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨v, hv, rfl⟩
    exact hostAt_keeps (I := fun l s => Kept C l s ∧ Proofs C part l s)
      (fun l s t y h u v m => ⟨h.1.keeps r u t v m, (h.2.keeps u).law t v m⟩) z _ h.1 _ m
end Locks

open scoped Locks in
theorem locks : Locks := Step.of_at (fun _ _ => by positivity) fun Γ C key part D N g fa c => by
  unfold runAt
  rw [← mean_add_const]
  refine mean_mono _ fun T _ => ?_
  rw [← mean_add_const]
  refine mean_mono _ fun E _ => ?_
  rw [Locks.mean_plant, ← mean_add_const]
  refine mean_mono _ fun H _ => ?_
  rw [Locks.real_run fa.few key part fa.row, ← Locks.sim_run fa.few key part fa.row]
  refine (mean_le_add_excess _ _ (verdict_le 8 key)).trans (add_le_add le_rfl ?_)
  refine (Seeds.Proof.lock_uniform _ (sized fa.row).half _ (Seeds.Proof.calls_serve (Locks.front_tests) c.1 _)).trans (le_of_eq ?_)
  rw [ZMod.card, mul_one, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
end Pingo.Game
