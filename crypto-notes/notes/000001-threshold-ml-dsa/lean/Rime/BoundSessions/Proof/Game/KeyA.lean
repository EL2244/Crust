import Rime.BoundSessions.Proof.Game.KeyBase
import Rime.BoundSessions.Proof.Game.Sessions.KeyA
namespace Rime.BoundSessions.Live
export Rime.Live (ite_bind)
end Rime.BoundSessions.Live
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model
export Rime.Model (setting)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Key

end Rime.BoundSessions.Model.Key
noncomputable section
namespace Rime.BoundSessions.Model.Key
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Live Rime.BoundSessions.Control
variable {ρ : Row} {W : World ρ.n} (g : (z : Ora (signer ρ W)) → z.Ans) (p : Description (setting ρ W)) (seed : Key) (i : Party (setting ρ W))

theorem test_bind {β : Type} (q : Prop) (f : Unit → Option β) :
    (Live.val g (test q)).bind f = if q then f () else none := by rw [val_test, ite_bind]
theorem all_bind {ι β : Type} (l : List ι) (t : ι → Y (signer ρ W) Unit) (f : Unit → Option β) :
    (Live.val g (all l t)).bind f = if ∀ a ∈ l, Live.val g (t a) = some () then f () else none := by rw [val_all, ite_bind]
theorem step_three (run rs V₁ V₂ e₁ rho sid ps mine e l) :
    (Live.val g (round ⟨true, true⟩ p seed i (.three run rs V₁ V₂ e₁ rho sid ps mine) (.three e l))).map up =
    (Live.val g (Run.step p seed i (.three run rs V₁ V₂ e₁ rho sid ps mine) (.three e l))).map dn := by
  simp only [round, Run.step, val_bind, val_H, Option.bind_some, val_pure, test_bind, val_mapM', all_bind, val_test_some]
  refine late_test ?_ (fun _ => Iff.rfl) fun x => ?_
  · simp only [forall_and]; tauto
  · simp only [Option.map_bind, comp_def]
    refine bind_eq rfl fun _ => ?_
    split <;> simp only [val_bind, val_pure, val_map, val_H, Option.bind_some, Option.map_some, Option.map_bind, comp_def] <;> rfl
theorem step_two (run rs V₁ e₁ mine e) (hk : p.keys i = hostKey g seed) (h : Signed g seed i (.two run rs V₁ e₁ mine)) :
    (Live.val g (round ⟨true, true⟩ p seed i (.two run rs V₁ e₁ mine) (.two e))).map up =
    (Live.val g (Run.step p seed i (.two run rs V₁ e₁ mine) (.two e))).map dn := by
  simp only [round, Run.step, val_bind, val_H, Option.bind_some, test_bind, all_bind, val_test_some, if_true,
    forall_const, val_expand]
  refine map_ite .rfl fun e₀ => map_ite (forall_parties i (by rw [e₀, hk]; exact h)) fun _ => map_ite .rfl fun _ => map_ite .rfl fun _ => ?_
  simp only [Option.map_bind, comp_def]
  refine bind_eq rfl fun _ => (bind_late ..).trans ?_
  iterate 3 refine bind_eq rfl fun _ => ?_
  split <;> simp only [val_bind, val_pure, val_H, Option.bind_some, Option.map_some, Option.map_bind, comp_def] <;> rfl
end Rime.BoundSessions.Model.Key
