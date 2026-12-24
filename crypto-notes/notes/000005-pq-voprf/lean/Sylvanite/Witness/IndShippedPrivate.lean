import Sylvanite.Spec.Ind.ShippedExchange
/-! What the clauses of `Private` on inputs, on `stop` and on the count give for concrete states and calls. -/
open Aeneas Aeneas.Std sylvanite_bridge Function
namespace Sylvanite.Ind.Shipped.Weak
open Final hiding Bytes
open Final.Model holder
variable {Q : Type} {R : Q → Type} {M : Model Q R} {g : Config} {D Leak : Type} (h : Private g M D Leak)
include h

/-- Clients that hold one byte for each job show the same, whatever the bytes. -/
theorem bytes_unseen (shows) (one : D) (Y : Keeper M D Leak) (A : M.Adv Wire Wire.Ans Bool) (x y : ℕ → ℕ → Byte) (s) :
    Prod.fst <$> wrap (Ideal.world (g := g) shows one Y) (unshown A) (fun n => { inputs := fun c => some [[x n c]] }, s) =
      Prod.fst <$> wrap (Ideal.world (g := g) shows one Y) (unshown A) (fun n => { inputs := fun c => some [[y n c]] }, s) :=
  h.inputs _ _ _ _ _ _ _ fun _ => ⟨rfl, rfl⟩

/-- Clients with one period and count are equal after `stop`. -/
theorem stop_forgets (shows) (one : D) (Y : Keeper M D Leak) (n) (d : ℕ → Ideal g) (x : Ideal g) (s) (p : x.period = (d n).period)
    (c : x.count = (d n).count) :
    Ideal.world shows one Y (.step n .stop) (update d n x, s) = Ideal.world shows one Y (.step n .stop) (d, s) := by
  rw [h.stop, h.stop, update_self, update_idem, p, c]

/-- The count rises by one at most. It stays in calls other than Finalize, when the response passes and both writes
succeed, and when the object has used its burst. -/
theorem count_stays (d : Ideal g) (v k e goes ok c) (l : d.link v = some (some k)) :
    (d.act v k e goes ok c).count.val ≤ d.count + 1 ∧
    ((∀ j y t, c ≠ .Finalize j y t) ∨ (ok ∧ e.first.saved ∧ e.second.wrote) ∨ g.burst.val ≤ k.added d.period →
      (d.act v k e goes ok c).count.val = d.count) := by
  obtain ⟨k', up, -, a, b, -, z⟩ := h.rises d v k e goes ok c l
  have : checks c ≤ 1 := by cases c <;> simp [checks]
  refine ⟨by omega, fun o => ?_⟩
  by_contra n
  have z := z (by omega)
  rcases o with o | o | o
  · have : checks c = 0 := by cases c <;> first | rfl | exact (o _ _ _ rfl).elim
    omega
  · exact z.2 o
  · omega

end Sylvanite.Ind.Shipped.Weak
