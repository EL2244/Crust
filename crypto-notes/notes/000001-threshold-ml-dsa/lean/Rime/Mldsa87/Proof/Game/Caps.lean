import Rime.Mldsa87.Proof.Game.CapsLog
import Rime.Mldsa87.Proof.Game.Plan
open Rime.Mldsa87.MaskedForm.Model.Caps
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Model.Caps
variable {ρ : Row} {W : World ρ.n}

theorem Logs.quiet {l l' : Log ρ W} (h : Logs l l') : Caps.quiet (G := setting ρ W) l = Caps.quiet l' := by
  have e := h.same.symm
  unfold Caps.quiet
  convert e using 2 <;> (funext ⟨_, _, n⟩; cases n <;> rfl)
theorem offers_append (l l' : Log ρ W) : offers (l ++ l') = offers l + offers l' := List.countP_append
theorem room_offer {l : Log ρ W} (gid : Dig) (h : offers l < W.qOff) : (room (G := setting ρ W) l gid).offer := by
  refine decide_eq_true (lt_of_eq_of_lt ?_ h)
  exact List.countP_congr fun ⟨_, _, n⟩ _ => by cases n <;> rfl
theorem Fits.commits {k : Counts} {l : Log ρ W} (h : Fits k l) (gid : Dig) {p : Fin ρ.n × Note (setting ρ W) → Bool}
    (hp : ∀ y, p y → y.2 = .commit) : (under (G := setting ρ W) l gid).countP p ≤ k.qC :=
  (List.countP_mono_left fun y _ e => by rw [hp y e]).trans (h.2 gid).1
namespace Plan
theorem stays : Stays := fun _ _ _ g k _ _ x y _ h => fixed_leaves g (answer_over x k False y h)
theorem loses : Loses := fun _ _ _ g k _ _ weak f _ h => by
  by_contra e
  exact Bool.noConfusion (fixed_leaves g (final_over k False weak f h) true e)
theorem room' : Room := fun ρ _ W _ k _ ⟨u₁, u₂, u₃, u₄, u₅⟩ => by
  refine ⟨fun s h => (not_not.1 h).2.2, fun s j o h => ?_, fun l l' gid h => ⟨fun n w => ?_, fun n j m w => ?_, fun j S c msg w => ?_⟩⟩
  · obtain ⟨a, ⟨i, -, b, c⟩, -⟩ := not_not.1 h
    refine ⟨by simp at a; omega, ?_⟩
    rintro rfl
    obtain rfl := b.resolve_left id
    simp only [List.countP_append, List.countP_singleton, decide_true, if_true] at c
    omega
  · have a := w.1; have b := h.twice
    rw [offers_append] at a
    exact room_offer gid (by omega)
  · refine room_commit h.quiet u₄ (le_trans ?_ (w.commits gid (p := (·.2 = .commit)) fun _ => of_decide_eq_true))
    rw [under_append, List.countP_append, add_comm]
    refine Nat.add_le_add (List.countP_pos_iff.2 ⟨(j, .commit), mem_under.2 m, by simp⟩) ?_
    exact List.countP_mono_left fun ⟨_, n⟩ _ => by cases n <;> simp
  · exact room_bind h.quiet u₅ (contents_bind l gid j S c msg ▸ (w.2 gid).2)
theorem logged : Logged := fun ρ W l l' h => by
  have b := h.twice
  refine ⟨fun n => ⟨?_, ?_⟩, fun n gid j o => ⟨?_, ?_⟩, fun gid j x e => ?_⟩
  · rw [List.filter_append, List.filter_append, h.same]
  · rw [offers_append, offers_append]; omega
  · rw [List.filter_cons_of_neg (by simp), List.filter_append, List.filter_append, h.same]
  · rw [show offers ((gid, j, .offer) :: (n ++ l')) = offers (n ++ l') + 1 from List.countP_cons_of_pos rfl,
      offers_append, offers_append]; omega
  · rw [mem_under, mem_under, mem_eq h.quiet]
    rintro (rfl : x = _); exact e rfl
end Plan
end Rime.Mldsa87.MaskedForm.Model
