import MoulinMajority.Sealed.Adaptive.Moves.Tables.GamesLog
import MoulinMajority.Sealed.Adaptive.Moves.Proof.More
import MoulinMajority.Sealed.Adaptive.OnBytes.Tables.More
/-! # Few forks lie within the budget, in the game on bytes -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions (types)
variable {G : Setup} {T : Site} {K : MoulinMajority.Kem}

theorem running_ok {W : Gear G} (i : Party G) {s : Store G × Desk G} (h : s.2.All fun t _ => t.Ok) (o) :
    Leaves (fun y => (y.2.2.All fun t _ => t.Ok) ∧ ∀ z ∈ y.1.mark, z.1.Ok) (running W i s o) :=
  Rule.leaves_bind (leaves_first _ (leaves_via (tidy_ok (W := W) (i := i) h o).leaves _) _) fun _ u => u
theorem tested_bytes (x) (c : Config (onBytes T K G)) (h : Tested (asRead c)) : Leaves (fun y => Tested (asRead y.2)) ((modelOnBytes T K G).answer x c) := by
  cases x with
  | oracle z => exact fun _ => h
  | ideal b j => rw [Model.answer]; split_ifs <;> exact h
  | corrupt i =>
    show Tested (asRead (Prod.snd (ite ..)))
    split_ifs
    exacts [⟨h.1, fun t rid ⟨j, r, z, w, n, l, m, e⟩ => (List.mem_cons.1 m).elim nofun fun m => h.2 _ _ ⟨j, r, z, w, n, l, m, e⟩⟩, h]
  | step i run x =>
    rw [Model.answer]; split_ifs
    swap; · exact h
    intro _
    show Leaves _ (Prog.serve _ (onOracles _) _ >>= _)
    rw [OnBytes.serve_link, bind_map_left]
    refine Hop.leaves_bind (P := fun y : (Said G × List (Note (types G Unit))) × Store G × Desk G => (y.2.2.All fun t _ => t.Ok) ∧ ∀ z ∈ y.1.1.mark, z.1.Ok)
      (Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun o _ =>
        Rule.leaves_bind (leaves_via (running_ok i (h.1 i) o) _) fun _ u => u) fun y u =>
      ⟨fun j => ?_, fun t rid ⟨j, r, z, w, n, l, m, e⟩ => (List.mem_cons.1 m).elim (fun e' => ?_) fun m => h.2 _ _ ⟨j, r, z, w, n, l, m, e⟩⟩
    · by_cases e : j = i
      · subst e; simp only [asRead, update_self]; exact u.1
      · exact (congrArg (fun s : (onBytes T K G).State => s.2.All _) (@update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ e _ c.state)).mpr (h.1 j)
    · injection e' with _ _ _ e' _; exact u.2 _ (e' ▸ e)
theorem borne : Borne := fun G T K α e o A _ few y m h => by
  refine h.budget few (leaves_at (P := fun y : α × Config (onBytes T K G) => Tested (asRead y.2)) ?_ y m)
  exact fun _ _ _ => Hop.leaves_serve _ tested_bytes _ _ ⟨fun _ _ _ v => (by cases v), fun _ _ ⟨_, _, _, _, _, _, v, _⟩ => by simp [asRead] at v⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
