import Moulin.Proof.Majority.Roster.LoneFill
import MoulinUnaided.Proof.Whole.Crs.Start
open Common
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer
open Classical
open Common (avg)
open Shared.Gauss.Tool.Hyb (avg_map)
open MoulinUnaided.Whole.LatticeCommit (ComKeys comKeys)
open MoulinUnaided.Whole.KeyStore (numbers store upTo plant_of Only only_bind only_map only_call only_ite)
open MoulinUnaided.Whole.KeyStore.Chain (Below)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G}

def Older : Tell F (ComKeys G) Unit → Prop | .lead m => m.Keys → Below m.n m.source | _ => True
def Aged (u : Book G (ComKeys G)) : Prop :=
  ∀ c r y, u.rings.lookup c = some r → u.notes.kept.lookup (c, 1) = some y → Below u.moments.length r.source
theorem only_opens {u : Book G (ComKeys G)} (h : Aged u) (c : ℕ) : Only (Older (F := F)) (opens c u) := by
  refine only_bind (only_call trivial) fun l => ?_
  split
  · dsimp only
    refine only_ite (fun _ => trivial) ?_
    split
    · rename_i y hy
      split
      · rename_i r _ hr _
        refine only_ite (fun now => only_bind (only_call fun q => h c r y hr (by cases q.1; exact hy)) fun _ => ?_)
          (only_bind trivial fun _ => ?_) <;> exact only_map (only_ite (fun _ => only_call trivial) trivial)
      · exact only_bind trivial fun _ => only_map (only_ite (fun _ => only_call trivial) trivial)
    · trivial
  · trivial
variable {D : Finset (Fin 256)} {name : Moulin.Engine.Digest G → Moulin.Engine.Piece} {gate : ℕ → ℕ} {nb : ℕ}
theorem only_layer {u : Book G (ComKeys G)} (h : Aged u) (μ) (x : Moulin.Engine.Act (upper F)) :
    Only (Older (F := F)) (layer D name gate nb μ x u) := by
  have go (c r q o) (u : Book G (ComKeys G)) (h : Aged u) : Only (Older (F := F)) (do
      let y : Moulin.Engine.Seen G ← (call (Tell.move (.reply c r q o)) : Telling F (ComKeys G) Unit _)
      (fun z => ((y, z.1), z.2)) <$> opens c u) := only_bind (only_call trivial) fun _ => only_map (only_opens h c)
  rcases x with (((x | s) | ⟨j, t⟩ | c | _ | ⟨c, v⟩ | ⟨c, r, q, o⟩ | _) | p)
  · exact only_map (only_call trivial)
  · exact only_map (only_call trivial)
  · rw [layer]
    refine only_ite (fun _ => trivial) ?_
    split
    · refine only_bind (only_call trivial) fun _ => only_bind (only_call trivial) fun y => ?_
      split
      · exact only_bind (only_call trivial) fun _ => only_bind (only_call trivial) fun _ => fun _ => trivial
      · trivial
    · trivial
  · exact only_map (only_call trivial)
  · trivial
  · refine only_bind (only_call trivial) fun _ => ?_
    split
    · split
      · exact only_bind (only_call trivial) fun _ => trivial
      · trivial
    · trivial
  · refine only_bind (only_call trivial) fun _ => ?_
    split
    · refine only_ite (fun _ => only_map (only_call trivial)) ?_
      split
      · split
        · refine only_ite (fun _ => only_ite (fun _ => only_bind (only_call trivial) fun _ => only_bind (only_call trivial) fun _ =>
            go _ _ _ _ _ ?_) (go _ _ _ _ _ h)) (only_map (only_call trivial))
          split_ifs <;> exact h
        · exact only_map (only_call trivial)
      · exact go _ _ _ _ _ h
    · exact go _ _ _ _ _ h
  · exact only_map (only_call trivial)
  · exact only_map (only_call trivial)
attribute [local irreducible] atKeys atStore
theorem fixes : Fixes := fun G F α D name gate K ρ o A v M _ _ _ _ _ _ _ => by
  beta_reduce
  rw [stage_eq, stage_eq, upTo, at_fixed, at_fixed]
  refine plant_of (numbers D) (atKeys D name gate K ρ A)
    (fun κ k => (text D name gate K ρ 0 fun x => some <$> supply D (store D (k x) fun _ => comKeys 0)).run A) fun κ k i => ?_
  rw [text_eq, Moulin.Engine.lawM_map, avg_map, at_fixed]
end MoulinUnaided.Whole.CrsLayer
