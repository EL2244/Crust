import Aggregate.Flat.Proof.Pure
import Refine.Flat.Proof.Game.OnDemand
import Refine.Flat.Statement.Pure
/-! # The game on the outer interface -/
noncomputable section
namespace Refine.Flat
open Aeneas Aeneas.Std Classical Common _root_.Aggregate _root_.Aggregate.Form Refine.Aggregate
open Aggregate.Flat (pureForm outer65 Request error)

variable (holds : Holds) (listed : Listed) (verifies : Verifies)
include holds listed verifies

theorem sound_pure {ν b h} {G : In → Aggregate.Reader.Val} {T : Aggregate.Flat.Addr → Aggregate.Flat.Ring.Stream}
    (hf : cells.withStreams.Frames h (both G T)) (t) :
    Sound (F := pureForm ν b) caller Play.plain h G t := fun y => by
  obtain ⟨r, e, hr⟩ := code_spec holds listed verifies hf false y
  refine ⟨_, by rw [caller, e]; exact bind_ok _ _, fun out ho => ?_⟩
  obtain ⟨pairs, hp, ho⟩ := Option.bind_eq_some_iff.1 ho
  obtain ⟨rfl, -, c⟩ := hr pairs hp
  split_ifs at ho with k
  obtain rfl := Option.some.inj ho
  refine ⟨fun _ i hi => k _ (List.mem_map.2 ⟨i, (Finset.mem_sort _).2 hi, rfl⟩), fun _ => c, fun x hx => ?_⟩
  rw [List.map_map] at hx
  exact hx

section
variable [Fintype (Slice U8)] [Fintype Block] {ν} {b : Fips204.Bound} {U : ℕ} (A : OnBytes (pureForm ν b) U Play)
/-- The relay that draws a whole function. -/
def eagerly : (pureForm ν b).Adversary U := fun pk _ _ =>
  relayed Play.plain cells (fun c => call (Sum.inl c)) (fun c => padded <$> call (Sum.inr c)) A pk
theorem eagerly_le : onBytes caller id A ≤ advantage (eagerly A).machine := by
  let i : Fintype In := inferInstance
  let _ : Fintype (pureForm ν b).proof.In := i
  exact bytes_le (F := pureForm ν b) cells (fun _ c => padded <$> call (Sum.inr c)) (fun G _ c => padded (G c))
    (fun _ _ _ => rfl) (unif_plain cells_inj cells_width _ _ _) (fun G t r => sound_pure holds listed verifies
      (Framing.frames_both (Framing.frames_patch cells_inj.left _ r)) t) A (eagerly A) fun _ _ _ => rfl
omit holds listed verifies in
theorem purely_same (pk T s) : (purely A pk T s).Same (eagerly A pk T s) := by
  unfold purely eagerly
  rw [parses]
  exact drawn _ _ _ (pureForm ν b) U Play Play.plain In _ _ cells _ _ A pk
omit holds listed verifies [Fintype (Slice U8)] in
theorem purely_hashes {n : ℕ} (h : ∀ pk, (A pk).Calls (·.isRight) n) : Hashes (purely A) n := fun pk _ _ =>
  onDemand_calls (o := (·.isRight)) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩)
    (fun _ _ => by exact ⟨le_rfl, fun _ => trivial⟩) (h pk)
end

theorem pureBound_of : PureBound := by
  intro ν b U n _ _ A hA
  refine (eagerly_le holds listed verifies A).trans ?_
  rw [← advantage_same (A := purely A) (B := eagerly A) (purely_same A)]
  exact Aggregate.Flat.pureBound.2 ν b U (purely A) n (purely_hashes A hA)

end Refine.Flat
