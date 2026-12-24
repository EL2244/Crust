import Refine.FrazilRobust.Proof.Safe.Served.Base
import Refine.SeedEngineFirm.Statement.Account
import Refine.Frazil.Proof.Joined.Dense.Machine
/-! # Draws on dense streams -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.FrazilRobust.Proof.Served
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.key (Group)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Refine.Frazil.Joined.Dry
variable {α β : Type}
theorem map_some {o : Option α} (f : α → β) (h : o.isSome) : (o.map f).isSome := by simpa using h
theorem bind_some {o : Option α} {f : α → Option β} (h : o.isSome) (k : ∀ a, (f a).isSome) : (o >>= f).isSome := by
  obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 h; exact k a
theorem all_some {f : α → Option β} {l : List α} (h : ∀ a ∈ l, (f a).isSome) : (l.mapM f).isSome := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons]
    exact bind_some (h a (by simp)) fun _ => bind_some (ih fun x m => h x (by simp [m])) fun _ => rfl
variable (D : Joined.Dense)
include D
theorem coined : SeedEngineFirm.Coined := fun label x _ i => have h := (D [] label x).2
  ⟨map_some _ (manyQ h _ i).isSome, map_some _ (manyShort h _ i).isSome, map_some _ (manyLarge h _ i).isSome⟩
theorem manyF_some (label x n i) : (manyF (oracle label x) n i).isSome := map_some _ (manyQ (D [] label x).2 _ i).isSome
theorem blend_some (p last y v) : (blend p last y v).isSome := map_some _ (manyF_some D ..)
theorem chi_some (p d i v) : (chi p d i v).isSome := map_some _ (manyF_some D ..)
theorem commit_some (a : Site) (g j first second μ keys) : (a.commit g j first second μ keys).isSome :=
  map_some _ (fold_some _ _ (fun _ _ _ => bind_some (manyQ (D ..).1 ..).isSome fun _ => bind_some (manyQ (D ..).1 ..).isSome fun _ => rfl) _)
theorem weights_some (x : Feud) (n) : (x.weights n).isSome := map_some _ (map_some _ (manyLarge (D [] ..).2 ..).isSome)
theorem pads_some (layer kid l j k) : (padsOn layer kid l j k).isSome := map_some _ (all_some fun b _ => by
  unfold drawnAs
  split
  · exact map_some _ (map_some _ (manyLarge (D ..).1 ..).isSome)
  split
  · exact map_some _ (manyLarge (D ..).1 ..).isSome
  · rfl)
theorem sketch_some (g y x j l ring key mask) : (sketchOf g y x j l ring key mask).isSome :=
  bind_some (pads_some D ..) fun _ => bind_some (weights_some D ..) fun _ => rfl
omit D in
theorem try_bind {x : Try α} {f : α → Try β} (h : x.run.isSome) (k : ∀ a, (f a).run.isSome) : (x >>= f).run.isSome := by
  obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 h
  have : (x >>= f).run = x.run >>= ExceptT.bindCont f := rfl
  rw [this, e]
  rcases a with _ | a
  exacts [rfl, k a]
theorem named_some (g t B b) : (namedIn g t B b).isSome := by
  unfold namedIn
  split
  · refine try_bind rfl fun _ => try_bind rfl fun ⟨_, _, _, _⟩ => try_bind rfl fun ⟨_, _, _, _, _, _⟩ => try_bind rfl fun _ =>
      try_bind (map_some _ (sketch_some D ..)) fun _ => try_bind rfl fun _ => rfl
  · rfl

end Refine.FrazilRobust.Proof.Served
