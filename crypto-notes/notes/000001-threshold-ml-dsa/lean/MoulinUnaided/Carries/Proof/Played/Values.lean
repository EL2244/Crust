import MoulinUnaided.Carries.Proof.Played.ValuesKeyed
import MoulinUnaided.Proof.Played.Values
/-! # What the engine's runs on the path hand to the three parties -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.OneKey.Played
open Common Common.Threshold Moulin Finset Classical Function MoulinUnaided.Joined
open Moulin.Engine (Outputs scene)
open MoulinUnaided.Layout (unlisted)
open MoulinUnaided.Witness (mem_bind mem_map mem_pure mem_unif mem_each zero_dither)
open _root_.MoulinUnaided.Joined.Path (Tried extra_mem)
open Moulin.Proof.Wit (entryOf MadeAt TriedZero padded_runC padded_run_keyedC pathString keyedString)

variable {e : Outputs G₃} (v : Entry)
variable {E : Outputs G₃}
attribute [local irreducible] handed in
theorem values_ofC {str s} (run : ∀ t : Job trio {2} 256, t.Ok → Layout.kindOf t ∈ [Layout.Kind.keygen, .batch 1] → ∀ r,
    (rules 4 : Engine.Rules G₃).lay t = (Layout.placing (Layout.kindOf t)).layout (Layout.kindOf t) r t.to → let D := scene (rules 4) str t
    EngineWire.Played.EndsC D fun a out => (∀ j, t = ⟨.make j⟩ → r = ((box trio {2} 256).cls j).row →
      MadeAt (G := box trio {2} 256) (entryOf (G := box trio {2} 256) D a out) j s) ∧
      ∀ P j no, t = ⟨.batch P j no 4⟩ → TriedZero (G := box trio {2} 256) (entryOf (G := box trio {2} 256) D a out) P r) : ValuesC str s := by
  refine ⟨fun v hv => ?_, fun old v hv => ?_⟩
  · obtain ⟨a, out, m, o, M, -⟩ := run made made_ok (by simp [Layout.kindOf]) (rowOf .large) rfl v hv
    refine ⟨a, out, m, o, fun e he w A => ?_⟩
    have c {j : Fin 3} (h : j ≠ 2) : j ∈ G₃.on 0 \ G₃.C := mem_sdiff.2 ⟨on_eq ▸ mem_univ _, clean h⟩
    have := keyed w he.1 he.2.1 (fun j h => ⟨(he.2.2.1 j (c h)).1, (he.2.2.1 j (c h)).2, he.2.2.2 j (c h)⟩) (M 0 rfl rfl) A
    rwa [mine, Option.bind_some, o 2 (show 2 ∈ G₃.on 0 from on_eq ▸ mem_univ _)]
  · obtain ⟨a, out, m, o, -, M⟩ := run (loaded old) (loaded_ok old) (by simp [Layout.kindOf]) (rowOf .small) rfl v hv
    refine ⟨a, out, m, o, fun e he x sid => tried x sid he.1 ?_⟩
    obtain ⟨y, k, α, mw, n, sum, r⟩ := M _ 0 old rfl
    refine ⟨y, k, α, mw, n, fun u => (sum_congr rfl fun j hj => ?_).trans (sum u), he.2.1 ▸ r⟩
    exact congrArg (unlisted · u) (he.2.2.1 j (mem_sdiff.2 ⟨hj, clean (by rintro rfl; exact absurd hj (by decide))⟩)).1
theorem valuesC : ValuesC (pathString (box trio {2} 256)) 0 :=
  values_ofC fun _ ht hk _ hρ => padded_runC (G := box trio {2} 256) (box_ok trio_ok) (setup_ok trio_ok) ht hk hρ
theorem values_keyedC : ValuesC (keyedString (box trio {2} 256)) Box.Wit.key1 :=
  values_ofC fun _ ht hk _ hρ => padded_run_keyedC (G := box trio {2} 256) (box_ok trio_ok) (setup_ok trio_ok) ht hk hρ
end MoulinUnaided.OneKey.Played
