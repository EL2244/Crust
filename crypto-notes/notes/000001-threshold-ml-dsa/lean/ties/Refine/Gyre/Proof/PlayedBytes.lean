import Refine.Gyre.Proof.Played
import Refine.Gyre.Statement.Standard
/-! # The game with the standard's verifier, on the code and on the specification -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Classical Common gyre Rust
open _root_.Gyre

/-- Two machines give one game if a map of states carries the runs of one to those of the other. -/
theorem onBytes_eq (p : Engine.Setup) (κ : Party.Fixed) (M M' : Party.Table → Party.Machine) (NG N : ℕ) (𝒜 : Attacker)
    (φ : ∀ g, Party.State (M g) → Party.State (M' g)) (f : ∀ g, (M g).Held → (M' g).Held)
    (run : ∀ g ids links vk, (𝒜 vk).serve (Party.answer p κ g (M' g) ids links) ⟨[], none, [], [], []⟩ =
      (fun r => (r.1, φ g r.2)) <$> (𝒜 vk).serve (Party.answer p κ g (M g) ids links) ⟨[], none, [], [], []⟩)
    (opened : ∀ g s, (φ g s).opened = s.opened) (approved : ∀ g s, (φ g s).approved = s.approved)
    (disk : ∀ g s, (φ g s).disk = s.disk.map fun x => (x.1, f g x.2)) (key : ∀ g h, (M' g).sharing (f g h) = (M g).sharing h) :
    onBytes p κ M NG N 𝒜 = onBytes p κ M' NG N 𝒜 := by
  unfold onBytes
  generalize unif Party.Table = d
  refine congrArg Env.closed.Pr (bind_same _ fun g => bind_same _ fun ids => bind_same _ fun links => ?_)
  refine bind_onto (run g ids links _) fun ⟨⟨nm, m, σ⟩, s⟩ => ?_
  simp only [Party.State.born, opened, approved, disk, List.find?_map, Function.comp_def, key]
  cases List.find? _ s.disk
  · rfl
  · simp only [Option.map_some, key]
theorem playedOnBytes_of (members : ∀ [Ext] (O : Party.Oracles), Words64 → Answers O → Members O) : PlayedOnBytes := by
  intro hW p κ X wide NG N 𝒜 _ hs hA
  refine onBytes_eq p κ _ _ NG N 𝒜 (fun g => @shadow (X g) _ wide) (fun _ => share) (fun g ids links vk => ?_) (fun g s => ?_)
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  · obtain ⟨R, S⟩ := @members (X g) (Party.oracles κ g) hW (hA g)
    exact serve_onto _ _ (@answer_onto hW p κ g (X g) wide R S hs.short ids links) (𝒜 vk) ⟨[], none, [], [], []⟩
      (@Tied.mk (X g) _ _ _ _ _ _ (fun _ h => nomatch h) (fun _ h => nomatch h) fun _ h => nomatch h)
  · simp only [Party.State.opened, shadow]
    exact congrArg List.dedup (List.flatMap_map ..)
end Refine.Gyre
