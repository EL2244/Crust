import AllLive.Proof.Box.LateDefs
/-! # The hypothesis of a step, at one content -/
noncomputable section
namespace AllLive.Proof.Late
open Classical Common Common.Hop Function
open Finset hiding image
open scoped ENNReal
open Rime.Core.Late (prodL)
variable {r : Row} (C : Finset r.Party) (S : Finset r.Party) {β : Type}

/-- The hypothesis of a step: after it, the two laws are ordered for each reply and state. -/
def Next (F : β × Held.State r → ℝ≥0∞) (F' : β × Both r → ℝ≥0∞) : Prop :=
  ∀ y m, Inv C m → mean (lefts C m) (fun s => F (y, s)) ≤ mean (rights C S m) fun t => F' (y, t)
variable {C S} {F : β × Held.State r → ℝ≥0∞} {F' : β × Both r → ℝ≥0∞}
theorem Next.keep (H : Next C S F F') {m : Held.State r} (hm : Inv C m) (T : Inner.Cover) (y : β) :
    mean (prodL (m.contents.map (leftLaw C m.k.a.2 m.k.x))) (fun v => F (y, fill { m with set := T } v)) ≤
    mean (prodL (m.contents.map (rightLaw C m.k.a.2 m.k.x))) fun v => F' (y, rightOf C S { m with set := T } v) := by
  have := H y { m with set := T } hm
  simp only [lefts, rights, mean_map] at this; exact this
theorem Next.at (H : Next C S F F') {m : Held.State r} (hm : Inv C m) {n : ℕ} {c : Held.Content r} (hc : m.contents[n]? = some c)
    (c' : Held.Content r) (ok : Ok C c') (T : Inner.Cover) (y : β) :
    mean (leftLaw C m.k.a.2 m.k.x c') (fun b => mean (prodL (m.contents.map (leftLaw C m.k.a.2 m.k.x)))
      fun v => F (y, fill { m with set := T } (v.set n b))) ≤
    mean (rightLaw C m.k.a.2 m.k.x c') (fun b => mean (prodL (m.contents.map (rightLaw C m.k.a.2 m.k.x)))
      fun v => F' (y, rightOf C S { m with set := T } (v.set n b))) := by
  have := H y { m with contents := m.contents.set n c', set := T }
    ⟨fun d hd => (List.mem_or_eq_of_mem_set hd).elim (hm.1 d) (· ▸ ok), hm.2⟩
  simp only [lefts, rights, mean_map] at this
  rw [Rime.Core.Late.at_set _ hc, Rime.Core.Late.at_set _ hc] at this
  exact this
theorem Next.append (H : Next C S F F') {m : Held.State r} (hm : Inv C m) (c' : Held.Content r) (ok : Ok C c') (y : β) :
    mean (prodL (m.contents.map (leftLaw C m.k.a.2 m.k.x))) (fun v => mean (leftLaw C m.k.a.2 m.k.x c') fun b =>
      F (y, fill m (v ++ [b]))) ≤
    mean (prodL (m.contents.map (rightLaw C m.k.a.2 m.k.x))) fun v => mean (rightLaw C m.k.a.2 m.k.x c') fun b =>
      F' (y, rightOf C S m (v ++ [b])) := by
  have := H y { m with contents := m.contents ++ [c'] }
    ⟨fun d hd => (List.mem_append.1 hd).elim (hm.1 d) fun e => List.mem_singleton.1 e ▸ ok, hm.2⟩
  simp only [lefts, rights, mean_map, List.map_append, List.map_cons, List.map_nil, Rime.Core.Late.prodL_append] at this
  exact this
end AllLive.Proof.Late
