import Refine.Glaze.Proof.Game.Laws.Words
/-! # The first and the third draw -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical MeasureTheory ProbabilityTheory
open scoped ENNReal
open Common (Bytes each unif)
open Mldsa (read)
variable {α β γ : Type}
open _root_.JointTest (Chal)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number

instance : Countable Fixed := Function.Injective.countable (f := fun x : Fixed => (x.direction, x.a, x.j, x.j')) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ e => by
  cases e; rfl

theorem law_fix (ρ : Row) (σ) : ∃ p, Law Sample.fix p ∧
    ∀ κ, (routine ρ σ).draws.listed κ = p.map fun x => ((⟨κ, fn x.a, x.j, x.j'⟩ : Entry), fn x.direction) := by
  let mk (z : List ℤ) (a b : Bytes) : Fixed := ⟨Sample.direction z, (Sample.direction z).map (roundedUp · 68), number a % 32, number b % 32⟩
  have := ((law_normal σ).many 257).bind (fun z => (Local.bytes 8 id).bind fun a => Local.bytes 8 (mk z a)) fun z _ =>
    (Law.bytes 8).bind (fun a => Local.bytes 8 (mk z a)) fun a _ => (Law.bytes 8).map (mk z a)
  refine ⟨_, this.congr (fun f i => ?_) rfl, fun κ => ?_⟩
  · unfold Sample.fix
    generalize draws (Normal.standard f) 257 i = o
    cases o <;> rfl
  rw [Common.Ladder.each_map, PMF.map_comp, PMF.bind_map, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun z => ?_)
  change (unif (ZMod 32)).bind (fun a => (unif (ZMod 32)).bind fun b => PMF.pure _) = _
  rw [← index_law]
  simp only [PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_apply]
  refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun b => congrArg PMF.pure ?_))
  refine Prod.ext (congrArg (Entry.mk κ · _ _) (funext fun e => ?_)) rfl
  have l : e.val < (Sample.direction (List.ofFn fun j => (series σ).normal (z j))).length := by
    rw [Sample.direction, List.length_map, List.length_ofFn]; exact e.isLt
  show round ((2 : ℝ) ^ 12 * (((Sample.direction (List.ofFn fun j => (series σ).normal (z j)))[e.val]! : ℤ) / 2 ^ 80)) =
    ((Sample.direction (List.ofFn fun j => (series σ).normal (z j))).map (roundedUp · 68))[e.val]!
  generalize Sample.direction _ = d at l ⊢
  rw [getElem!_pos (d.map _) _ (by simpa using l), List.getElem_map, getElem!_pos d _ l, ← round_up _ _ (by norm_num)]
  congr 1
  ring

theorem law_listed (ρ : Row) (σ κ) : HasLaw Sample.fix (fun x => ((⟨κ, fn x.a, x.j, x.j'⟩ : Entry), fn x.direction))
    ((routine ρ σ).draws.listed κ) := let ⟨_, h, e⟩ := law_fix ρ σ; h.hasLaw _ (e κ)
theorem law_scored (ρ : Row) (σ x κ g s c) : HasLaw (Score.dithered (Score.padded (inverseScale ρ) ρ.b
    (Mldsa.intProduct (.ofFn (selfAdjoint κ)) (chal c)) (latentOf g s))) id ((routine ρ σ).draws.scored x κ g c) := by
  rw [same_padded]
  refine Law.hasLaw (((law_normal σ).map fun z => roundedUp (Score.inUnits (Spec.padded ρ κ g.2 c) z) 56).congr (fun _ _ => rfl) rfl) _ ?_
  rw [PMF.map_id, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun z => round_up _ 56 (by norm_num))

end Refine.Glaze.Play
