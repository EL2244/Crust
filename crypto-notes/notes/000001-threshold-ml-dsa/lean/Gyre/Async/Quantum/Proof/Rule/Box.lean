import Gyre.Async.Proof.Approval
import Gyre.Async.Proof.Strong.Top
import Gyre.Async.Quantum.Proof.Rule.CoreStrong
import Gyre.Async.Quantum.Proof.Rule.Top
import Gyre.Async.Quantum.Statement.RuleStrong
open Gyre.Async.Circuit Gyre.Async.Coupling Common Common.Coin
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Rule.Box
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Digests Gyre.Async.Ahead Common.Ahead Classical
open scoped ENNReal
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L]

theorem engine_mark (p : Game.Setup L) (H Ex) (𝒜 : Adv L) {q b : ℕ} {x e : ℝ → ℝ} (hp : p.Ok)
    (h𝒜 : Bounded 𝒜 q b) (hR : ∀ u, Rules (𝒜 u) x e) : ∀ᶠ S in Filter.atTop,
    Common.Near (Coin.Pr (Strong.undigested p H Ex 𝒜 S) - unbound - luck p b x e) (PrH H (do
      let B ← Coin.unif Com; world (fun _ => some (opened B)) Ex (Strong.marker p H S 𝒜) Strong.marked B))
      (x (1 / 2 ^ 256)) (e (1 / 2 ^ 256)) := by
  have pos := hR (0, 0, Ex) (1 / 2 ^ 256) (by positivity)
  refine over_near p H Ex 𝒜 hp _ (fun S => Strong.marker p H S 𝒜) _ (luck_nonneg ..) pos.1 pos.2.1 fun E e0 hE => ?_
  subst e0
  obtain ⟨I₀, hI⟩ := staged_holds E H (𝒜 E.u) b x e hE (h𝒜 E.u).2 (hR E.u)
  obtain ⟨T₀, K₀, C₀, hs⟩ := Strong.prob_mark H E 𝒜
  filter_upwards [Filter.eventually_ge_atTop I₀.inputs] with S hS
  let I : Idx L := ⟨S.1.1, ∅, S.1.2.1, S.1.2.2, S.2, I₀.T ∪ T₀, I₀.K ∪ K₀, I₀.C ∪ C₀, H⟩
  have e1 := prob_runRest (E := E) (a := 𝒜 E.u) I (fun u c σ f => Strong.ending E.p u H c σ f)
    (fun ω f σ => Strong.Forged E.p E.u ω.H (E.c ω) σ f) fun ω f σ T => prob_decide _ T
  have e2 := hs I rfl Finset.subset_union_right Finset.subset_union_right Finset.subset_union_right
  have key := hI I rfl hS.1.1 hS.1.2.1 hS.1.2.2 hS.2 Finset.subset_union_left Finset.subset_union_left
    Finset.subset_union_left _ _ _ _ _ (side_mark hE)
  exact (congrArg₂ (fun l r : ℝ≥0∞ => Common.Near (l.toReal - _) r.toReal _ _) e1 e2).mpr key

attribute [local irreducible] Coin.unif Arith.box prepare Setup.sim Strong.marker routed world Ordinary.terms Strong.terms
theorem unforgeable : Unforgeable L := fun p H Ex 𝒜 q a passes x e hp hB hb hL hR => by
  have hw := (carries p 𝒜 hp hB).1 q a hb
  filter_upwards [(Rule.unforgeable.2 p H Ex 𝒜 q a passes x e hp hB hb hL hR).1,
    engine_mark p H Ex (wrap p 𝒜) hp hw (rules_wrap p hR), Strong.carried p H Ex 𝒜 hp hB] with S h e1 e2
  have k := ideal_le H Ex _ _ p.NC (Strong.marker_commits H p S (wrap p 𝒜)) (Strong.marked_terms (Ex := Ex) hw hL S)
  refine ⟨fun l hl => h.mono ?_ le_rfl, ENNReal.toReal_nonneg.trans k, near_mono (by linarith) k e1⟩
  have := Approval.fails_le p H Ex S 𝒜
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> linarith
theorem classical : Classical L := fun p _ _ _ _ _ _ _ _ h => tagged_of p h
theorem claims : Unforgeable L ∧ Classical L := ⟨unforgeable, classical⟩
end Gyre.Async.Rule.Box
