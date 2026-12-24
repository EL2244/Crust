import Ml87.Glaze.Moulin.Proof.Engine.HopJoin
import Ml87.Glaze.MoulinUnaided.Proof.Shared.Plan
-- A copy of `MoulinUnaided.Proof.Shared.HopJoin`, cut to what is used here, with no constant changed.
open _root_.Common Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Hop
open Classical Finset Function Moulin.Engine.Hop
open Common.Subgaussian (pi)
open Moulin.Engine.Hint (upto)
open scoped ENNReal
variable {G : Setup} {F : Face G} {α β σ : Type} (ν : Naming G)

structure ViewOn (s : Crs ν.N) (t : Moulin.Engine.Task G) (j : Party G) (V : Code G → ℝ≥0∞) : Prop where
  view : Hop.View (ν.str s t) j V
  task : ∀ own own', (∀ D, D.t = t → own D j = own' D j) → V own = V own'
  free : ν.name t j ∉ ν.N.C
theorem viewOn_worth (hν : ν.Ok) (h : Network G σ) (u : σ) (g : Kept G → σ → ℝ≥0∞) {D : Scene G} {j : Party G} {s : Crs ν.N}
    {π : Trapdoor ν.N} (hD : D.Ok j) (hs : D.s = ν.str (s.withTrapdoor π) D.t) :
    ViewOn ν s D.t j fun own => worth true h (D.run j own) u g := by
  have hj := (honest_of_ok hD).1
  have hC : ν.name D.t j ∉ ν.N.C := (hν.2 D.t hD.2.1).2.2.1 j hD.2.2.2.1
  refine ⟨⟨fun own own' ho => ?_, ?_, ?_, worth_flat h u g D j, fun n => ?_⟩, fun own own' ho => ?_, hC⟩
  · simp only [worth_scene_run, ho]
  · simp only [worth_scene_run, worth_quiet_bind _ _ _ (Quiet.drawn j), worth_failure, Moulin.Base.mean_const]
  · rw [worth_real, hs]; rfl
  · have hW : (ν.str (s.withTrapdoor π) D.t).W j = (ν.str s D.t).W j :=
      funext fun g => funext fun i => if_neg fun hc => hC hc.1
    rw [worth_staged h u g D j hj, hs]
    unfold stageMean stage
    simp only [hW]; rfl
  · simp only [worth_scene_run, ho D rfl]
def named (n : Party ν.N) (own : Code G) : Code G := fun D h x => if ν.name D.t h ≠ n then failure else own D h x
variable {ν} in
theorem ViewOn.named_self {s : Crs ν.N} {t : Moulin.Engine.Task G} {j : Party G} {V : Code G → ℝ≥0∞} (h : ViewOn ν s t j V)
    (own : Code G) : V (named ν (ν.name t j) own) = V own :=
  h.task _ _ fun _ hD => funext fun _ => if_neg (not_not.2 (by rw [hD]))
variable {ν} in
theorem ViewOn.named_ne {s : Crs ν.N} {t : Moulin.Engine.Task G} {j : Party G} {V : Code G → ℝ≥0∞} (h : ViewOn ν s t j V) {n : Party ν.N}
    (hn : ν.name t j ≠ n) (own : Code G) : V (named ν n own) = 0 :=
  (h.task _ _ fun _ hD => funext fun _ => if_pos (by rwa [hD])).trans h.view.fail

variable (H : Bytes → Out) (ρ : Rules G) (𝒜 : Adv F ν α) (U : Upper F) (event : α → U.σ → Prop) (i : ℕ) (back : Bool)
def valOn (s : Crs ν.N) (own : Code G) : ℝ≥0∞ := distM H (solve ν ρ 𝒜 U event i back s own) true
theorem wonOn_eq (own : Code G) :
    won ν H ρ 𝒜 U event i back own = (mean strLaw fun s => valOn ν H ρ 𝒜 U event i back s own).toReal := by
  unfold won PrM valOn
  rw [chance_bind, law_string]
theorem chance_solver (pre : β → M (Crs ν.N × Code G)) (x : β) : distM H (solver ν ρ 𝒜 U event i back pre x) true =
    mean (lawOf (askLaw H) (pre x)) fun y => valOn ν H ρ 𝒜 U event i back y.1 y.2 := chance_bind ..
def Alone : Prop := ∀ s : Crs ν.N, s.Rings →
  ∃ (σ : Type) (pre : PMF (Option (Scene G × Party G × σ))) (h : Network G σ) (g : Kept G → σ → ℝ≥0∞), (∀ a u, g a u ≤ 1) ∧
    (∀ y, some y ∈ pre.support → y.1.Ok y.2.1 ∧ ∃ π, y.1.s = ν.str (s.withTrapdoor π) y.1.t) ∧
    ∀ own, distM H (solve ν ρ 𝒜 U event i back s own) true =
      mean pre (·.elim 0 fun y => worth true h (y.1.run y.2.1 own) y.2.2 g)
variable {ν H ρ U event} (hν : ν.Ok) (hA : Alone ν H ρ 𝒜 U event i back)
include hν hA
theorem valOn_views {s : Crs ν.N} (hs : s.Rings) : ∃ (τ : Type) (pre : PMF τ) (V : τ → Code G → ℝ≥0∞),
    (∀ own, valOn ν H ρ 𝒜 U event i back s own = mean pre (V · own)) ∧
      ∀ y ∈ pre.support, V y = 0 ∨ ∃ t j, ViewOn ν s t j (V y) := by
  obtain ⟨σ, pre, h, g, -, hok, hval⟩ := hA s hs
  refine ⟨_, pre, fun t own => t.elim 0 fun y => worth true h (y.1.run y.2.1 own) y.2.2 g, hval, ?_⟩
  rintro (_ | y) ht
  · exact .inl rfl
  · obtain ⟨hD, π, hπ⟩ := hok y ht
    exact .inr ⟨_, _, viewOn_worth ν hν h y.2.2 g hD hπ⟩
theorem branchOn (A : PMF β) (T : Crs ν.N → β → Crs ν.N)
    (hT : ∀ φ, mean strLaw (fun s => mean A fun a => φ (T s a)) = mean strLaw φ) (X : Crs ν.N → β → PMF (Code G))
    (own : Code G) (h : ∀ s a t j V, ViewOn ν (T s a) t j V → mean (X s a) V = V own) :
    mean strLaw (fun s => mean A fun a => mean (X s a) (valOn ν H ρ 𝒜 U event i back (T s a))) =
      mean strLaw fun s => valOn ν H ρ 𝒜 U event i back s own := by
  have h0 := (hT fun s => if s.Rings then 0 else 1).trans
    ((mean_eq_zero_iff strLaw _).2 fun s hs => if_pos (rings_of_mem hs))
  rw [← hT fun s => valOn ν H ρ 𝒜 U event i back s own]
  refine Moulin.Base.mean_congr _ fun s hs => Moulin.Base.mean_congr _ fun a ha => ?_
  have hr : (T s a).Rings := by
    by_contra hn
    exact one_ne_zero ((if_neg hn).symm.trans ((mean_eq_zero_iff _ _).1 ((mean_eq_zero_iff _ _).1 h0 s hs) a ha))
  obtain ⟨τ, pre, V, hv, hV⟩ := valOn_views 𝒜 i back hν hA hr
  rw [hv own, funext hv, Moulin.Base.mean_comm]
  refine Moulin.Base.mean_congr _ fun y hy => ?_
  rcases hV y hy with h0 | ⟨t, j, hV⟩
  · rw [h0]; exact Moulin.Base.mean_const _ 0
  · exact h s a t j _ hV
theorem wonOn_split (own : Code G) :
    won ν H ρ 𝒜 U event i back own = ∑ n ∈ univ \ ν.N.C, won ν H ρ 𝒜 U event i back (named ν n own) := by
  simp only [wonOn_eq]
  have top (own : Code G) : mean strLaw (fun s => valOn ν H ρ 𝒜 U event i back s own) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (Moulin.Base.mean_le_one _ fun s => PMF.coe_le_one _ _)
  rw [← ENNReal.toReal_sum fun n _ => top (named ν n own), ← Moulin.Base.mean_sum]
  refine congrArg _ (Moulin.Base.mean_congr _ fun s hs => ?_)
  obtain ⟨τ, pre, V, hv, hV⟩ := valOn_views 𝒜 i back hν hA (rings_of_mem hs)
  simp only [hv]
  rw [← Moulin.Base.mean_sum]
  refine Moulin.Base.mean_congr _ fun y hy => ?_
  rcases hV y hy with h0 | ⟨t, j, hV⟩
  · simp [h0]
  · rw [sum_eq_single (ν.name t j) (fun k _ hk => hV.named_ne hk.symm own) (by simp [hV.free]), hV.named_self]
end MoulinUnaided.Engine.Shared.Hop
