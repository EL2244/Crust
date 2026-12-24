import Ml87.Glaze.Moulin.Proof.Engine.RedrawDefs
-- A copy of `Moulin.Proof.Engine.RedrawGateBox`, cut to what is used here, with no constant changed.
open Common Moulin.Base
noncomputable section
namespace Moulin.Engine.Redraw
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G}
  {H : Bytes → Out} {U : Upper F} {base : U.σ → Tossed G} {coins : U.σ → Tossed G → U.σ}
  {takes : Task G → U.σ → Prop}

variable (C : Ctx ρ H U base coins takes) (v : F.W) (p : Account G) (out : Option Results) (z : Secrets)
include C
theorem enters_refused {y : U.σ} (h : ¬ Passes takes p.t out y) : enters H U v (entry p out z) y = .pure (none, y) := by
  cases out with
  | none => rfl
  | some o => exact (C.law.fits v _ y).1 fun hf => h ⟨rfl, hf⟩
theorem enters_taken {y : U.σ} (h : Passes takes p.t out y) :
    ∀ r ∈ (enters H U v (entry p out z) y).support, r.1.isSome := by
  obtain ⟨o, rfl⟩ := Option.isSome_iff_exists.1 h.1
  exact (C.law.fits v _ y).2 h.2
omit p out z in
theorem enters_set (e : Option (Outputs G)) (y : U.σ) (c) :
    enters H U v e (coins y c) = (enters H U v e y).map fun r => (r.1, coins r.2 c) := by
  cases e with
  | none => simp only [enters, Option.elim_none, PMF.pure_map]
  | some e => exact C.law.enter v e y c
omit p out z in
theorem enters_coins (e : Option (Outputs G)) (y : U.σ) :
    ∀ r ∈ (enters H U v e y).support, (base r.2) = (base y) := fun r hr => by
  rw [← (C.law.set y []).2.2.1, enters_set C, PMF.mem_support_map_iff] at hr
  obtain ⟨r', -, rfl⟩ := hr
  exact (C.law.set r'.2 _).1
omit p out z in
theorem enters_joint (e : Option (Outputs G)) {y y' : U.σ} (h : Blurred U base coins y y') :
    Joint (enters H U v e y) (enters H U v e y') fun r r' => r.1 = r'.1 ∧ Blurred U base coins r.2 r'.2 := by
  obtain ⟨c, rfl, hc⟩ := h
  intro φ φ' hφ
  rw [enters_set C] at hφ ⊢
  rw [mean_map]
  exact mean_congr _ fun r hr => hφ r hr _ ((PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩)
    ⟨rfl, c, rfl, by rw [hc, enters_coins C v e y r hr]⟩

end Moulin.Engine.Redraw
