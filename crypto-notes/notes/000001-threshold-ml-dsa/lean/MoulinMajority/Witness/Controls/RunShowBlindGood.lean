import MoulinMajority.Witness.Controls.RunShowWalkSwap
noncomputable section
namespace MoulinMajority.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

abbrev setV {α : Type} (v : Moulin.Fp) (y : α × (U1 G3).σ) : α × (U1 G3).σ := (y.1, ((some v, y.2.2) : (U1 G3).σ))

def Good {α : Type} (f : StateT (U1 G3).σ PMF α) : Prop :=
  (∀ v b, f ((some v, b) : (U1 G3).σ) = (f ((some 0, b) : (U1 G3).σ)).map (setV v)) ∧
  ∀ b, ∀ y ∈ (f ((some 0, b) : (U1 G3).σ)).support, y.2.1 = some 0 ∧ (b = true → y.2.2 = true)

theorem good_pure {α : Type} (a : α) : Good (pure a : StateT (U1 G3).σ PMF α) := by
  refine ⟨fun v b => ?_, fun b y hy => ?_⟩
  · show PMF.pure _ = PMF.map _ (PMF.pure _)
    rw [PMF.pure_map]
  · change y ∈ (PMF.pure (a, ((some 0, b) : (U1 G3).σ))).support at hy
    erw [PMF.mem_support_pure_iff] at hy
    subst hy; exact ⟨rfl, id⟩

theorem good_bind {α β : Type} {f : StateT (U1 G3).σ PMF α} {k : α → StateT (U1 G3).σ PMF β} (hf : Good f)
    (hk : ∀ a, Good (k a)) : Good (f >>= k) := by
  have e (s : (U1 G3).σ) : (f >>= k) s = (f s).bind fun y => k y.1 y.2 := rfl
  refine ⟨fun v b => ?_, fun b y hy => ?_⟩
  · erw [e, e, hf.1 v b, PMF.bind_map, PMF.map_bind]
    refine bind_congr_supp _ _ _ fun y hy => ?_
    obtain ⟨h1, -⟩ := hf.2 b y hy
    have hy2 : y.2 = ((some 0, y.2.2) : (U1 G3).σ) := Prod.ext h1 rfl
    show k y.1 ((some v, y.2.2) : (U1 G3).σ) = _
    rw [(hk y.1).1 v y.2.2, hy2]
  · erw [e, PMF.mem_support_bind_iff] at hy
    obtain ⟨z, hz, hy⟩ := hy
    obtain ⟨h1, h2⟩ := hf.2 b z hz
    have hz2 : z.2 = ((some 0, z.2.2) : (U1 G3).σ) := Prod.ext h1 rfl
    rw [hz2] at hy
    obtain ⟨g1, g2⟩ := (hk z.1).2 z.2.2 y hy
    exact ⟨g1, fun hb => g2 (h2 hb)⟩

theorem good_map {α β : Type} {f : StateT (U1 G3).σ PMF α} (g : α → β) (hf : Good f) : Good (g <$> f) := by
  rw [show g <$> f = f >>= fun a => pure (g a) from (bind_pure_comp g f).symm]
  exact good_bind hf fun a => good_pure _

end MoulinMajority.Ablation.Game
