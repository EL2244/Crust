import Ml87.Glaze.Moulin.Proof.Engine.FactsMapsQuad
import Ml87.Glaze.Moulin.Proof.Engine.HopCoef
-- A copy of `Moulin.Proof.Engine.HopAgree`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Hop
open Classical Finset Function
open Common.Subgaussian (pi)
open Moulin.Engine.Hint (upto)
open scoped ENNReal
variable {G : Setup} {y y' : Field G → O}

def Agree (y y' : Field G → O) : Prop := ∀ f, Cong (modOf f) (y f) (y' f)
def Fair (Ψ : (Field G → O) → ℝ≥0∞) : Prop := ∀ y y', Agree y y' → Ψ y = Ψ y'
theorem cong_strand {N : ℕ} {x x' : O} (h : Cong N x x') (d j : ℕ) : Cong N (strand d j x) (strand d j x') :=
  h.map _ (strand_add d j)
theorem cong_low {N : ℕ} {x x' : O} (h : Cong N x x') (g : Fin 42) : Cong N (low x g) (low x' g) := cong_strand h _ _
theorem cong_lift {N : ℕ} {x x' : O} (h : Cong N x x') (φ : ℕ → ℤ) : Cong N (lift φ x) (lift φ x') :=
  h.map _ (lift_add φ)
theorem pos_add_congr {N : ℕ} {x x' : O} (a : O) (h : Cong N x x') : pos N (a + x) = pos N (a + x') :=
  pos_congr ((Cong.refl N a).add h)
theorem first_congr (h : Agree y y') (D : Scene G) (x : FirstDraws G) : D.first x y = D.first x y' := by
  funext f
  have hf := h f
  rcases f with ((⟨j, i⟩ | g | _ | g | r | c) | k | r | r | g | p | l | p) <;> dsimp only [Scene.first, upload, modOf] at hf ⊢
  all_goals first | rw [pos_add_congr _ hf] | exact pos_add_congr _ hf
theorem mod_dvd (l : Relation G) : l.mod ∣ Q := by
  cases l <;> simp only [Relation.mod] <;> first | exact Q0_dvd | exact QK_dvd_Q | (split_ifs; exacts [dvd_rfl, QK_dvd_Q, Q0_dvd, dvd_rfl])
theorem cong_b (h : Agree y y') (D : Scene G) (l : Relation G) : Cong l.mod (D.b y l) (D.b y' l) := by
  rcases l with (⟨j, i⟩ | g | _ | g | r | c)
  iterate 5 exact h (.line _)
  have hq (f : Field G) (hf : modOf f = Q) : Cong (Relation.cl (G := G) c).mod (y f) (y' f) :=
    Cong.of_dvd (mod_dvd _) (hf ▸ h f)
  have hl : Cong (Relation.cl (G := G) c).mod (y (.line (.cl c))) (y' (.line (.cl c))) := h _
  dsimp only [Scene.b]
  refine (hl.sub (hq _ rfl)).sub ?_
  by_cases hc : c.val < 12
  · rw [if_pos hc, if_pos hc, Scene.Ξ, Scene.Ξ, if_pos hc, if_pos hc]
    refine (Cong.sum _ fun g _ => cong_lift (hq _ rfl) _).add (Cong.sum _ fun s hs => cong_lift ?_ _)
    have hs := (mem_filter.1 hs).2
    have h0 (h2 : c.val / 4 = 2) (f : Field G) (hf : modOf f = Q0) : Cong (Relation.cl (G := G) c).mod (y f) (y' f) := by
      rw [Relation.mod, if_neg (by omega), if_neg (by omega), if_pos hc, ← hf]; exact h f
    have h1 (h2 : c.val / 4 = 1) (f : Field G) (hf : modOf f = QK) : Cong (Relation.cl (G := G) c).mod (y f) (y' f) := by
      rw [Relation.mod, if_neg (by omega), if_pos (by omega), ← hf]; exact h f
    rcases s with (k | _ | _ | r | r | ⟨j, i⟩ | ⟨j, i⟩ | g) <;> dsimp only [shownSide]
    exacts [(hq _ rfl).smul _, .refl _ _, .refl _ _, h1 hs _ rfl, h1 hs _ rfl, .refl _ _, h0 hs.1 _ rfl, h0 hs _ rfl]
  · rw [if_neg hc, if_neg hc]; exact Cong.refl _ _
theorem back_congr (j : Party G) (F : Front G) (x : FirstDraws G) (m : Field G → O) (mw : Part G → O) {me me' : Relation G → O}
    (h : ∀ l, Cong l.mod (me l) (me' l)) (c : Steps G (Coins G)) : F.back j x m mw me c = F.back j x m mw me' c := by
  unfold Front.back
  extract_lets D
  refine bind_congr fun _ => ?_
  refine bind_congr fun cu => ?_
  refine bind_congr fun ga => ?_
  extract_lets mw1 me1 m6 me1' m6'
  have hme : ∀ l, tau (D.map mw1 + me1) l = tau (D.map mw1 + me1') l := by
    intro l
    rcases l with (⟨i, e⟩ | g | _ | g | r | c) <;> dsimp only [tau, me1, me1', Pi.add_apply] <;> exact pos_add_congr _ (h _)
  have : m6 = m6' := by simp only [m6, m6', hme]
  rw [this]
theorem covered_congr (h : Agree y y') : Scene.covered y = Scene.covered y' := by
  funext D j x
  unfold Scene.covered
  simp only [first_congr h]
  iterate 5 refine bind_congr fun _ => ?_
  refine back_congr _ _ _ _ _ (fun l => ?_) _
  exact (Cong.refl _ _).sub ((Cong.refl _ _).mul (cong_b h _ l))
theorem formed_congr (h : Agree y y') : Scene.formed y = Scene.formed y' := by
  funext D j x
  unfold Scene.formed
  iterate 7 refine bind_congr fun _ => ?_
  extract_lets part noise slot x res σ i res' σ'
  refine bind_congr fun u => ?_
  extract_lets m m'
  have hm : m = m' := by
    refine first_congr (fun f => ?_) D x
    rcases f with ((⟨j, i⟩ | g | _ | g | r | c) | k | r | r | g | p | l | p) <;> dsimp only <;>
      first | exact h _ | exact Cong.refl _ _
  have hres : res = res' := funext fun i => congrArg (cen π0) (pos_add_congr (N := Q) _ (h (.ct i)))
  have hσ : σ = σ' := by simp only [σ, σ', hres]
  clear_value m m' σ σ' res res'
  rw [hm, hres, hσ]
theorem fair_covered (V : Code G → ℝ≥0∞) : Fair fun y => V (Scene.covered y) := fun _ _ h => congrArg V (covered_congr h)
theorem fair_formed (V : Code G → ℝ≥0∞) : Fair fun y => V (Scene.formed y) := fun _ _ h => congrArg V (formed_congr h)
end Moulin.Engine.Hop
