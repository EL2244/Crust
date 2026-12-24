import Ml87.Glaze.Moulin.Proof.Engine.SoundFlowBack
-- A copy of `Moulin.Proof.Engine.SoundFlowEnd`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Sound
open Classical Finset
open scoped ENNReal
variable {G : Setup} {τ : Type}

def pay (D : Scene G) (j : Party G) (y : Log G) (kept : Kept G) : ℝ≥0∞ :=
  if ∃ k ∈ y.2.2, D.Reads j y.1 y.2.1 k ∧ ¬ D.Sound y.1 y.2.1 y.2.2 kept then 1 else 0
theorem pay_le (D : Scene G) (j : Party G) (y : Log G) (kept : Kept G) : pay D j y kept ≤ 1 := by
  unfold pay; split_ifs <;> simp
theorem scene_first (D : Scene G) (V : Field G → O) (c1 : Coin1 G) (c2 : Coin2) (lane : Fin 3 → Form × Fq)
    (x : FirstDraws G) : Scene.first ⟨D.s, D.t, D.L, V, c1, c2, lane⟩ x = D.first x := by
  funext f
  rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl
theorem scene_sound (D : Scene G) (V' : Field G → O) (c1 : Coin1 G) (c2 : Coin2) (lane : Fin 3 → Form × Fq)
    {V m : Field G → O} {rest : Option (O × O)} {kept : Kept G}
    (h : Scene.Sound ⟨D.s, D.t, D.L, V', c1, c2, lane⟩ V m rest kept) : D.Sound V m rest kept := by
  obtain ⟨k, hk, h1, h2, h3⟩ := h
  exact ⟨k, hk, h1, h2, h3⟩
structure Ready (D : Scene G) (x : FirstDraws G) (V : Field G → O) (w : Part G → O) (F : Front G) : Prop where
  fixed : F.D.s = D.s ∧ F.D.t = D.t ∧ F.D.L = D.L
  first : First F.D V
  coin1 : ¬ Bad1 F.D V w
  coin2 : ¬ BadBridge F.D V w F.pr ∧ ¬ BadLane F.D V w F.kept.cells F.kept.seen
  lane : F.D.lane = lanes F.D F.kept.cells F.kept.seen
  seen : F.kept.seen.length ≤ 2097152 ∧ ∀ y ∈ F.kept.seen, Inside F.D y.1
  shares : ∃ b c : Fin 192 × Cell → Fq, F.kept.σ = Sum.elim (Sum.elim (fun y : Spot => cell (D.phase x y.1) y.2) b ∘ Sum.inl) c
  tests : F.D.E1 ∧ E2 F.D.T F.pr
theorem elim_fresh (a : Spot → Fq) (b c : Fin 192 × Cell → Fq) (y : Spot) :
    Sum.elim (Sum.elim a b ∘ Sum.inl) c (.inl y) = a y := rfl
theorem most_ready (H : Network G τ) (hH : Returns H) (hC : Core) (h3 : ThirdCoin) {D : Scene G} {j : Party G} {x : FirstDraws G}
    {V : Field G → O} {w : Part G → O} {F : Front G} (hfit : Fit D j) (hx : Small j x) (hn : Narrow D x)
    (own : ∀ e, V (.line (.ua j e)) = D.first x 0 (.line (.ua j e))) (hw : Opens D V w) (hF : Ready D x V w F)
    (rest : Option (O × O)) (m : Field G → O) (mw : Part G → O) (me : Relation G → O) :
    most H (F.back j x m mw me toss) (pay D j (V, D.first x, rest)) ≤ third := by
  refine most_back H hH h3 j F x m mw me _ (pay_le D j _) ?_
  obtain ⟨⟨s, t, L, V5, c1, c2, lane⟩, kept, fw, fv, os, on, ow, pr⟩ := F
  obtain ⟨rfl, rfl, rfl⟩ : s = D.s ∧ t = D.t ∧ L = D.L := hF.fixed
  intro r6 r8 D8 two t19 t20
  have hm (x : FirstDraws G) : D8.first x = D.first x := scene_first D _ _ _ _ x
  refine if_neg ?_
  rintro ⟨k, hk, hr, hs⟩
  obtain rfl : rest = some k := hk
  have first : First D8 V := fun f hf => ⟨by
    have := (hF.first f hf).1
    simpa [D8, eight, hf] using this, (hF.first f hf).2⟩
  have hr8 : D8.Reads j V (D8.first x) k := by
    unfold Scene.Reads at hr ⊢
    simp only [hm]; exact hr
  have shares (y : Spot) : kept.σ (.inl y) = cell (D.phase x y.1) y.2 := by
    obtain ⟨b, c, e⟩ := hF.shares
    exact (congrFun e (.inl y)).trans (elim_fresh (fun y => cell (D.phase x y.1) y.2) b c y)
  have := hC G D8 j V w pr x kept k ⟨hfit.1, hfit.2, hfit.3, hfit.4, hfit.5, hfit.6⟩ hx hn
    ⟨first, own, fun γ z ho p hp => hw γ z ⟨ho.1, ho.2, ho.3, ho.4, ho.5, ho.6⟩ p hp, hF.coin1, hF.coin2, two, hF.lane,
      hF.seen, shares, hF.tests.1, hF.tests.2, t19, t20⟩ hr8
  rw [hm] at this
  exact hs (scene_sound D _ _ _ _ this)
end Moulin.Engine.Sound
