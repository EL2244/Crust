import Ml87.Glaze.Moulin.Proof.Engine.SoundFlowBack
import Ml87.Glaze.Moulin.Proof.Engine.SoundFlowShows
-- A copy of `Moulin.Proof.Engine.SoundFlowRules`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Sound
open Classical Finset
open scoped ENNReal
variable {G : Setup} {α β τ : Type} (H : Network G τ) {f : α → ℝ≥0∞} {ε e : ℝ≥0∞}

theorem most_any_le (p : Steps G β) {k : β → Steps G α} (h : ∀ b, most H (k b) f ≤ ε) : most H (p >>= k) f ≤ ε :=
  (most_bind_sup H p k f).trans (iSup_le h)
theorem most_toss_le {k : Coins G → Steps G α} (B : Coins G → Prop) (hB : odds B ≤ e) (hf : ∀ a, f a ≤ 1)
    (h : ∀ c, ¬ B c → most H (k c) f ≤ ε) : most H (toss >>= k) f ≤ e + ε := by
  refine (most_toss_bind H _ k f).trans ((mean_split _ B (e := ε) fun c => ?_).trans (add_le_add hB le_rfl))
  split_ifs with hc
  exacts [most_le_one H hf, h c hc]
theorem most_flight_le (hH : Returns H) (D : Scene G) (j : Party G) (n : ℕ) (m : Sent G) {k : Got G × Scene G → Steps G α}
    (h : ∀ r : Got G, ((m.echo = some .one ∨ m.echo = some .two ∨ m.echo = some .three) → r.coin = m.coin.getD r.coin) →
      most H (k (r, { D with V := fun f => if f.step = n then r.body.ring f else D.V f })) f ≤ ε) :
    most H (D.exchange j n m >>= k) f ≤ ε := by
  simp only [Scene.exchange, bind_assoc, pure_bind]
  exact (most_fly_bind H hH _ _ f).trans (iSup₂_le fun r hr => most_guard_le H fun _ => h r hr)
theorem most_products_le (hH : Returns H) (D : Scene G) (j : Party G) (y : Fin 192 → O) (pr : Fin 3 → Fin 256 → ℤ)
    {k : Got G × Scene G → Steps G α} (h : ∀ r : Got G, E2 D.T r.body.pr →
      most H (k (r, { D with V := fun f => if f.step = 3 then r.body.ring f else D.V f })) f ≤ ε) :
    most H (D.products j y pr >>= k) f ≤ ε := by
  simp only [Scene.products, bind_assoc, pure_bind]
  exact most_guard_le H fun _ => most_flight_le H hH D j 3 _ fun r _ => most_guard_le H fun h16 => h r h16
theorem most_middle_le (hH : Returns H) (h2 : SecondCoin) (D : Scene G) (hL : D.L.Fits D.t)
    (j : Party G) (σ : Var → Fq) (given : Dealt) (lo : Inputs) (r : Got G) (V : Field G → O) (w : Part G → O)
    (hf : ∀ a, f a ≤ 1) {k : Kept G × Scene G → Steps G α}
    (h : ∀ out heard seen (c : Coin2) lane, lane = lanes { D with c2 := c } r.body.cells seen → seen.length ≤ 2097152 →
      (∀ y ∈ seen, Inside D y.1) →
      ¬ BadBridge { D with c2 := c } V w r.body.pr → ¬ BadLane { D with c2 := c } V w r.body.cells seen →
      most H (k (⟨σ, given, some out, heard, r.body.cells, seen, lo⟩, { D with c2 := c, lane := lane })) f ≤ ε) :
    most H (D.middle j σ given lo r >>= k) f ≤ 3 / π2 ^ 4 + 1 / q ^ 3 + ε := by
  simp only [Scene.middle, bind_assoc]
  refine (most_bind H _ _ f).trans (most_leaf H ?_)
  rintro ⟨_ | out, heard, seen⟩ hl
  · exact (most_bind H _ _ f).trans ((most_failure H _).le.trans zero_le)
  obtain ⟨zs, hz, hlen, hin⟩ := leaf_shows D j σ given _ _ _ _ _ _ _ _ (hL.within _ _) hl
  obtain rfl : seen = zs := hz
  simp only [bind_assoc, pure_bind]
  refine most_toss_le H _ (h2 G D V w r.body.pr r.body.cells seen) hf fun c hc => ?_
  refine (most_opening_bind H hH _ (by simp) c _ f).trans ?_
  exact h out heard seen c.2.1 _ rfl hlen hin (fun b => hc (.inl b)) fun b => hc (.inr b)
end Moulin.Engine.Sound
