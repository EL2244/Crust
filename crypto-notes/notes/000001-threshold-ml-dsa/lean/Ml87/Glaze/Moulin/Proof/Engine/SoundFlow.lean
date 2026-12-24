import Ml87.Glaze.Moulin.Proof.Engine.SoundFlowEnd
import Ml87.Glaze.Moulin.Proof.Engine.SoundFlowLog
import Ml87.Glaze.Moulin.Proof.Engine.SoundFlowRules
import Ml87.Glaze.Moulin.Proof.Engine.SoundRing
-- A copy of `Moulin.Proof.Engine.SoundFlow`, cut to what is used here, with no constant changed.
open Common Moulin.Base
noncomputable section
namespace Moulin.Engine.Sound
open Classical Finset
open scoped ENNReal
variable {G : Setup} {σ : Type}

theorem worth_member (hF : Fraction) (hC : Core) (h1 : FirstCoin) (h2 : SecondCoin) (h3 : ThirdCoin)
    (h : Network G σ) {D : Scene G} {j : Party G} (hfit : Fit D j) {x : FirstDraws G} (hx : Small j x)
    (hn : Narrow D x) (u : σ) {g : Kept G → Option (Log G) × σ → ℝ≥0∞} (hg : ∀ a y s, g a (some y, s) = pay D j y a) :
    worth false h.logged (D.party j x) (none, u) g ≤ 3 * pow2 (-136.66) + (3 / π2 ^ 4 + 1 / q ^ 3 + third) := by
  rw [Scene.party, Scene.front, Scene.exchange]
  simp only [bind_assoc, pure_bind, liftM_eq]
  rw [worth_lift_bind, flows_logged_fly, mean_map]
  refine (mean_mono _ fun r _ => ?_).trans (mean_const _ _).le
  simp only [worth_logged_some, hg]
  refine (le_most _ r.2).trans ?_
  have hH := returns_coins h
  generalize coinsHub h = H at hH
  refine most_guard_le H fun t3 => ?_
  obtain ⟨w, hw⟩ := hF G D j r.1.body.ring hfit fun f hf => (t3 f hf).1
  refine most_any_le H _ fun ga => ?_
  refine most_toss_le H _ (h1 G D r.1.body.ring w hfit.card) (pay_le D j _) fun c1 b1 => ?_
  refine most_flight_le H hH _ j 2 _ fun r2 hr2 => ?_
  obtain rfl : c1 = r2.coin := (hr2 (.inl rfl)).symm
  refine most_guard_le H fun t14 => most_any_le H _ fun u => most_any_le H _ fun pm => ?_
  refine most_products_le H hH _ j _ _ fun r3 t16 => ?_
  refine most_middle_le H hH h2 _ (by exact hfit.lay) j _ _ _ r3 r.1.body.ring w
    (pay_le D j _) fun out heard seen c2 lane hl hlen hin b2 b3 => ?_
  refine most_any_le H _ fun mw => ?_
  refine most_ready H hH hC h3 hfit hx hn (fun e => (t3 (.line (.ua j e)) rfl).2 rfl) hw ?_ _ _ _ _
  exact ⟨⟨rfl, rfl, rfl⟩, fun f hf => ⟨by simp [hf, keep], (t3 f hf).1⟩, b1, ⟨b2, b3⟩, hl, ⟨hlen, hin⟩,
    ⟨_, _, rfl⟩, t14, t16⟩
theorem flow : Flow := by
  intro hF hC h1 h2 h3 ht hD G D j σ h u hok hb
  have hfit : Fit D j := ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1, hok.2.2.2.2.2, hb⟩
  let g (a : Kept G) (w : Option (Log G) × σ) : ℝ≥0∞ := w.1.elim 0 (pay D j · a)
  have hg (a w) : g a w ≤ 1 := by
    obtain ⟨_ | y, s⟩ := w
    exacts [zero_le, pay_le D j y a]
  rw [flows_logged, mean_map]
  calc _ = worth false h.logged (OptionT.lift (drawn j) >>= D.party j) (none, u) g :=
        mean_congr _ fun r _ => by obtain ⟨_ | a, _ | y, s⟩ := r <;> simp [g, pay]
    _ = mean (lawD false (drawn j)) fun x => worth false h.logged (D.party j x) (none, u) g := by
        rw [worth_lift_bind, flows_quiet _ (Quiet.drawn j), mean_map]
    _ ≤ mean (lawD false (drawn j)) fun x => pow2 (-130.74) + if Narrow D x then 0 else 1 := mean_mono _ fun x hx => by
        split_ifs with hn
        · refine (worth_member hF hC h1 h2 h3 h hfit ((hD G j).1 x hx) hn u fun _ _ _ => rfl).trans ?_
          rw [add_zero, ← add_assoc]; exact ht
        · exact (worth_le_one _ _ _ _ hg).trans le_add_self
    _ ≤ _ := by rw [mean_add, mean_const]; exact add_le_add le_rfl ((hD G j).2 D)
end Moulin.Engine.Sound
