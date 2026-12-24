import Ml87.Glaze.Moulin.Proof.Engine.SoundFlowMost
import Ml87.Glaze.Moulin.Proof.Engine.SoundFlowScene
-- A copy of `Moulin.Proof.Engine.SoundFlowBack`, cut to what is used here, with no constant changed.
open Common Moulin.Base
noncomputable section
namespace Moulin.Engine.Sound
open Classical Finset
open scoped ENNReal
variable {G : Setup} {α β τ : Type} (H : Network G τ)

theorem most_guard_le {c : Prop} [Decidable c] {k : Unit → Steps G α} {f : α → ℝ≥0∞} {ε : ℝ≥0∞} (h : c → most H (k ()) f ≤ ε) :
    most H (guard c >>= k) f ≤ ε := by
  rw [most_guard_bind]; split_ifs with hc
  · exact h hc
  · exact zero_le
theorem most_opening_bind (hH : Returns H) (e : Echo) (he : e = .one ∨ e = .two ∨ e = .three) (c : Coins G)
    (k : Coins G → Steps G α) (f : α → ℝ≥0∞) : most H (opening e c >>= k) f ≤ most H (k c) f := iSup_le fun s => by
  rw [opening, worth_lift_bind, flows_map, mean_map, flows_fly]
  calc _ ≤ mean (H { echo := e, coin := c } s) fun _ => most H (k c) f := mean_mono _ fun r hr => by
          have := hH _ s r hr (by rcases he with rfl | rfl | rfl <;> simp)
          simp only [Option.getD_some] at this
          rw [this]; exact le_most H r.2
    _ = _ := mean_const _ _
abbrev third : ℝ≥0∞ := 1 / (Nat.choose 128 32 * 2 ^ 32 : ℕ)
theorem most_back (hH : Returns H) (h3 : ThirdCoin) (j : Party G) (F : Front G) (x : FirstDraws G) (m : Field G → O)
    (mw : Part G → O) (me : Relation G → O) (f : Kept G → ℝ≥0∞) (hf : ∀ a, f a ≤ 1)
    (hfin : ∀ r6 r8 : Field G → O, let D := eight { F.D with V := fun f => if f.step = 6 then r6 f else F.D.V f } r8
      Two D → D.E6 F.pr → D.E7 → f F.kept = 0) :
    most H (F.back j x m mw me toss) f ≤ third := by
  simp only [Front.back, Scene.exchange, Scene.finish, bind_assoc, pure_bind, toss]
  refine most_guard_le H fun _ => ?_
  refine (most_bind_sup H _ _ f).trans (iSup_le fun cu => ?_)
  refine (most_bind_sup H _ _ f).trans (iSup_le fun ga => ?_)
  refine (most_bind_sup H _ _ f).trans (iSup_le fun r6 => ?_)
  refine most_guard_le H fun _ => ?_
  refine (most_toss_bind H _ _ f).trans ?_
  let D6 : Scene G := { F.D with V := fun f => if f.step = 6 then r6.body.ring f else F.D.V f }
  let p : O → Prop := fun γ => ∃ z, Answers D6 γ z
  refine le_trans (mean_mono _ fun c _ => ?_) (h3 G p)
  by_cases hev : p (challenge c.2.2) ∧ ∀ c' : Coin3, p (challenge c') → challenge c' = challenge c.2.2
  · rw [if_pos hev]; exact most_le_one H hf
  rw [if_neg hev]
  refine (most_opening_bind H hH _ (by simp) c _ f).trans ?_
  refine most_guard_le H fun _ => most_guard_le H fun _ => ?_
  refine (most_bind_sup H _ _ f).trans (iSup_le fun r8 => ?_)
  refine most_guard_le H fun h8 => most_guard_le H fun ht => ?_
  refine (most_pure H _ f).trans (le_of_eq ?_)
  refine hfin r6.body.ring r8.body.ring ?_ ht.2.1 ht.2.2
  have hA : Answers (eight D6 r8.body.ring) (challenge c.2.2) ((eight D6 r8.body.ring).answer (challenge c.2.2)) :=
    answers_of_T18 ht.1 fun j i => (h8 (.z (.rk j i)) rfl).1
  have hp : p (challenge c.2.2) := ⟨_, (answers_eight D6 _ _ _).1 hA⟩
  obtain ⟨c', hc', hne⟩ : ∃ c' : Coin3, p (challenge c') ∧ challenge c' ≠ challenge c.2.2 := by
    by_contra hn; push Not at hn; exact hev ⟨hp, hn⟩
  obtain ⟨z', hz'⟩ := hc'
  exact ⟨c.2.2, c', _, z', fun h => hne h.symm, hA, (answers_eight D6 _ _ _).2 hz'⟩
end Moulin.Engine.Sound
