import MoulinUnaided.Carries.Proof.Honest.OwnItems
import MoulinUnaided.Proof.EngineWitness.OwnLines
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Mine
open Classical Finset
variable {G : Setup} {D : Scene G} {j : Party G} {τ : Tape G} {γ : O}
attribute [local irreducible] cen pos upload onCo strand low Moulin.Engine.fold lift uncell poly near cut

theorem cong_cmC (g : Fin 42) :
    Cong Q (τ.sentC D j γ (.cm g)) (D.hide τ.w g + Fin.append (six τ.x.ym) τ.x.gm g) :=
  (cong_pos Q (D.hide τ.x.w g + Fin.append (six τ.x.ym) τ.x.gm g + 0)).trans (Sound.cong_of_eq (add_zero _))
theorem cong_claimC (c : Fin 36) : Cong (Relation.cl (G := G) c).mod (D.b (τ.sentC D j γ) (.cl c)) (D.map τ.w (.cl c)) := by
  have h1 := cong_pos (Relation.cl (G := G) c).mod
    (D.Ξ c (six τ.x.ym) (τ.v D) (τ.w .sk) (fun r => τ.w (.lk r)) + τ.x.gm c)
  have h2 := (cong_cmC (D := D) (j := j) (τ := τ) (γ := γ) (c.natAdd 6)).of_dvd (mod_dvd (G := G) c)
  rw [Fin.append_right] at h2
  rw [Scene.b, Scene.map, Tape.sentC]
  by_cases hc : c.val < 12
  · have h3 : Cong (Relation.cl (G := G) c).mod
        (D.Ξ c ((fun g => τ.sentC D j γ (.cm (g.castAdd 36))) + fun g => -D.hide τ.w (g.castAdd 36))
          (shownSide (τ.sentC D j γ) + D.secret τ.w) (0 + τ.w .sk) (0 + fun r => τ.w (.lk r)))
        (D.Ξ c (six τ.x.ym) (τ.v D) (τ.w .sk) fun r => τ.w (.lk r)) := by
      refine bridge_congr hc _ _ _ _ (fun g => ?_) fun s hs => (cong_slotC hs τ.w rfl rfl fun _ _ => rfl).of_dvd ?_
      · have h4 := (cong_cmC (D := D) (j := j) (τ := τ) (γ := γ) (g.castAdd 36)).of_dvd (mod_dvd (G := G) c)
        rw [Fin.append_left] at h4
        exact cong_by h4 (by simp only [Pi.add_apply]; ring)
      · have h0 (h2 : c.val / 4 = 2) : (Relation.cl (G := G) c).mod ∣ Q0 := by
          rw [Relation.mod, if_neg (by omega), if_neg (by omega), if_pos hc]
        have h1 (h2 : c.val / 4 = 1) : (Relation.cl (G := G) c).mod ∣ QK := by
          rw [Relation.mod, if_neg (by omega), if_pos (by omega)]
        cases s <;> dsimp only
        exacts [mod_dvd c, mod_dvd c, mod_dvd c, h1 hs, h1 hs, mod_dvd c, h0 hs.1, h0 hs]
    rw [Ξ_add] at h3
    rw [if_pos hc]
    exact cong_by ((h1.sub h2).sub h3) (by ring)
  · rw [if_neg hc, show D.Ξ c (fun g => -D.hide τ.w (g.castAdd 36)) (D.secret τ.w) (τ.w .sk) (fun r => τ.w (.lk r)) =
      D.Ξ c (six τ.x.ym) (τ.v D) (τ.w .sk) fun r => τ.w (.lk r) by rw [Scene.Ξ, Scene.Ξ, if_neg hc, if_neg hc]]
    exact cong_by (h1.sub h2) (by ring)
variable (h : τ.Sized j)
include h
theorem err_claimC (hγ : In 128 γ) (c : Fin 36) : D.err γ (τ.sentC D j γ) (τ.z γ) (.cl c) = 0 := by
  have h1 := cong_pos (Relation.cl (G := G) c).mod (D.map τ.mask (.cl c) + τ.me (.cl c))
  have h2 := (Cong.refl _ γ).mul (cong_claimC (D := D) (j := j) (τ := τ) (γ := γ) c)
  have e : τ.sentC D j γ (.tau (.cl c)) = pos (Relation.cl (G := G) c).mod (D.map τ.mask (.cl c) + τ.me (.cl c)) := rfl
  rw [Scene.err, cen_eq_zero_iff, map_z hγ, e]
  rw [h.claims] at h1 ⊢
  exact cong_by (h1.add h2) (by ring)
theorem own_t19C : ({ D with V := τ.sentC D j γ } : Scene G).E6 (τ.pr D) := fun c hc => by
  have h1 := (cong_iff _ _ _).1 (cong_pos (Relation.cl (G := G) c).mod
    (D.Ξ c (six τ.x.ym) (τ.v D) (τ.w .sk) (fun r => τ.w (.lk r)) + τ.x.gm c)) 0
  rw [co_add, (h.gm c).2 hc, add_zero, co_bridge hc] at h1
  exact h1

variable {c : Coin3} (h17 : τ.E4 (challenge c))
include h17
theorem size_ekoC (r : Fin 1) : size (D.err (challenge c) (τ.sentC D j (challenge c)) (τ.z (challenge c)) (.ko r)) ≤ 27 * 2 ^ 45 := by
  obtain ⟨a, ha, ea⟩ := cut_split 47 (D.map τ.mask (.ko r) + (τ.cu 1 r + τ.gb 1 r))
  obtain ⟨b, hb, eb⟩ := cut_split 41 (D.map τ.w (.ko r) + τ.ga 1 r - τ.on r + τ.pad)
  have e1 : τ.sentC D j (challenge c) (.tau (.ko r)) = cut 47 (D.map τ.mask (.ko r) + (τ.cu 1 r + τ.gb 1 r)) := rfl
  have e2 : D.b (τ.sentC D j (challenge c)) (.ko r) = cut 41 (D.map τ.w (.ko r) + τ.ga 1 r - τ.on r + τ.pad) - τ.pad := rfl
  rw [Scene.err, map_z (In_gamma c), e1, e2]
  simp only [Relation.mod]
  refine (size_cen_le (y := τ.cu 1 r - challenge c * τ.on r + τ.gb 1 r + challenge c * τ.ga 1 r + a + challenge c * b)
    (cong_by (ea.add ((Cong.refl _ (challenge c)).mul eb)) (by ring))).trans ?_
  have h1 := size_inner (Λ := 3 * 2 ^ 47) (ε := 17 * 2 ^ 15) (by norm_num) fun n hn => by exact_mod_cast (h17 r n hn).2
  have h2 := h.gb 1 r; have h3 := h.ga 1 r; have h4 := size_gamma_mul c (τ.ga 1 r); have h4' := size_gamma_mul c b
  have h5 := size_add_le (τ.cu 1 r - challenge c * τ.on r) (τ.gb 1 r)
  have h6 := size_add_le (τ.cu 1 r - challenge c * τ.on r + τ.gb 1 r) (challenge c * τ.ga 1 r)
  have h7 := size_add_le (τ.cu 1 r - challenge c * τ.on r + τ.gb 1 r + challenge c * τ.ga 1 r) a
  have h8 := size_add_le (τ.cu 1 r - challenge c * τ.on r + τ.gb 1 r + challenge c * τ.ga 1 r + a) (challenge c * b)
  rw [reach_mask] at h2; rw [reach_lk] at h3
  omega
theorem linesC (hb : D.Binds {j} 1 (challenge c) (τ.sentC D j (challenge c)) (τ.z (challenge c))) :
    Lines D j (τ.sentC D j (challenge c)) (challenge c) (τ.pr D) := by
  rw [Lines, answer_eq _ _ (τ.z (challenge c)) (T := 1) (by norm_num) ?_ ?_ hb.2.1 hb.2.2.1 ?_
    (fun g => (hb.2.2.2.2.2.2 g).1) ?_ (fun r => (size_zlk h h17 r).trans (by norm_num)) ?_]
  · exact ⟨hb, err_claimC h (In_gamma c), fun r => ⟨size_zlk h h17 r, size_ekoC h h17 r⟩, own_t19C h⟩
  · exact fun _ _ => rfl
  · rfl
  · exact hb.2.2.2.2.2.1
  · exact fun g => (hb.2.2.2.2.2.2 g).2
  · exact fun r => (size_ekoC (D := D) h h17 r).trans (by norm_num)
end MoulinUnaided.Engine.Witness.Mine
