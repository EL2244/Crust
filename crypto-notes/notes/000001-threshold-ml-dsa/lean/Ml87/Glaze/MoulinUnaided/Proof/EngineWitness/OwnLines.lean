import Ml87.Glaze.Moulin.Proof.Engine.FactsMaps
import Ml87.Glaze.Moulin.Proof.Engine.SoundOpenProj
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.OwnItems
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.OwnRound
-- A copy of `MoulinUnaided.Proof.EngineWitness.OwnLines`, cut to what is used here, with no constant changed.
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Mine
open Classical Finset
variable {G : Setup} {D : Scene G} {j : Party G} {τ : Tape G} {γ : O}
attribute [local irreducible] cen pos upload onCo strand low Moulin.Engine.fold lift uncell poly near cut

theorem size_inner {Λ ε : ℕ} {x : O} (hε : ε ≤ Λ) (hx : ∀ n < 16384, Moulin.Engine.Inner Λ ε (co x n)) : size x ≤ Λ - ε :=
  Sound.size_le_of_abs fun n hn => by
    have := hx n hn
    rw [Moulin.Engine.Inner] at this
    rw [abs_le, Nat.cast_sub hε]
    omega
theorem map_z (hγ : In 128 γ) (l : Relation G) : D.map (τ.z γ) l = D.map τ.mask l + γ * D.map τ.w l := by
  rw [Tape.z, lineMap_add, lineMap_mul D hγ]

theorem mod_dvd (c : Fin 36) : (Relation.cl (G := G) c).mod ∣ Q := by
  simp only [Relation.mod]
  split_ifs
  exacts [dvd_rfl, QK_dvd_Q, Q0_dvd_Q, dvd_rfl]
theorem bridge_congr {N : ℕ} {c : Fin 36} (hc : c.val < 12) {ym ym' : Fin 6 → O} {v v' : Slot G → O} (sk sk' : O)
    (lk lk' : Fin 1 → O) (hym : ∀ g, Cong N (ym g) (ym' g)) (hv : ∀ s, D.Has (c / 4) s → Cong N (v s) (v' s)) :
    Cong N (D.Ξ c ym v sk lk) (D.Ξ c ym' v' sk' lk') := by
  rw [Scene.Ξ, Scene.Ξ, if_pos hc, if_pos hc]
  exact (Cong.sum _ fun g _ => (hym g).map _ (lift_add _)).add
    (Cong.sum _ fun s hs => (hv s (mem_filter.1 hs).2).map _ (lift_add _))
theorem cong_cm (g : Fin 42) :
    Cong Q (τ.sent D j γ (.cm g)) (D.hide τ.w g + Fin.append (six τ.x.ym) τ.x.gm g) :=
  (cong_pos Q (D.hide τ.x.w g + Fin.append (six τ.x.ym) τ.x.gm g + 0)).trans (Sound.cong_of_eq (add_zero _))
theorem cong_claim (c : Fin 36) : Cong (Relation.cl (G := G) c).mod (D.b (τ.sent D j γ) (.cl c)) (D.map τ.w (.cl c)) := by
  have h1 := cong_pos (Relation.cl (G := G) c).mod
    (D.Ξ c (six τ.x.ym) (τ.v D) (τ.w .sk) (fun r => τ.w (.lk r)) + τ.x.gm c)
  have h2 := (cong_cm (D := D) (j := j) (τ := τ) (γ := γ) (c.natAdd 6)).of_dvd (mod_dvd (G := G) c)
  rw [Fin.append_right] at h2
  rw [Scene.b, Scene.map, Tape.sent]
  by_cases hc : c.val < 12
  · have h3 : Cong (Relation.cl (G := G) c).mod
        (D.Ξ c ((fun g => τ.sent D j γ (.cm (g.castAdd 36))) + fun g => -D.hide τ.w (g.castAdd 36))
          (shownSide (τ.sent D j γ) + D.secret τ.w) (0 + τ.w .sk) (0 + fun r => τ.w (.lk r)))
        (D.Ξ c (six τ.x.ym) (τ.v D) (τ.w .sk) fun r => τ.w (.lk r)) := by
      refine bridge_congr hc _ _ _ _ (fun g => ?_) fun s hs => (cong_slot hs τ.w rfl rfl fun _ _ => rfl).of_dvd ?_
      · have h4 := (cong_cm (D := D) (j := j) (τ := τ) (γ := γ) (g.castAdd 36)).of_dvd (mod_dvd (G := G) c)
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
theorem co_bridge {c : Fin 36} (hc : c.val < 12) (ym : Fin 3 → Fin 256 → ℤ) (v : Slot G → O) (sk : O) (lk : Fin 1 → O) :
    co (D.Ξ c (six ym) v sk lk) 0 = ∑ r : Fin 256, D.η c r * nth (ym + D.proj v) (c / 4) r := by
  have hi : c.val / 4 < 3 := by omega
  rw [Sound.co_Ξ_bridge c hc ⟨_, hi⟩ rfl, nth, dif_pos hi]
  refine sum_congr rfl fun r _ => ?_
  have hr := r.isLt
  have hg : 2 * (c.val / 4) + r.val / 128 < 6 := by omega
  rw [Pi.add_apply, Pi.add_apply, nth, dif_pos hg, sum_eq_single_of_mem 0 (by simp) fun k hk h0 =>
    (In_iff (by norm_num)).1 (In_six ym _) _ (by have := mem_range.1 hk; omega), add_zero, co_six _ _ (by omega)]
  have e1 : (2 * (c.val / 4) + r.val / 128) / 2 = c.val / 4 := by omega
  have e2 : 128 * ((2 * (c.val / 4) + r.val / 128) % 2) + r.val % 128 = r.val := by omega
  simp only [e1, e2, nth, dif_pos hi, dif_pos hr]
variable (h : τ.Sized j)
include h
theorem err_claim (hγ : In 128 γ) (c : Fin 36) : D.err γ (τ.sent D j γ) (τ.z γ) (.cl c) = 0 := by
  have h1 := cong_pos (Relation.cl (G := G) c).mod (D.map τ.mask (.cl c) + τ.me (.cl c))
  have h2 := (Cong.refl _ γ).mul (cong_claim (D := D) (j := j) (τ := τ) (γ := γ) c)
  have e : τ.sent D j γ (.tau (.cl c)) = pos (Relation.cl (G := G) c).mod (D.map τ.mask (.cl c) + τ.me (.cl c)) := rfl
  rw [Scene.err, cen_eq_zero_iff, map_z hγ, e]
  rw [h.claims] at h1 ⊢
  exact cong_by (h1.add h2) (by ring)
theorem own_t19 : ({ D with V := τ.sent D j γ } : Scene G).E6 (τ.pr D) := fun c hc => by
  have h1 := (cong_iff _ _ _).1 (cong_pos (Relation.cl (G := G) c).mod
    (D.Ξ c (six τ.x.ym) (τ.v D) (τ.w .sk) (fun r => τ.w (.lk r)) + τ.x.gm c)) 0
  rw [co_add, (h.gm c).2 hc, add_zero, co_bridge hc] at h1
  exact h1

variable {c : Coin3} (h17 : τ.E4 (challenge c))
include h17
theorem size_zlk (r : Fin 1) : size (τ.z (challenge c) (.lk r)) ≤ 27 * 2 ^ 45 := by
  have e : τ.z (challenge c) (.lk r) = τ.cu 0 r - challenge c * τ.os r + τ.gb 0 r + challenge c * τ.ga 0 r := by
    show τ.cu 0 r + τ.gb 0 r + challenge c * (τ.ga 0 r - τ.os r) = _
    ring
  have h1 := size_inner (Λ := 3 * 2 ^ 47) (ε := 17 * 2 ^ 15) (by norm_num) fun n hn => by exact_mod_cast (h17 r n hn).1
  have h2 := h.gb 0 r; have h3 := h.ga 0 r; have h4 := size_gamma_mul c (τ.ga 0 r)
  have h5 := size_add_le (τ.cu 0 r - challenge c * τ.os r) (τ.gb 0 r)
  have h6 := size_add_le (τ.cu 0 r - challenge c * τ.os r + τ.gb 0 r) (challenge c * τ.ga 0 r)
  rw [reach_mask] at h2; rw [reach_lk] at h3
  rw [e]; omega
theorem size_eko (r : Fin 1) : size (D.err (challenge c) (τ.sent D j (challenge c)) (τ.z (challenge c)) (.ko r)) ≤ 27 * 2 ^ 45 := by
  obtain ⟨a, ha, ea⟩ := cut_split 47 (D.map τ.mask (.ko r) + (τ.cu 1 r + τ.gb 1 r))
  obtain ⟨b, hb, eb⟩ := cut_split 41 (D.map τ.w (.ko r) + τ.ga 1 r - τ.on r + τ.pad)
  have e1 : τ.sent D j (challenge c) (.tau (.ko r)) = cut 47 (D.map τ.mask (.ko r) + (τ.cu 1 r + τ.gb 1 r)) := rfl
  have e2 : D.b (τ.sent D j (challenge c)) (.ko r) = cut 41 (D.map τ.w (.ko r) + τ.ga 1 r - τ.on r + τ.pad) - τ.pad := rfl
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
theorem lines (hb : D.Binds {j} 1 (challenge c) (τ.sent D j (challenge c)) (τ.z (challenge c))) :
    Lines D j (τ.sent D j (challenge c)) (challenge c) (τ.pr D) := by
  rw [Lines, answer_eq _ _ (τ.z (challenge c)) (T := 1) (by norm_num) ?_ ?_ hb.2.1 hb.2.2.1 ?_
    (fun g => (hb.2.2.2.2.2.2 g).1) ?_ (fun r => (size_zlk h h17 r).trans (by norm_num)) ?_]
  · exact ⟨hb, err_claim h (In_gamma c), fun r => ⟨size_zlk h h17 r, size_eko h h17 r⟩, own_t19 h⟩
  · exact fun _ _ => rfl
  · rfl
  · exact hb.2.2.2.2.2.1
  · exact fun g => (hb.2.2.2.2.2.2 g).2
  · exact fun r => (size_eko (D := D) h h17 r).trans (by norm_num)
end MoulinUnaided.Engine.Witness.Mine
