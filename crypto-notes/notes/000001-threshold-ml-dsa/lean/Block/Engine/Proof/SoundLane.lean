import Block.Engine.Proof.FactsMapsQuad
import Block.Engine.Proof.SoundLaneSize
noncomputable section
set_option maxRecDepth 4096
namespace MoulinBlock.Engine
export Moulin.Engine (Sound.abs_co_le Sound.const_cong Sound.modEq_sum Sound.nth_of_lt co_add cong_cen cong_iff len2_eq
  size_cen)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Sound
open Classical Finset
variable {G : Setup} {D : Scene G} {V : Field G → O} {w : Part G → O}

theorem co_weigh_add (l d : ℕ) (J J' : Fin 728 → O) (ph ph' : Fin 656 → O) :
    co (D.weigh l d J ph) 0 + co (D.weigh l d J' ph') 0 = co (D.weigh l d (J + J') (ph + ph')) 0 := by
  simp only [co_weigh, Pi.add_apply, mul_add, const_add, sum_add_distrib]
  split_ifs <;> ring
theorem co_weigh_cong (l d : ℕ) {J J' : Fin 728 → O} {ph ph' : Fin 656 → O}
    (hJ : ∀ p ∈ D.pairs, Cong Q (J p) (J' p)) (hph : ∀ k ∈ D.cts, Cong Q (ph k) (ph' k)) :
    co (D.weigh l d J ph) 0 ≡ co (D.weigh l d J' ph') 0 [ZMOD Q] := by
  rw [co_weigh, co_weigh]
  refine Int.ModEq.add (modEq_sum _ fun p hp => const_cong ((Cong.refl Q _).mul (hJ p hp))) ?_
  split_ifs
  · exact modEq_sum _ fun k hk => const_cong ((Cong.refl Q _).mul (hph k hk))
  · rfl
theorem J_cong (p : Fin 728) (sk : O) {lk lk' : Fin 1 → O} (h : ∀ r, Cong Q (lk r) (lk' r)) :
    Cong Q (D.J sk lk p) (D.J sk lk' p) := (Cong.refl Q _).sub ((Cong.refl Q _).mul (h 0))
theorem phases_cong (hF : First D V) (k : Fin 656) : Cong Q (phases D V w k) (D.ct k - D.s.a k * w .sk) := by
  have : full D V w (.ph k) = D.ct k - D.s.a k * w .sk := by
    simp only [full, shownSide, Scene.secret, Scene.ct, (hF (.ct k) rfl).1]; ring
  rw [phases, ← this]; exact cong_cen Q _
theorem fullLen_zero : fullLen D V w 0 = ∑ k ∈ D.cts, lenSq (phases D V w k) := by
  have e : univ.filter (fun s => D.Has ((0 : Fin 3) : ℕ) s) = D.cts.image Slot.ph := by
    ext s; cases s <;> simp [Scene.Has]
  rw [fullLen, len2_eq, ← sum_subtype (univ.filter fun s => D.Has ((0 : Fin 3) : ℕ) s) (by simp)
    (fun s => lenSq (cen (modOf 0) (full D V w s))), e, sum_image (fun a _ b _ h => Slot.ph.inj h),
    Moulin.Engine.Sound.modOf, Matrix.cons_val_zero]
  exact sum_congr rfl fun k _ => by rw [phases]

variable {j : Party G} {γ : O} {z : Part G → O} {lk : Fin 1 → O}
theorem claim_cong (hF : First D V) (hC : Claims D V w γ z lk)
    (hlk : ∀ r, Cong Q (lk r) (D.Ω r - w .sk * w .sk)) (l : Fin 3) {d : ℕ} (hd : d < 8) :
    co (cen Q (nth (fun c => D.V (.line (.cl c))) (12 + 8 * l + d) + D.weigh l d D.J0 D.ct)) 0 ≡
      co (D.weigh l d (fun p => D.dot p (phases D V w) (phases D V w)) (phases D V w)) 0 +
        co (cen Q (nth (mask D V w) (18 + 8 * l + d))) 0 [ZMOD Q] := by
  have hl := l.isLt
  let c : Fin 36 := ⟨12 + 8 * l + d, by omega⟩
  have hc := hC.lane c (by show 12 ≤ 12 + 8 * (l : ℕ) + d; omega)
  have hΞ : D.Ξ c 0 0 (w .sk) lk = D.weigh l d (D.J (w .sk) lk) fun k => -(D.s.a k * w .sk) := by
    rw [Scene.Ξ, if_neg (by show ¬ (12 + 8 * (l : ℕ) + d < 12); omega)]
    congr 1 <;> simp [c] <;> omega
  have h1 : nth (fun c => D.V (.line (.cl c))) (12 + 8 * l + d) = D.V (.line (.cl c)) := nth_of_lt _ _
  have h2 : nth (mask D V w) (18 + 8 * l + d) = mask D V w (c.natAdd 6) := by
    rw [nth_of_lt _ (by omega)]; congr 1; ext; simp [c]; omega
  have hc' : Cong Q (D.V (.line (.cl c)))
      (D.weigh l d (D.J (w .sk) lk) (fun k => -(D.s.a k * w .sk)) + mask D V w (c.natAdd 6)) := hΞ ▸ hc
  rw [h1, h2]
  have e1 := (cong_iff Q _ _).1 (cong_cen Q (D.V (.line (.cl c)) + D.weigh l d D.J0 D.ct)) 0
  have e2 := (cong_iff Q _ _).1 hc' 0
  have e3 := (cong_iff Q _ _).1 (cong_cen Q (mask D V w (c.natAdd 6))) 0
  rw [co_add] at e1 e2
  have e4 := co_weigh_add (D := D) l d D.J0 (D.J (w .sk) lk) D.ct fun k => -(D.s.a k * w .sk)
  have e5 := co_weigh_cong (D := D) l d (J := D.J0 + D.J (w .sk) lk)
    (J' := fun p => D.dot p (phases D V w) (phases D V w)) (ph := D.ct + fun k => -(D.s.a k * w .sk))
    (ph' := phases D V w)
    (fun p _ => ((Cong.refl Q _).add (J_cong p _ hlk)).trans (J0_add_J D p _ fun k _ => phases_cong hF k))
    (fun k _ => by simpa [sub_eq_add_neg] using (phases_cong (w := w) hF k).symm)
  have s2 : co (D.V (.line (.cl c))) 0 + co (D.weigh l d D.J0 D.ct) 0 ≡
      co (D.weigh l d (D.J (w .sk) lk) fun k => -(D.s.a k * w .sk)) 0 + co (mask D V w (c.natAdd 6)) 0 +
        co (D.weigh l d D.J0 D.ct) 0 [ZMOD Q] := Int.ModEq.add_right _ e2
  have s3 : co (D.weigh l d (D.J (w .sk) lk) fun k => -(D.s.a k * w .sk)) 0 + co (mask D V w (c.natAdd 6)) 0 +
        co (D.weigh l d D.J0 D.ct) 0 = co (D.weigh l d (D.J0 + D.J (w .sk) lk) (D.ct + fun k => -(D.s.a k * w .sk))) 0 +
        co (mask D V w (c.natAdd 6)) 0 := by rw [← e4]; ring
  have s4 := Int.ModEq.add e5 e3.symm
  rw [s3] at s2
  exact (e1.trans s2).trans s4
theorem claim_eq (hfit : Fit D j) (hF : First D V) (hC : Claims D V w γ z lk) (hS : Short D V w)
    (hlk : ∀ r, Cong Q (lk r) (D.Ω r - w .sk * w .sk)) (h20 : D.E7) (l : Fin 3) {d : ℕ} (hd : d < 8) :
    co (cen Q (nth (fun c => D.V (.line (.cl c))) (12 + 8 * l + d) + D.weigh l d D.J0 D.ct)) 0 =
      co (D.weigh l d (fun p => D.dot p (phases D V w) (phases D V w)) (phases D V w)) 0 +
        co (cen Q (nth (mask D V w) (18 + 8 * l + d))) 0 := by
  have hT := hfit.card
  have ht := (h20 l).1 d hd
  have hL := lane_le hfit.lay (by have := hS 0; rw [fullLen_zero] at this; simpa [theta] using this) l d
  have hg : 2 * |co (cen Q (nth (mask D V w) (18 + 8 * l + d))) 0| ≤ Q := by
    have := size_cen (N := Q) (by norm_num) (nth (mask D V w) (18 + 8 * l + d))
    have := abs_co_le (cen Q (nth (mask D V w) (18 + 8 * l + d))) 0
    omega
  have hQ : (Q : ℤ) = 23384025720520326145284231844345497958018837578241 := by norm_num
  have hT' : (D.T : ℤ) ≤ 128 := by exact_mod_cast hT
  have hm := (claim_cong hF hC hlk l hd).dvd
  dsimp only at ht
  refine (sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd hm ?_)).symm
  have h1 := abs_le.1 ht; have h2 := abs_le.1 hL
  have h3 := le_abs_self (co (cen Q (nth (mask D V w) (18 + 8 * l + d))) 0)
  have h4 := neg_abs_le (co (cen Q (nth (mask D V w) (18 + 8 * l + d))) 0)
  rw [hQ] at hg ⊢
  rw [abs_lt]; constructor <;> linarith
end MoulinBlock.Engine.Sound
