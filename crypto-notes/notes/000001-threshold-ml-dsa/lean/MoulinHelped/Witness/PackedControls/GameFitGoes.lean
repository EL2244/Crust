import MoulinHelped.Witness.PackedControls.GameFitRel
import MoulinHelped.Witness.PackedControls.WalkBuild
open Common MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.Ablation.Game.Fit
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup}

theorem Z_curve (f : ℕ) (c : ℕ → Vals) (e : ℕ) : Z (curve f c e) = curve f (fun k => Z (c k)) e := by
  funext n
  simp only [Z, curve, Finset.sum_apply, Pi.smul_apply]
  split_ifs
  · ext
    · simp [Prod.fst_sum, smul_eq_mul]
    · simp [Prod.snd_sum, smul_eq_mul]
  · rfl
theorem cut_Z (v : Vals) : cut (24, 0) (Z v) = Z (cut (24, 0) v) := by
  funext n; simp only [cut, Z]; split_ifs <;> simp_all
theorem skip_Z (v : Vals) : skip (24, 0) (Z v) = skip (24, 0) v := by
  funext n; simp only [skip, Z]; split_ifs with h h' h'
  · omega
  · omega
  · rfl
  · rfl
theorem quad_Z (v : Vals) {n : ℕ} (hn : n ≤ 8) : quad (Z v) n = quad v n := by
  simp only [quad, wide, skip, Z]
  congr 1
  funext c
  rw [if_neg (by have := c.2; omega)]

theorem test17_Z {t : Task G} (hx : Set.InjOn G.point t.parties) (h128 : ∀ a ∈ t.parties, G.point a ≤ 128) (hd : deg t + 1 ≤ #t.parties)
    {γ γ' : ℕ → Broadcast G} (hc : course t γ' = course t γ) (hl : ∀ j, (γ' 17).list j = Z ((γ 17).list j))
    (h : Test t γ 17) : Test t γ' 17 := by
  rw [test_seventeen] at h ⊢
  obtain ⟨p, hp, w, hw, he⟩ := h
  have hcur : ∀ j ∈ t.parties, cut (24, 0) ((γ' 17).list j) = curve (deg t) (fun k => Z (p k)) (G.point j) := fun j hj => by
    rw [hl j, cut_Z, fit_spec hp j hj, Z_curve]
  obtain ⟨p', hp'⟩ := fit_of_curve hcur
  have hpp : ∀ k ≤ deg t, p' k = Z (p k) := fit_unique hx h128 hd hp' hcur
  have hcv : ∀ e, curve (deg t) p' e = Z (curve (deg t) p e) := fun e => by
    rw [Z_curve]; unfold curve
    exact sum_congr rfl fun k hk => by rw [hpp k (by simp at hk; omega)]
  have hkw : (fun j => skip (24, 0) ((γ' 17).list j)) = fun j => skip (24, 0) ((γ 17).list j) :=
    funext fun j => by rw [hl j, skip_Z]
  refine ⟨p', hp', w, by rw [hkw]; exact hw, ?_⟩
  simp only [hc, hcv, quad_Z _ (le_refl 8), quad_Z _ (show 0 ≤ 8 by omega)]
  exact he

variable {t : Task G} (r : ℕ → Broadcast G) (T : Table G) (K : Party G → Party G → PairStreams × PairStreams) (δ : Party G → ℕ → Pair)

theorem Z_zero : Z 0 = 0 := by funext n; simp only [Z]; split_ifs <;> rfl

theorem goes_fit (ok : Ok t) (hr3 : #(r 3).audited = t.audits ∧ (r 3).audited ⊆ range t.candidates) (i : Party G)
    (hx : Set.InjOn G.point t.parties) (h128 : ∀ a ∈ t.parties, G.point a ≤ 128) (hd : deg t + 1 ≤ #t.parties)
    (hgo : Goes t (Walk.γC t r T K δ (fun _ _ _ => 0) (Walk.textGives t) textCopy) 17) :
    Goes t (Walk.γC t r T K δ (bumpAt t i) (Walk.textGives t) fitCopy) 17 := by
  obtain ⟨h1, h2, h3, -⟩ := fit_rel r T K δ ok hr3 i 16 le_rfl
  have hlow : ∀ e ≤ 16, Walk.γC t r T K δ (bumpAt t i) (Walk.textGives t) fitCopy e =
      Walk.γC t r T K δ (fun _ _ _ => 0) (Walk.textGives t) textCopy e := fun e he => by
    simp only [Walk.γC]
    rw [Walk.buildS_fst_le t r T K δ (bumpAt t i) (Walk.saidC t fitCopy) (Walk.textGives t) (m := e) (n := 16) (n' := 18) he
        (by omega),
      Walk.buildS_fst_le t r T K δ (fun _ _ _ => 0) (Walk.saidC t textCopy) (Walk.textGives t) (m := e) (n := 16) (n' := 18) he
        (by omega)]
    exact congrFun h1 e
  have h17 : ∀ j, (Walk.γC t r T K δ (bumpAt t i) (Walk.textGives t) fitCopy 17).list j =
      Z ((Walk.γC t r T K δ (fun _ _ _ => 0) (Walk.textGives t) textCopy 17).list j) := by
    intro j
    simp only [Walk.γC]
    rw [Walk.buildS_fst_le t r T K δ (bumpAt t i) (Walk.saidC t fitCopy) (Walk.textGives t) (m := 17) (n := 17) (n' := 18)
        le_rfl (by omega),
      Walk.buildS_fst_le t r T K δ (fun _ _ _ => 0) (Walk.saidC t textCopy) (Walk.textGives t) (m := 17) (n := 17) (n' := 18)
        le_rfl (by omega),
      Walk.buildS_fst_new t r T K δ (bumpAt t i) (Walk.saidC t fitCopy) (Walk.textGives t) 16,
      Walk.buildS_fst_new t r T K δ (fun _ _ _ => 0) (Walk.saidC t textCopy) (Walk.textGives t) 16]
    show (Walk.saidC t fitCopy (Bf t r T K δ i 16).1 (Bf t r T K δ i 16).2 17 j).entry j =
      Z ((Walk.saidC t textCopy (Bt t r T K δ 16).1 (Bt t r T K δ 16).2 17 j).entry j)
    rw [h1]
    simp only [Walk.saidC, fitCopy, textCopy]
    split_ifs with hj
    · have hb : (sentAtG t (Bt t r T K δ 16).1 j 17).body ((Bf t r T K δ i 16).2 j) =
          (sentAtG t (Bt t r T K δ 16).1 j 17).body ((Bt t r T K δ 16).2 j) := by
        by_cases hji : j = i
        · subst hji
          refine blindFree shapes G t ok _ j 17 _ _ (fun _ => ?_) h3
          rw [test_three, buildS_audited]; exact hr3
        · rw [h2 j hji]
      rw [hb]
      simp only [sentAtG, if_true, sentAt_seventeen, listSent, if_pos hj, gateG_eq]
    · exact Z_zero.symm ▸ rfl
  intro e he
  rcases (show e ≤ 16 ∨ e = 17 by omega) with he' | rfl
  · exact (test_congr fun e' he'' => (hlow e' (by omega)).symm).1 (hgo e (by omega))
  · refine test17_Z hx h128 hd (course_congr fun e' he' => hlow e' he') h17 (hgo 17 le_rfl)
end MoulinHelped.Packed.Ablation.Game.Fit
