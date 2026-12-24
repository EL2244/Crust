import Ml87.Glaze.Moulin.Proof.Engine.SoundRing
-- A copy of `Moulin.Proof.Engine.SoundGood`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Sound
open Classical Finset
variable {G : Setup} {ι κ : Type}

theorem sum_sub_sq_le (s : Finset κ) (f g : κ → ℝ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hf : ∑ i ∈ s, f i ^ 2 ≤ A ^ 2)
    (hg : ∑ i ∈ s, g i ^ 2 ≤ B ^ 2) : ∑ i ∈ s, (f i - g i) ^ 2 ≤ (A + B) ^ 2 := by
  have h1 : (∑ i ∈ s, f i * g i) ^ 2 ≤ (A * B) ^ 2 := (sum_mul_sq_le_sq_mul_sq s f g).trans (by
    rw [mul_pow]; exact mul_le_mul hf hg (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  have h2 := (abs_le_of_sq_le_sq' h1 (mul_nonneg hA hB)).1
  have h3 : ∑ i ∈ s, (f i - g i) ^ 2 = ∑ i ∈ s, f i ^ 2 - 2 * ∑ i ∈ s, f i * g i + ∑ i ∈ s, g i ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  nlinarith
theorem len2_cast [Fintype ι] (v : ι → O) :
    (len2 v : ℝ) = ∑ p ∈ (univ : Finset ι) ×ˢ range 16384, (co (v p.1) p.2 : ℝ) ^ 2 := by
  rw [sum_product, len2]; push_cast; rfl
theorem len2_sub_le [Fintype ι] (a b : ι → O) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : (len2 a : ℝ) ≤ A ^ 2)
    (hb : (len2 b : ℝ) ≤ B ^ 2) : (len2 (fun s => a s - b s) : ℝ) ≤ (A + B) ^ 2 := by
  rw [len2_cast] at *
  simp only [co_sub, Int.cast_sub]
  exact sum_sub_sq_le _ _ _ hA hB ha hb
theorem sum_subtype_le [Fintype ι] [Fintype κ] (p : ι → Prop) (e : κ → ι) (he : ∀ s, p s → ∃ k, e k = s) (f : ι → ℤ)
    (hf : ∀ s, 0 ≤ f s) : ∑ s : {s // p s}, f s ≤ ∑ k, f (e k) := by
  choose g hg using he
  have hi : Function.Injective fun s : {s // p s} => g s s.2 := fun a b h =>
    Subtype.ext (by rw [← hg a a.2, ← hg b b.2]; exact congrArg e h)
  calc ∑ s : {s // p s}, f s = ∑ s : {s // p s}, f (e (g s s.2)) := sum_congr rfl fun s _ => by rw [hg]
    _ = ∑ k ∈ univ.image fun s : {s // p s} => g s s.2, f (e k) := (sum_image (f := fun k => f (e k)) hi.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hf _
theorem cong_upload (up : O) : Cong Q ((π0 : ℤ) • upload up) (up - cen π0 (pos Q up)) := by
  set y := pos Q up - cen π0 (pos Q up) with hy
  have h0 : Cong π0 y 0 := cong_sub_zero.2 (cong_cen π0 _).symm
  have h1 : (π0 : ℤ) • onCo (· / (π0 : ℤ)) y = y := ext_co fun i hi => by
    rw [co_smul, co_onCo, if_pos hi]
    have := (cong_iff _ _ _).1 h0 i
    rw [co_zero] at this
    exact Int.mul_ediv_cancel' (Int.modEq_zero_iff_dvd.1 this)
  obtain ⟨z, hz⟩ := (cong_iff_smul ..).1 (cong_pos (π1 * π2 * π3) (onCo (· / (π0 : ℤ)) y))
  have h2 : Cong Q ((π0 : ℤ) • upload up) y := (cong_iff_smul ..).2 ⟨z, by
    rw [← h1, upload, ← hy, ← smul_sub, hz, smul_smul]; congr 1⟩
  exact h2.trans ((cong_pos Q up).sub (Cong.refl _ _))
attribute [local irreducible] cen pos upload onCo
variable (D : Scene G) (V : Field G → O) (w : Part G → O) (x : FirstDraws G)
def ownSide : Slot G → O
  | .ph k => D.phase x k | .sk => x.w .sk | .uk => x.w .uk | .e0 r => x.e0 r | .e1 r => x.e1 r | _ => 0
theorem mod0 : modOf 0 = Q := Matrix.cons_val_zero Q ![QK, Q0]
theorem mod1 : modOf 1 = QK := (Matrix.cons_val_one Q ![QK, Q0]).trans (Matrix.cons_val_zero QK ![Q0])
theorem short0 (hs : Short D V w) :
    25 * (len2 fun s : {s // D.Has 0 s} => cen Q (full D V w s)) ≤ 128 ^ 2 * (17 * 2 ^ 127) := by
  have := hs 0; rw [fullLen, mod0] at this; exact this
theorem short1 (hs : Short D V w) :
    25 * (len2 fun s : {s // D.Has 1 s} => cen QK (full D V w s)) ≤ 128 ^ 2 * (5 * 2 ^ 39) := by
  have := hs 1; rw [fullLen, mod1] at this; exact this
theorem rest_cong (hw : Cong Q (cen QK (w .sk)) (w .sk)) (t : Slot G) (i : Fin 3) (hi : i = 0 ∨ i = 1) (ht : D.Has i t) :
    ∃ y, Cong (modOf i) y (cen (modOf i) (full D V w t) - ownSide D x t) ∧
      (D.rest V (D.first x) (cen QK (w .sk) - x.w .sk, cen QK (w .uk) - x.w .uk) t = cen (modOf i) y ∨
        D.rest V (D.first x) (cen QK (w .sk) - x.w .sk, cen QK (w .uk) - x.w .uk) t =
          cen (modOf i) (full D V w t) - ownSide D x t) := by
  have hs := cong_cen QK (w .sk); have hu := cong_cen QK (w .uk)
  have fin {N : ℕ} {y : O} {t : Slot G} (h : Cong N y (full D V w t - ownSide D x t)) :
      Cong N y (cen N (full D V w t) - ownSide D x t) := h.trans ((cong_cen N _).symm.sub (Cong.refl _ _))
  have one (h : (i : ℕ) = 1) : i = 1 := Fin.ext h
  cases t with
  | ph k =>
    have hk : k ∈ D.cts := ht.2
    obtain rfl : i = 0 := Fin.ext ht.1
    rw [mod0]
    refine ⟨_, fin (N := Q) ?_, .inl rfl⟩
    rw [show D.first x 0 (.ct k) = upload (D.s.a k * x.w .sk + x.nz k + 0) from if_pos hk]
    simp only [add_zero, smul_sub, full, shownSide, Scene.secret, ownSide, Scene.phase]
    have e (A a s sk nz res : O) : A - (a * sk + nz - res) - a * (s - sk) = A + -(a * s) - (nz - res) := by ring
    exact (((Cong.refl Q _).sub (cong_upload _)).sub ((Cong.refl Q _).mul (hw.sub (Cong.refl Q _)))).trans
      (cong_of_eq (e ..))
  | sk =>
    obtain rfl := one ht
    rw [mod1]
    exact ⟨_, Cong.refl _ _, .inr (by simp [Scene.rest, full, shownSide, Scene.secret, ownSide])⟩
  | uk =>
    obtain rfl := one ht
    rw [mod1]
    exact ⟨_, Cong.refl _ _, .inr (by simp [Scene.rest, full, shownSide, Scene.secret, ownSide])⟩
  | e0 r =>
    obtain rfl := one ht
    rw [mod1]
    refine ⟨_, fin (N := QK) ?_, .inl rfl⟩
    rw [show D.first x 0 (.ka r) = pos QK (D.s.ka r * x.w .sk + x.e0 r + 0) from rfl]
    simp only [add_zero, full, shownSide, Scene.secret, ownSide]
    refine (((Cong.refl QK _).sub (cong_pos _ _)).sub ((Cong.refl QK _).mul (hs.sub (Cong.refl QK _)))).trans
      (cong_of_eq (by ring))
  | e1 r =>
    obtain rfl := one ht
    rw [mod1]
    refine ⟨_, fin (N := QK) ?_, .inl rfl⟩
    have e (B gs gh ka u uh e1 : O) : B - (gh - ka * uh + e1 + 0) - (gs - gh) + ka * (u - uh) = B + -(gs - ka * u) - e1 := by
      ring
    have h := (hs.sub (Cong.refl QK (x.w .sk))).smul Γ
    rw [smul_sub Γ (w .sk)] at h
    rw [show D.first x 0 (.kb r) = pos QK (Γ • x.w .sk - D.s.ka r * x.w .uk + x.e1 r + 0) from rfl,
      show full D V w (.e1 r) = V (.kb r) + -(Γ • w .sk - D.s.ka r * w .uk) from rfl]
    exact ((((Cong.refl QK _).sub (cong_pos _ _)).sub h).add ((Cong.refl QK _).mul (hu.sub (Cong.refl QK _)))).trans
      (cong_of_eq (e ..))
  | rk => rcases hi with rfl | rfl <;> simp [Scene.Has] at ht
  | e2 => rcases hi with rfl | rfl <;> simp [Scene.Has] at ht
  | e3 => rcases hi with rfl | rfl <;> simp [Scene.Has] at ht
theorem own_len0 (h : Narrow D x) : (len2 fun s : {s // D.Has 0 s} => ownSide D x s : ℝ) ≤ (2 ^ (59.05 : ℝ)) ^ 2 := by
  refine le_trans ?_ h.1
  exact_mod_cast sum_subtype_le (D.Has 0) Slot.ph (fun s hs => by cases s <;> simp [Scene.Has] at hs ⊢)
    (fun s => lenSq (ownSide D x s)) fun _ => lenSq_nonneg _
theorem own_len1 (h : Narrow D x) : (len2 fun s : {s // D.Has 1 s} => ownSide D x s) ≤ 1120 ^ 2 := by
  refine le_trans ?_ h.2
  have := sum_subtype_le (D.Has 1) (Sum.elim (Sum.elim ![Slot.sk, .uk] Slot.e0) Slot.e1) (fun s hs => by
    cases s <;> simp [Scene.Has] at hs ⊢) (fun s => lenSq (ownSide D x s)) fun _ => lenSq_nonneg _
  simpa [len2_eq, ownSide, Fintype.sum_sum_type, Fin.sum_univ_two] using this
theorem rest_eq (hw : Cong Q (cen QK (w .sk)) (w .sk)) (hs : Short D V w) (hn : Narrow D x) (t : Slot G) (i : Fin 3)
    (hi : i = 0 ∨ i = 1) (ht : D.Has i t) : D.rest V (D.first x) (cen QK (w .sk) - x.w .sk, cen QK (w .uk) - x.w .uk) t =
      cen (modOf i) (full D V w t) - ownSide D x t := by
  obtain ⟨y, hy, h | h⟩ := rest_cong D V w x hw t i hi ht
  swap; · exact h
  have hp : ((2 : ℝ) ^ (59.05 : ℝ)) ^ 2 ≤ (2 ^ 60) ^ 2 := by
    have : (2 : ℝ) ^ (59.05 : ℝ) ≤ 2 ^ ((60 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_natCast] at this; gcongr
  have h1 : size (cen (modOf i) (full D V w t)) ≤ 2 ^ 71 ∧ size (ownSide D x t) ≤ 2 ^ 60 ∧ 2 ^ 80 < modOf i := by
    rcases hi with rfl | rfl
    · rw [mod0]
      have a := lenSq_le_len2 (fun s : {s // D.Has 0 s} => cen Q (full D V w s)) ⟨t, ht⟩
      have b := lenSq_le_len2 (fun s : {s // D.Has 0 s} => ownSide D x s) ⟨t, ht⟩
      have c := short0 D V w hs
      have d : (len2 fun s : {s // D.Has 0 s} => ownSide D x s) ≤ (2 ^ 60) ^ 2 := by
        exact_mod_cast (own_len0 D x hn).trans hp
      exact ⟨size_le_of_lenSq (x := cen Q _) (by push_cast; linarith), size_le_of_lenSq (by push_cast; linarith),
        show _ < Q by norm_num⟩
    · rw [mod1]
      have a := lenSq_le_len2 (fun s : {s // D.Has 1 s} => cen QK (full D V w s)) ⟨t, ht⟩
      have b := lenSq_le_len2 (fun s : {s // D.Has 1 s} => ownSide D x s) ⟨t, ht⟩
      have c := short1 D V w hs
      have d := own_len1 D x hn
      exact ⟨size_le_of_lenSq (x := cen QK _) (by push_cast; linarith), size_le_of_lenSq (by push_cast; linarith),
        show _ < QK by norm_num⟩
  rw [h, cen_congr hy, cen_self]
  have := size_sub (cen (modOf i) (full D V w t)) (ownSide D x t)
  omega
theorem root_sq {n : ℤ} {t : ℝ} (ht : 0 ≤ t) (h : 25 * (n : ℝ) ≤ 128 ^ 2 * t) : (n : ℝ) ≤ (128 * √(t / 25)) ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
theorem goodness : Goodness := fun G D V w x hw hs hn => by
  refine ⟨fun i => ?_, fun k hk => ?_⟩
  swap
  · have e := rest_eq D V w x hw hs hn (.ph k) 0 (.inl rfl) ⟨rfl, hk⟩
    rw [mod0] at e; exact e
  fin_cases i
  · have c := short0 D V w hs
    have := len2_sub_le _ _ (by positivity) (by positivity) (root_sq (t := 17 * 2 ^ 127) (by positivity)
      (by exact_mod_cast c)) (own_len0 D x hn)
    have e := funext fun s : {s // D.Has 0 s} => rest_eq D V w x hw hs hn s 0 (.inl rfl) s.2
    rw [mod0] at e
    exact (congrArg (fun v => (len2 v : ℝ)) e).trans_le this
  · have c := short1 D V w hs
    have := len2_sub_le _ _ (B := 1120) (by positivity) (by positivity) (root_sq (t := 5 * 2 ^ 39) (by positivity)
      (by exact_mod_cast c)) (by exact_mod_cast own_len1 D x hn)
    have e := funext fun s : {s // D.Has 1 s} => rest_eq D V w x hw hs hn s 1 (.inr rfl) s.2
    rw [mod1] at e
    exact (congrArg (fun v => (len2 v : ℝ)) e).trans_le this
end Moulin.Engine.Sound
