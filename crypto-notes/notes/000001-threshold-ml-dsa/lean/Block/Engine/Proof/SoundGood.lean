import Block.Engine.Proof.Caps
import Block.Engine.Proof.SoundRing
import Moulin.Proof.Engine.SoundGood
noncomputable section
set_option maxRecDepth 4096
namespace MoulinBlock.Engine
export Moulin.Engine (Cong.refl Sound.cong_of_eq Sound.cong_upload Sound.len2_sub_le Sound.lenSq_le_len2
  Sound.lenSq_nonneg Sound.root_sq Sound.size_le_of_lenSq Sound.size_sub Sound.sum_subtype_le cen_congr cen_self
  cong_cen cong_pos len2_eq lenSq lenSq_nonneg)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Sound
open Classical Finset
variable {G : Setup} {ι κ : Type}

attribute [local irreducible] cen pos upload onCo
variable (D : Scene G) (V : Field G → O) (w : Part G → O) (x : FirstDraws G)
def ownSide : Slot G → O
  | .ph k => D.phase x k | .sk => x.w .sk | .uk => x.w .uk | .e0 r => x.e0 r | .e1 r => x.e1 r | _ => 0
theorem mod0 : modOf 0 = Q := Matrix.cons_val_zero Q ![QK, Q0]
theorem mod1 : modOf 1 = QK := (Matrix.cons_val_one Q ![QK, Q0]).trans (Matrix.cons_val_zero QK ![Q0])
theorem short0 (hs : Short D V w) :
    25 * (len2 fun s : {s // D.Has 0 s} => cen Q (full D V w s)) ≤ 128 ^ 2 * projCap D.L.block := by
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
theorem own_len0 (h : Narrow D x) : (len2 fun s : {s // D.Has 0 s} => ownSide D x s : ℝ) ≤ (2 ^ 60) ^ 2 := by
  refine le_trans ?_ h.1.1
  exact_mod_cast sum_subtype_le (D.Has 0) Slot.ph (fun s hs => by cases s <;> simp [Scene.Has] at hs ⊢)
    (fun s => lenSq (ownSide D x s)) fun _ => lenSq_nonneg _
theorem own_cap (hL : D.L.Fits D.t) (h : Narrow D x) :
    (len2 fun s : {s // D.Has 0 s} => ownSide D x s : ℝ) ≤ phaseCap D.L.block ^ 2 := by
  have e : univ.filter (fun s => D.Has 0 s) = D.cts.image Slot.ph := by ext s; cases s <;> simp [Scene.Has]
  rw [len2_eq, ← sum_subtype (univ.filter fun s => D.Has 0 s) (by simp) fun s => lenSq (ownSide D x s), e,
    sum_image fun a _ b _ h => Slot.ph.inj h]
  exact brief_cts hL h.1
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
  have h1 : size (cen (modOf i) (full D V w t)) ≤ 2 ^ 72 ∧ size (ownSide D x t) ≤ 2 ^ 60 ∧ 2 ^ 80 < modOf i := by
    rcases hi with rfl | rfl
    · rw [mod0]
      have a := lenSq_le_len2 (fun s : {s // D.Has 0 s} => cen Q (full D V w s)) ⟨t, ht⟩
      have b := lenSq_le_len2 (fun s : {s // D.Has 0 s} => ownSide D x s) ⟨t, ht⟩
      have c := short0 D V w hs
      have c' := projCap_le D.L.block
      have d : (len2 fun s : {s // D.Has 0 s} => ownSide D x s) ≤ (2 ^ 60) ^ 2 := by
        exact_mod_cast own_len0 D x hn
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
theorem goodness : Goodness := fun G D V w x hL hw hs hn => by
  refine ⟨fun i => ?_, fun k hk => ?_⟩
  swap
  · have e := rest_eq D V w x hw hs hn (.ph k) 0 (.inl rfl) ⟨rfl, hk⟩
    rw [mod0] at e; exact e
  fin_cases i
  · have c := short0 D V w hs
    have := len2_sub_le _ _ (by positivity) (phaseCap_pos _).le (root_sq (t := projCap D.L.block)
      (by exact_mod_cast (projCap_pos _).le) (by exact_mod_cast c)) (own_cap D x hL hn)
    have e := funext fun s : {s // D.Has 0 s} => rest_eq D V w x hw hs hn s 0 (.inl rfl) s.2
    rw [mod0] at e
    exact (congrArg (fun v => (len2 v : ℝ)) e).trans_le this
  · have c := short1 D V w hs
    have := len2_sub_le _ _ (B := 1120) (by positivity) (by positivity) (root_sq (t := 5 * 2 ^ 39) (by positivity)
      (by exact_mod_cast c)) (by exact_mod_cast own_len1 D x hn)
    have e := funext fun s : {s // D.Has 1 s} => rest_eq D V w x hw hs hn s 1 (.inr rfl) s.2
    rw [mod1] at e
    exact (congrArg (fun v => (len2 v : ℝ)) e).trans_le this
end MoulinBlock.Engine.Sound
