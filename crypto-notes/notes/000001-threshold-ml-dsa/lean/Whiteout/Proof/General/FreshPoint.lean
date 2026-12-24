import Whiteout.Statement.Simulator.Games
/-! # The point of the forgery is not programmed -/

open scoped ENNReal BigOperators Classical Matrix
namespace Whiteout.General.FreshPoint
variable {τ : Ty} (P : Par τ) (𝒜 : Adv τ)
def Signed (h : Hist τ) (m : τ.Msg) : Prop := ∃ i ct wh, (Qry.s2 i ct, Rsp.wh wh) ∈ h ∧ ct.1.1 = m

lemma Signed.cons {h : Hist τ} {m : τ.Msg} (x : Qry τ × Rsp τ) (H : Signed h m) : Signed (x :: h) m := by
  obtain ⟨i, ct, wh, a, b⟩ := H
  exact ⟨i, ct, wh, List.mem_cons_of_mem _ a, b⟩

structure Inv (x : X4 τ) : Prop where
  tp : ∀ p, x.1.tp p ≠ none → Signed x.1.b.view.2 p.1
  h : ∀ p c, (Qry.h p, Rsp.ct c) ∈ x.1.b.view.2 → Signed x.1.b.view.2 p.1 ∨ x.2 p = some c

lemma Inv.grow {x x' : X4 τ} (I : Inv x) (q : Qry τ) (r : Rsp τ)
    (hv : x'.1.b.view.2 = (q, r) :: x.1.b.view.2) (hq : ∀ p, q ≠ Qry.h p) (ht : x'.1.tp = x.1.tp)
    (ho : ∀ p c, x.2 p = some c → x'.2 p = some c) : Inv x' := by
  refine ⟨fun p hp => ?_, fun p c hp => ?_⟩
  · rw [hv]; exact (I.tp p (ht ▸ hp)).cons _
  · rw [hv] at hp ⊢
    rcases List.mem_cons.1 hp with e | hp
    · exact absurd (Prod.mk.inj e).1.symm (hq p)
    · exact (I.h p c hp).imp (·.cons _) (ho p c)

lemma fill_keep {t t' : Tab τ} {E : Set τ.Pt} (h : t' ∈ (fill t E).support) {p : τ.Pt} {c : τ.CT}
    (hp : t p = some c) : t' p = some c := by
  simp only [fill, PMF.support_map, Set.mem_image] at h
  obtain ⟨g, -, rfl⟩ := h
  by_cases e : p ∈ E <;> simp [e, hp]

lemma fill_def {t t' : Tab τ} {E : Set τ.Pt} (h : t' ∈ (fill t E).support) {p : τ.Pt} (hp : p ∈ E) :
    t' p = some (t'.get p) := by
  simp only [fill, PMF.support_map, Set.mem_image] at h
  obtain ⟨g, -, rfl⟩ := h
  simp [Tab.get, hp]

lemma hcm_view {b b' : Base τ} {i : τ.Pa} {wh : τ.Wh} (h : b' ∈ (b.hcm i wh).support) :
    ∃ r, b'.view = say b.view (.hcm i wh) r := by
  unfold Base.hcm at h
  split at h
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at h
    exact ⟨_, by rw [h]; rfl⟩
  · simp only [PMF.support_map, Set.mem_image] at h
    obtain ⟨cm, -, rfl⟩ := h
    split_ifs <;> exact ⟨_, rfl⟩

lemma s1_view {b b' : Base τ} {i : τ.Pa} {kc : τ.Kc} (h : b' ∈ (b.s1 P i kc).support) :
    ∃ r, b'.view = say b.view (.s1 i kc) r := by
  unfold Base.s1 at h
  split_ifs at h
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at h
    exact ⟨_, by rw [h]; rfl⟩
  · simp only [PMF.support_map, Set.mem_image] at h
    obtain ⟨cm, -, rfl⟩ := h
    split_ifs <;> exact ⟨_, rfl⟩

lemma ex_view (b : Base τ) (i : τ.Pa) (ct : τ.Ct) : (b.ex P i ct).view = say b.view (.ex i ct) .bot := by
  unfold Base.ex; split <;> rfl

lemma plain_view {y y' : Y4 τ} {g : τ.Pt → τ.CT} (h : y' ∈ (y.plain P 𝒜 g).support) :
    y'.tp = y.tp ∧ ∃ r, y'.b.view = say y.b.view (𝒜.next y.b.view) r ∧
      ∀ p, 𝒜.next y.b.view = .h p → r = .ct ((y.tp p).getD (g p)) := by
  unfold Y4.plain at h
  cases hq : 𝒜.next y.b.view with
  | hcm i wh =>
    simp only [hq, PMF.support_map, Set.mem_image] at h
    obtain ⟨b, hb, rfl⟩ := h
    obtain ⟨r, hr⟩ := hcm_view hb
    exact ⟨rfl, r, hr, by simp⟩
  | h p =>
    simp only [hq, PMF.support_pure, Set.mem_singleton_iff] at h
    subst h
    exact ⟨rfl, _, rfl, by rintro p' ⟨⟩; rfl⟩
  | s1 i kc =>
    simp only [hq, PMF.support_map, Set.mem_image] at h
    obtain ⟨b, hb, rfl⟩ := h
    obtain ⟨r, hr⟩ := s1_view P hb
    exact ⟨rfl, r, hr, by simp⟩
  | s2 i ct =>
    simp only [hq] at h
    split_ifs at h
    · simp only [PMF.support_map, Set.mem_image] at h
      obtain ⟨r, -, rfl⟩ := h
      exact ⟨rfl, _, rfl, by simp⟩
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at h
      subst h
      exact ⟨rfl, _, rfl, by simp⟩
  | s3 i ct whs =>
    simp only [hq] at h
    split at h
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at h
      subst h
      exact ⟨rfl, _, rfl, by simp⟩
    · by_cases hc : y.b.chk3 P ct whs
      · rw [if_pos hc] at h
        split at h
        · simp only [PMF.support_pure, Set.mem_singleton_iff] at h
          subst h
          exact ⟨rfl, _, rfl, by simp⟩
        · simp only [PMF.support_map, Set.mem_image] at h
          obtain ⟨v, -, rfl⟩ := h
          exact ⟨rfl, _, rfl, by simp⟩
      · rw [if_neg hc] at h
        simp only [PMF.support_pure, Set.mem_singleton_iff] at h
        subst h
        exact ⟨rfl, _, rfl, by simp⟩
  | ex i ct =>
    simp only [hq, PMF.support_pure, Set.mem_singleton_iff] at h
    subst h
    exact ⟨rfl, _, ex_view P _ _ _, by simp⟩

theorem inv_start (t : τ.G) {x : X4 τ} (h : x ∈ (startX P t).support) : Inv x := by
  simp only [startX, PMF.support_map, Set.mem_image] at h
  obtain ⟨sc, -, rfl⟩ := h
  exact ⟨fun p hp => absurd rfl hp, fun p c hp => by simp [Y4.start, Base.start] at hp⟩

theorem inv_plain {y y' : Y4 τ} {t t' : Tab τ} (I : Inv (y, t))
    (ht : t' ∈ (fill t (y.ask P 𝒜)).support)
    (hy : y' ∈ (y.plain P 𝒜 (restrict (y.ask P 𝒜) t')).support) : Inv (y', t') := by
  obtain ⟨htp, r, hv, hr⟩ := plain_view P 𝒜 hy
  have hv2 : y'.b.view.2 = (𝒜.next y.b.view, r) :: y.b.view.2 := by rw [hv]; rfl
  by_cases hq : ∃ p, 𝒜.next y.b.view = .h p
  · obtain ⟨p, hq⟩ := hq
    refine ⟨fun p' hp => ?_, fun p' c hp => ?_⟩
    · show Signed y'.b.view.2 p'.1
      rw [hv2]; exact (I.tp p' (by simpa [htp] using hp)).cons _
    · show Signed y'.b.view.2 p'.1 ∨ t' p' = some c
      change _ ∈ y'.b.view.2 at hp
      rw [hv2] at hp ⊢
      rcases List.mem_cons.1 hp with e | hp
      · obtain ⟨e1, e2⟩ := Prod.mk.inj e
        rw [hq] at e1
        obtain rfl : p' = p := by injection e1
        rw [hr p' hq] at e2
        have e3 : c = (y.tp p').getD (restrict (y.ask P 𝒜) t' p') := by injection e2
        cases htp' : y.tp p' with
        | some c' => exact Or.inl ((I.tp p' (by simp [htp'])).cons _)
        | none =>
          have hm : p' ∈ y.ask P 𝒜 := by simp [Y4.ask, hq, htp']
          right
          rw [e3, htp', fill_def ht hm]
          simp [restrict, hm]
      · exact (I.h p' c hp).imp (·.cons _) (fill_keep ht)
  · exact I.grow (x' := (y', t')) _ r hv2 (fun p e => hq ⟨p, e⟩) htp fun p c => fill_keep ht

theorem inv_plainX {x x' : X4 τ} (I : Inv x) (h : x' ∈ (plainX P 𝒜 x).support) : Inv x' := by
  simp only [plainX, PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at h
  obtain ⟨t', ht, y', hy, rfl⟩ := h
  exact inv_plain P 𝒜 (y := x.1) (t := x.2) I ht hy

theorem inv_afterOpen {y : Y4 τ} {t : Tab τ} (I : Inv (y, t)) (i : τ.Pa) (ct : τ.Ct)
    (J : Option τ.Ch) (cts : Fin τ.K2 → τ.CT) (om : τ.G) :
    Inv (y.afterOpen P i ct J cts om, t) := by
  have hv : (y.afterOpen P i ct J cts om).b.view.2 =
      (Qry.s2 i ct, Rsp.wh (P.whOf y.df ct i om)) :: y.b.view.2 := rfl
  refine ⟨fun p hp => ?_, fun p c hp => ?_⟩
  · show Signed (y.afterOpen P i ct J cts om).b.view.2 p.1
    rw [hv]
    by_cases e : ∃ j, P.pts y.b.view.1.1 ct (y.b.Wat P i ct (P.whOf y.df ct i om)) j = p
    · obtain ⟨j, rfl⟩ := e
      exact ⟨i, ct, _, List.mem_cons_self, rfl⟩
    · refine (I.tp p ?_).cons _
      simpa [Y4.afterOpen, e] using hp
  · show Signed (y.afterOpen P i ct J cts om).b.view.2 p.1 ∨ t p = some c
    change _ ∈ (y.afterOpen P i ct J cts om).b.view.2 at hp
    rw [hv] at hp ⊢
    rcases List.mem_cons.1 hp with e | hp
    · simp at e
    · exact (I.h p c hp).imp (·.cons _) id

theorem inv_afterReveal {y : Y4 τ} {t : Tab τ} (I : Inv (y, t)) (z : τ.Z) :
    Inv (y.afterReveal P 𝒜 z, t) := by
  unfold Y4.afterReveal
  split
  · split
    · exact I.grow _ _ rfl (by simp) rfl fun _ _ h => h
    · exact I
  · exact I

theorem inv_afterWithdraw {y : Y4 τ} {t : Tab τ} (I : Inv (y, t)) : Inv (y.afterWithdraw P 𝒜, t) := by
  unfold Y4.afterWithdraw
  split
  · rename_i i ct _
    exact I.grow (.ex i ct) .bot (by show (y.b.ex P i ct).view.2 = _; rw [ex_view]; rfl) (by simp) rfl
      fun _ _ h => h
  · exact I

theorem win_table {x : X4 τ} (I : Inv x) (hw : Win P 𝒜 x.1.b.view) :
    x.2 ((𝒜.out x.1.b.view).1, P.w1Of x.1.b.view.1.1 (𝒜.out x.1.b.view).2) =
        some (P.ctOf (𝒜.out x.1.b.view).2) ∧
      P.normOK x.1.b.view.1.1 (𝒜.out x.1.b.view).2 := by
  obtain ⟨h1, h2, h3⟩ := hw
  refine ⟨?_, h1⟩
  rcases I.h _ _ h2 with ⟨i, ct, wh, a, b⟩ | h
  · exact absurd b (h3 i ct wh a)
  · exact h

theorem pub_start (t : τ.G) {x : X4 τ} (h : x ∈ (startX P t).support) : x.1.b.view.1.1 = t := by
  simp only [startX, PMF.support_map, Set.mem_image] at h
  obtain ⟨sc, -, rfl⟩ := h
  rfl

theorem pub_plain {y y' : Y4 τ} {g : τ.Pt → τ.CT} (h : y' ∈ (y.plain P 𝒜 g).support) :
    y'.b.view.1 = y.b.view.1 := by
  obtain ⟨-, r, hv, -⟩ := plain_view P 𝒜 h
  rw [hv]; rfl

theorem pub_plainX {x x' : X4 τ} (h : x' ∈ (plainX P 𝒜 x).support) :
    x'.1.b.view.1 = x.1.b.view.1 := by
  simp only [plainX, PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at h
  obtain ⟨t', -, y', hy, rfl⟩ := h
  exact pub_plain P 𝒜 hy

theorem pub_afterReveal (y : Y4 τ) (z : τ.Z) : (y.afterReveal P 𝒜 z).b.view.1 = y.b.view.1 := by
  unfold Y4.afterReveal
  split
  · split <;> rfl
  · rfl

theorem pub_afterWithdraw (y : Y4 τ) : (y.afterWithdraw P 𝒜).b.view.1 = y.b.view.1 := by
  unfold Y4.afterWithdraw
  split
  · rename_i i ct _
    show (y.b.ex P i ct).view.1 = _
    rw [ex_view]; rfl
  · rfl

end Whiteout.General.FreshPoint
