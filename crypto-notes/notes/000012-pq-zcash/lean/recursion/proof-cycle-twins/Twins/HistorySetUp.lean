import Twins.HistoryLastStep
/-! The unfolding theorem with history formats and set-up; the last term is δ_K. -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} {U : HTy} [Fintype T.V] [Nonempty T.V] {J : Type} [Fintype J] {fam : T.PD → J} {p εf εh : ℝ} {ε : J → ℝ}
  {t : J → ℕ} {a k q n m Q s0 : ℕ} {α : Type}
theorem twin_verifier_hist_setup {su : Sys.P T α} {Sig : L T → Sys T} (V : SetUp su Sig) (bd : L T → Com T) (Hs : L T → List (HSys T U))
    (A : L T → WorldMemo T) (e0 : 0 ≤ εh) (hyp : ∀ D, (Sig D).SoundBoth (bd D) ∧ (Sig D).SoundH (bd D) (Hs D) ∧
      (Sig D).RareRows fam p ε t εf a ∧ (Hs D).length = m ∧ (∀ H ∈ Hs D, ∀ t b x, dens (H.bad t b x) ≤ εh) ∧
      (A D).Cheap (Sig D) k ∧ (A D).Bound q n)
    (h0 : ∀ r D, Ends su [] r D → (Sig D).sizeH (Hs D) D ≤ s0 ∧ ∀ H ∈ Hs D, ∀ y ∈ D, H.parse y.1 = none)
    (hQ : Q = s0 + q + n * (k + 1)) :
    ex (fun _ D0 => pr ((A D0).prog ((Sig D0).plus (Hs D0)) (bd D0) ∅) D0 fun E =>
      ¬ ((Sig D0).AlwaysLast (((Sig D0).plus (Hs D0)).AccBoth (bd D0)) D0 E ∧
        (Sig D0).HistsLast (Hs D0) (((Sig D0).plus (Hs D0)).AccBoth (bd D0)) D0 E)) su [] ≤
      kapRows p ε t εf a Q + Q * p + m * (Q * εh + Q ^ 2 * p / 2) + pr su [] fun D => ¬ (Sig D).Keys D := by
  have p0 := (dens_nonneg _).trans ((hyp []).2.2.1.dg (Sig []).zero)
  rw [add_assoc (kapRows ..)]
  refine le_trans ?_ (add_le_add (add_le_add (budget_setup V (fun D => (hyp D).2.2.1)
    (fun D => (A D).prog ((Sig D).plus (Hs D)) (bd D) ∅) Q) (ex_const (P := su) (D := []) _).le) le_rfl)
  rw [pr, ← ex_add, ← ex_add]
  refine ex_mono fun r D x => ?_
  by_cases K : (Sig D).Keys D
  swap
  · rw [if_pos K]
    exact pr_le_one.trans (le_add_of_nonneg_left (add_nonneg pr_nonneg (by positivity)))
  rw [if_neg (not_not.2 K), add_zero, ← add_assoc]
  obtain ⟨Z, ZH, R, rfl, RH, c, w⟩ := hyp D
  have s := uptoHLast (M := ∅) Z ZH _ c w K
  obtain ⟨l, g⟩ := h0 r D x
  have d := x.nodup trivial
  have h := V.plain r D x
  generalize (A D).prog _ _ _ = P at s ⊢
  generalize Sig D = S, Hs D = Hs, bd D = b at *
  have fLast : S.regL D = [] ∧ Free S.LastPair D := by
    clear * - d h
    induction D with
    | nil => exact ⟨rfl, trivial⟩
    | cons y D ih =>
      obtain ⟨i, j⟩ := ih d.tail fun z m => h z (List.mem_cons_of_mem _ m)
      exact ⟨by simp [regL, i, endTab, h y List.mem_cons_self], d.1, by simp [LastPair, i], j⟩
  have fH : ∀ H ∈ Hs, Free (H.Ev S) D := fun H m => by
    have g := g H m
    clear * - d g
    induction D with
    | nil => trivial
    | cons y D ih =>
      refine ⟨d.1, ?_, ih d.tail fun z m => g z (List.mem_cons_of_mem _ m)⟩
      rintro (⟨z, m, e⟩ | ⟨_, _, e, -⟩)
      · simp [HSys.bar, g z (List.mem_cons_of_mem _ m)] at e
      · rw [g y List.mem_cons_self] at e; cases e
  have u : ∀ l : List (HSys T U), l ⊆ Hs → pr P D (fun E => ∃ H ∈ l, ∃ G, G <:+ E ∧ H.size S G ≤ Q ∧ ¬ Free (H.Ev S) G) ≤
      l.length * (Q * εh + Q ^ 2 * p / 2) := fun l m => by
    induction l with
    | nil => rw [pr_zero (by simp)]; simp
    | cons H l ih =>
      have h := m List.mem_cons_self
      simp only [List.exists_mem_cons_iff, List.length_cons]
      refine pr_or.trans ((add_le_add (HSys.budget (ZH H h).1.toForm R.dg e0 (RH H h) P (fH H h) Q)
        (ih fun _ x => m (List.mem_cons_of_mem _ x))).trans_eq (by push_cast; ring))
  refine le_trans (pr_mono fun r E e n => ?_) (pr_or.trans (add_le_add (pr_or.trans (add_le_add le_rfl (rowLast p0 R.ok fLast.2)))
    (u Hs fun _ => id)))
  obtain ⟨G, x, y, z⟩ := first_event fun f => n (alwaysLastH Z ZH K f)
  have q : S.sizeH Hs G ≤ Q := (s r E e G x y).trans (by omega)
  rcases G with _ | ⟨c, G⟩
  · exact (z trivial).elim
  by_cases i : Free S.EvLast (c :: G)
  · obtain ⟨H, h, w⟩ := (not_not.1 fun w => z ⟨i.1, w, y⟩ : S.EvHLast Hs G c.1 c.2).resolve_left i.2.1
    refine .inr ⟨H, h, _, x, le_trans (List.countP_mono_left fun p _ j => ?_) q, fun g => g.2.1 w⟩
    simp only [decide_eq_true_eq] at j ⊢
    exact j.symm.imp (fun j => by rw [j.2]; simp) fun j => ⟨H, h, j⟩
  · exact .inl (Hits.or (ev := S.EvLast) (fun _ _ _ => id)
      ⟨_, x, le_trans (List.countP_mono_left fun p _ j => by simpa using .inl (by simpa using j)) q, i⟩)
end LazyTwins.Sys
