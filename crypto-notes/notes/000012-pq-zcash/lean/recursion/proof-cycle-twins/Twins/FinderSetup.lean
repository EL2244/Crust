import Twins.FinderForgerLight
import Twins.HistorySetUp
/-! δ_K as a formula; the finder theorem with set-up for any of the four twins. -/
open Classical
namespace LazyTwins
/-- n r drawn keys and m fixed strings are distinct except with chance (n r + m)² p / 2 -/
theorem keys_distinct {C V K α : Type} [Fintype V] [Nonempty V] {r n : ℕ} {p : ℝ} (key : C → V → Fin r → K) (p0 : 0 ≤ p)
    (h1 : ∀ c i x, dens (fun v => key c v i = x) ≤ p) (h2 : ∀ c i j, i ≠ j → dens (fun v => key c v i = key c v j) ≤ p)
    (Z : List K) (P : Prog C V α) (l : ∀ a E, Ends P [] a E → E.length ≤ n) :
    pr P [] (fun E => (∃ x ∈ E, ∃ y ∈ E, ∃ i j, (x, i) ≠ (y, j) ∧ key x.1 x.2 i = key y.1 y.2 j) ∨
      ∃ x ∈ E, ∃ i, key x.1 x.2 i ∈ Z) ≤ (n * r + Z.length) ^ 2 / 2 * p := by
  have b := budget (P := P) (ev := fun _ c v => ∃ i ∈ List.finRange r, ∃ z ∈ Z, key c v i = z) (D := []) (fun _ => true)
    (fun D => D.length * (r * (Z.length * p))) n (n * (r * (Z.length * p))) (fun D c v _ _ => by
      have := dens_list (List.finRange r) (fun i v => ∃ z ∈ Z, key c v i = z) (fun _ => Z.length * p) fun i _ => by
        simpa only [List.map_const', List.sum_replicate, nsmul_eq_mul] using dens_list Z (fun z v => key c v i = z) (fun _ => p) fun z _ => h1 c i z
      simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, List.length_finRange] at this
      rw [List.length_cons, Nat.cast_succ]; linarith)
    (fun D h => by simp only [List.countP_true] at h; gcongr) trivial (by simp; positivity)
  refine pr_or.trans ((add_le_add (keys_clash key p0 h1 h2 P l) ((pr_mono fun a E x ⟨y, m, i, w⟩ => ⟨E, List.suffix_rfl,
    List.countP_le_length.trans (l a E x), fun f => f.at m ⟨i, List.mem_finRange _, _, w, rfl⟩⟩).trans b)).trans ?_)
  have : 0 ≤ (Z.length : ℝ) ^ 2 * p := by positivity
  simp only [List.length_nil]; push_cast; nlinarith
namespace Sys
variable {T : Ty} {U : HTy} [Fintype T.V] [Nonempty T.V] {J α β : Type} [Fintype J] {fam : T.PD → J} {p εf εh : ℝ} {ε : J → ℝ}
  {t : J → ℕ} {a m Q : ℕ} {su : P T α} {Sig : L T → Sys T} (V : SetUp su Sig) (Hs : L T → List (HSys T U)) (e0 : 0 ≤ εh)
include V e0
/-- **Event bound** with set-up and history formats; g is any loss that needs an event -/
theorem setupHLast (A : L T → P T β) (hyp : ∀ D, (∀ H ∈ Hs D, H.Form (Sig D)) ∧ (Sig D).RareRows fam p ε t εf a ∧ (Hs D).length = m ∧
      ∀ H ∈ Hs D, ∀ t b x, dens (H.bad t b x) ≤ εh) (g : L T → ℝ) (g1 : ∀ D, g D ≤ 1)
    (h0 : ∀ r D, Ends su [] r D → (Sig D).Keys D → (∀ H ∈ Hs D, ∀ y ∈ D, H.parse y.1 = none) ∧
      UptoX ((Sig D).sizeH (Hs D)) ((Sig D).EvHLast (Hs D)) (A D) D Q ∧ g D ≤ pr (A D) D fun E => ¬ Free ((Sig D).EvHLast (Hs D)) E) :
    ex (fun _ D => g D) su [] ≤ kapRows p ε t εf a Q + Q * p + m * (Q * εh + Q ^ 2 * p / 2) + pr su [] fun D => ¬ (Sig D).Keys D := by
  have p0 := (dens_nonneg _).trans ((hyp []).2.1.dg (Sig []).zero)
  rw [add_assoc (kapRows ..)]
  refine le_trans ?_ (add_le_add (add_le_add (budget_setup V (fun D => (hyp D).2.1) A Q) (ex_const (P := su) (D := []) _).le) le_rfl)
  rw [pr, ← ex_add, ← ex_add]
  refine ex_mono fun r D x => ?_
  by_cases K : (Sig D).Keys D
  swap
  · rw [if_pos K]
    exact (g1 D).trans (le_add_of_nonneg_left (add_nonneg pr_nonneg (by positivity)))
  rw [if_neg (not_not.2 K), add_zero, ← add_assoc]
  obtain ⟨ZH, R, rfl, RH⟩ := hyp D
  obtain ⟨g, s, l⟩ := h0 r D x K
  have d := x.nodup trivial
  have h := V.plain r D x
  refine l.trans ?_
  clear l
  generalize A D = P at s ⊢
  generalize Sig D = S, Hs D = Hs at *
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
      refine pr_or.trans ((add_le_add (HSys.budget (ZH H h) R.dg e0 (RH H h) P (fH H h) Q)
        (ih fun _ x => m (List.mem_cons_of_mem _ x))).trans_eq (by push_cast; ring))
  refine le_trans (pr_mono fun r E e n => ?_) (pr_or.trans (add_le_add (pr_or.trans (add_le_add le_rfl (rowLast p0 R.ok fLast.2)))
    (u Hs fun _ => id)))
  obtain ⟨G, x, y, z⟩ := first_event n
  have q : S.sizeH Hs G ≤ Q := s r E e G x y
  rcases G with _ | ⟨c, G⟩
  · exact (z trivial).elim
  by_cases i : Free S.EvLast (c :: G)
  · obtain ⟨H, h, w⟩ := (not_not.1 fun w => z ⟨i.1, w, y⟩ : S.EvHLast Hs G c.1 c.2).resolve_left i.2.1
    refine .inr ⟨H, h, _, x, le_trans (List.countP_mono_left fun p _ j => ?_) q, fun g => g.2.1 w⟩
    simp only [decide_eq_true_eq] at j ⊢
    exact j.symm.imp (fun j => by rw [j.2]; simp) fun j => ⟨H, h, j⟩
  · exact .inl (Hits.or (ev := S.EvLast) (fun _ _ _ => id)
      ⟨_, x, le_trans (List.countP_mono_left fun p _ j => by simpa using .inl (by simpa using j)) q, i⟩)
/-- **Finder theorem with set-up**: κ(Q) with δ_K, then the two break terms; in full twins f lists nothing. -/
theorem supply_setup {Γ I K I' K' : Type} (bd : L T → Com T) (hyp : ∀ D, (Sig D).SoundBoth (bd D) ∧ (Sig D).SoundH (bd D) (Hs D) ∧
      (Sig D).RareRows fam p ε t εf a ∧ (Hs D).length = m ∧ (∀ H ∈ Hs D, ∀ t b x, dens (H.bad t b x) ≤ εh) ∧
      ∀ c, (Sig D).isApp c → (Sig D).parse c = none) (Gm : L T → P T Γ)
    (h0 : ∀ r D, Ends su [] r D → (Sig D).Keys D → (∀ H ∈ Hs D, ∀ y ∈ D, H.parse y.1 = none) ∧
      UptoX ((Sig D).sizeH (Hs D)) ((Sig D).EvHLast (Hs D)) (Gm D) D Q)
    (blocks : Γ → List (Node T)) (lose : Γ → (T.C → Option T.V) → Prop) (h : I → K) (z : K) (h' : I' → K') (z' : K')
    (f : Γ → List (Row T) → (HSys T U → HNode T U → Option U.W) → List I)
    (f' : Γ → List (Row T) → (HSys T U → HNode T U → Option U.W) → List I')
    (A : ∀ D B γ l x, (Sig D).Const B → (Sig D).Graph B (blocks γ) l → (Sig D).HRows (Hs D) B l x → (Sig D).Clean B →
      ¬ Break h z (f γ l x) → ¬ Break h' z' (f' γ l x) → ¬ lose γ B) :
    let ch := fun X : L T → Γ → L T → Prop => ex (fun _ D => prr (Gm D) D (X D)) su []
    ch (fun D γ E => (∀ u ∈ blocks γ, ((Sig D).plus (Hs D)).AccBoth (bd D) E u) ∧ lose γ (get E)) ≤
      kapRows p ε t εf a Q + Q * p + m * (Q * εh + Q ^ 2 * p / 2) + (pr su [] fun D => ¬ (Sig D).Keys D) +
      ch (fun D γ E => Break h z (f γ ((Sig D).gr E Q (blocks γ)) fun H => H.tab (Sig D) E)) +
      ch (fun D γ E => Break h' z' (f' γ ((Sig D).gr E Q (blocks γ)) fun H => H.tab (Sig D) E)) := by
  intro ch
  have := setupHLast (Q := Q) V Hs e0 Gm (fun D => ⟨fun H m => ((hyp D).2.1 H m).1.toForm, (hyp D).2.2.1, (hyp D).2.2.2.1, (hyp D).2.2.2.2.1⟩)
    (fun D => prr (Gm D) D (fun γ E => (∀ u ∈ blocks γ, ((Sig D).plus (Hs D)).AccBoth (bd D) E u) ∧ lose γ (get E)) +
      -1 * (prr (Gm D) D (fun γ E => Break h z (f γ ((Sig D).gr E Q (blocks γ)) fun H => H.tab (Sig D) E)) +
        prr (Gm D) D fun γ E => Break h' z' (f' γ ((Sig D).gr E Q (blocks γ)) fun H => H.tab (Sig D) E)))
    (fun D => (add_le_add prr_le_one (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (add_nonneg prr_nonneg prr_nonneg))).trans_eq (add_zero 1))
    fun r D x K => ⟨(h0 r D x K).1, (h0 r D x K).2, by
      obtain ⟨Z, ZH, R, -, RH, d⟩ := hyp D
      have Y := twinHLast (Q := Q) R e0 RH Z ZH
      rw [neg_one_mul, add_neg_le_iff_le_add]
      refine (prr_or fun γ E y a => ?_).trans (add_le_add prr_le_pr (prr_or fun _ _ _ => id))
      refine (Classical.em _).symm.imp_right fun n => by_contra fun w => ?_
      have k := K.ends y
      have g := Y.graph _ _ _ k n a.1 (size_le_H.trans ((h0 r D x K).2 _ E y E List.suffix_rfl (n.suffix (List.tail_suffix E))))
      exact A D _ γ _ _ (k.const n) g.1 g.2.2 (clean d (n.mono Y.covers)) (fun u => w (.inl u)) (fun u => w (.inr u)) a.2⟩
  rw [ex_add, ex_mul, ex_add] at this
  linarith
end Sys
end LazyTwins
