import Twins.HistorySetUp
import Twins.JudgeNoRecord
import Twins.UnfoldingSmallParts
/-! The count clause of the unfolding theorem inside the four ends, as one more conjunct. -/
open Classical
namespace LazyTwins.Sys.Whole
variable {T : Ty} {U : HTy} {S : Sys T} {Hs : List (HSys T U)}
/-- at every moment at most Q nodes, history nodes included; history tables never change -/
def Count (S : Sys T) (Hs : List (HSys T U)) (Q : ℕ) (E : L T) : Prop :=
  (∀ D, D <:+ E → ∀ Z : Finset T.C, (∀ z ∈ Z, (∃ a, S.At D a (S.len a.id) z) ∨
    ∃ H ∈ Hs, ∃ b, H.parse z = some (H.stp H.len, b) ∧ (get D z).isSome) → Z.card ≤ Q) ∧
  ∀ H ∈ Hs, ∀ D D' c w, D <:+ D' → D' <:+ E → H.tab S D c = some w → H.tab S D' c = some w
def Both (x y : Prop) : Prop := x ∧ y
theorem count_of {D0 E Q} (K : S.Keys D0) (f : ∀ H ∈ Hs, H.Form S ∧ Free (H.Ev S) E) (l : S.sizeH Hs E ≤ Q) : Count S Hs Q E :=
  ⟨fun D s Z h => (countH K Z h).trans ((sizeH_suf s).trans l), fun H m D D' c w i j e =>
    HSys.tab_fixed (f H m).1 (HSys.freeClash ((f H m).2.suffix j)) i e⟩
variable [Fintype T.V] [Nonempty T.V] {J : Type} [Fintype J] {fam : T.PD → J} {p εf εh : ℝ} {ε : J → ℝ}
  {t : J → ℕ} {a k q n m Q s0 : ℕ} {α : Type}
theorem full_twins {su : Sys.P T α} {Sig : L T → Sys T} (V : SetUp su Sig) (bd : L T → Com T) (Hs : L T → List (HSys T U))
    (A : L T → WorldMemo T) (e0 : 0 ≤ εh) (hyp : ∀ D, (Sig D).SoundBoth (bd D) ∧ (Sig D).SoundH (bd D) (Hs D) ∧
      (Sig D).RareRows fam p ε t εf a ∧ (Hs D).length = m ∧ (∀ H ∈ Hs D, ∀ t b x, dens (H.bad t b x) ≤ εh) ∧
      (A D).Cheap (Sig D) k ∧ (A D).Bound q n)
    (h0 : ∀ r D, Ends su [] r D → (Sig D).sizeH (Hs D) D ≤ s0 ∧ ∀ H ∈ Hs D, ∀ y ∈ D, H.parse y.1 = none)
    (hQ : Q = s0 + q + n * (k + 1)) :
    ex (fun _ D0 => pr ((A D0).prog ((Sig D0).plus (Hs D0)) (bd D0) ∅) D0 fun E =>
      ¬ (((Sig D0).AlwaysLast (((Sig D0).plus (Hs D0)).AccBoth (bd D0)) D0 E ∧
        (Sig D0).HistsLast (Hs D0) (((Sig D0).plus (Hs D0)).AccBoth (bd D0)) D0 E) ∧ Count (Sig D0) (Hs D0) Q E)) su [] ≤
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
  obtain ⟨G, x, y, z⟩ := first_event fun f => n ⟨alwaysLastH Z ZH K f, count_of K (fun H m => ⟨(ZH H m).1.toForm, EvHLast.h f m⟩)
    ((s r E e E List.suffix_rfl (f.suffix (List.tail_suffix E))).trans (by omega))⟩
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
theorem full_game {su : Sys.P T α} {Sig : L T → Sys T} (V : SetUp su Sig) (Hg : L T → List (HSys T U)) (A : L T → World T)
    {s0 m : ℕ} (e0 : 0 ≤ εh) (hyp : ∀ D, (Sig D).SoundL ∧ (Sig D).NoRec ∧ (Sig D).RareRows fam p ε t εf a ∧ (Hg D).length = m ∧
      (∀ H ∈ Hg D, (H.Sound (Sig D) ∧ H.ls = none) ∧ ∀ t b x, dens (H.bad t b x) ≤ εh) ∧
      (∀ u, Len ((Sig D).ver (Sig D).reg u) k) ∧ (A D).Bound q n)
    (h0 : ∀ r D, Ends su [] r D → (Sig D).sizeH (Hg D) D ≤ s0 ∧ ∀ x ∈ D, ∀ H ∈ Hg D, H.parse x.1 = none)
    (hQ : Q = s0 + q + n * (k + 1)) :
    ex (fun _ D0 => ex (fun r E => if Both ((Sig D0).UpheldH (Hg D0) D0 r E) (Count (Sig D0) (Hg D0) Q E) then 0 else 1)
      ((A D0).courtH (Sig D0) (Hg D0) (D0, []) []) D0) su [] ≤
      kapJ p ε t εf εh a m Q + pr su [] fun D => ¬ (Sig D).Keys D := by
  have p0 := (dens_nonneg _).trans ((hyp []).2.2.1.dg (Sig []).zero)
  refine le_trans ?_ (add_le_add (add_le_add ((budget_setup_norec V (fun D => (hyp D).2.2.1) (fun D => (hyp D).2.1)
    (fun D => (A D).courtH (Sig D) (Hg D) (D, []) []) Q).trans_eq (by unfold kapRows; ring))
    (ex_const (P := su) (D := []) _).le) le_rfl)
  rw [pr, ← ex_add, ← ex_add]
  refine ex_mono fun r D x => ?_
  obtain ⟨H, -, R, rfl, ZH, hk, w⟩ := hyp D
  by_cases K : (Sig D).Keys D
  swap
  · rw [if_pos K]
    exact (ex_le fun _ _ _ => by split_ifs <;> norm_num).trans (le_add_of_nonneg_left (add_nonneg pr_nonneg (by positivity)))
  rw [if_neg (not_not.2 K), add_zero]
  have y := fun r E x => upheldH (E := E) (r := r) (fun F m => (ZH F m).1) H hk w K x
  obtain ⟨l, g⟩ := h0 r D x
  suffices ((Sig D).regL D = [] ∧ Free (Sig D).LastPair D) ∧ (∀ H ∈ Hg D, Free (H.Ev (Sig D)) D) ∧
      (Sig D).regH (Hg D) D = [] ∧ Free ((Sig D).HistPair (Hg D)) D from (ex_le_pr fun r E x f => ⟨(y r E x).2 f,
      count_of K (fun F m => ⟨(ZH F m).1.1.toForm, EvHLast.h (EvJ.hist f) m⟩) (((y r E x).1 E List.suffix_rfl (f.suffix (List.tail_suffix E))).trans (by omega))⟩).trans
    (restJ R e0 (fun F m => (ZH F m).2) (fun F m => (ZH F m).1.1.toForm) this.1.2 this.2.1 this.2.2.2 (by omega)
      fun r E x G s f => ((y r E x).1 G s f).trans (by omega))
  have d := x.nodup trivial
  have h := V.plain r D x
  generalize Sig D = S at h
  generalize Hg D = Hs at g
  clear * - d h g
  induction D with
  | nil => exact ⟨⟨rfl, trivial⟩, fun _ _ => trivial, rfl, trivial⟩
  | cons y D ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    obtain ⟨g1, g2⟩ := List.forall_mem_cons.1 g
    obtain ⟨⟨i, j⟩, k, l, m⟩ := ih d.tail h2 g2
    refine ⟨⟨by simp [regL, i, endTab, h1], d.1, by simp [LastPair, i], j⟩, fun H e => ⟨d.1, ?_, k H e⟩,
      by simp +contextual [regH, l, HSys.endT, g1], d.1, by simp [HistPair, l], m⟩
    rintro (⟨z, a, b⟩ | ⟨_, _, a, -⟩)
    · simp [HSys.bar, g2 z a H e] at b
    · simp [g1 H e] at a
variable {Sec Tau : Type} [Fintype Sec] [Fintype Tau] [Nonempty Tau] (F : Sec → Tau) (sec : T.Id → T.W → Sec)
  (e0 : 0 ≤ εh) (RH : ∀ H ∈ Hs, ∀ t b x, dens (H.bad t b x) ≤ εh)
include e0 RH
theorem light_game (su : Tau → Sys.P T α) (Sy : Tau → L T → Sys T) (A : Tau → L T → World T)
    (hyp : ∀ τ D, (Sy τ D).LightL Hs (fun i W => F (sec i W) = τ) ∧ (Sy τ D).RareRows fam p ε t εf a ∧
      (∀ u, Len ((Sy τ D).ver (Sy τ D).reg u) k) ∧ (A τ D).Bound q n)
    (h0 : ∀ τ r D, Ends (su τ) [] r D → ∀ x ∈ D, (Sy τ D).parse x.1 = none ∧ ∀ H ∈ Hs, H.parse x.1 = none) :
    (avg fun τ => ex (fun _ D0 => ex (fun r E => if ((Sy τ D0).UpheldH Hs D0 r E ∧ ∀ i W, F (sec i W) ≠ τ) ∧ Count (Sy τ D0) Hs (q + n * (k + 1)) E then 0 else 1)
      ((A τ D0).courtH (Sy τ D0) Hs (D0, []) []) D0) (su τ) []) ≤ kapLt p ε t εf a Hs.length εh (q + n * (k + 1)) +
      Fintype.card Sec / Fintype.card Tau + avg fun τ => pr (su τ) [] fun D => ¬ (Sy τ D).Keys D := by
  have k0 : 0 ≤ kapLt p ε t εf a Hs.length εh (q + n * (k + 1)) := by
    obtain ⟨τ⟩ := ‹Nonempty Tau›
    exact pr_nonneg.trans (eventLL_le (P := .ret ()) (D0 := []) (hyp τ []).1 (hyp τ []).2.1 e0 RH trivial
      fun _ _ x D s _ => by cases x; cases List.suffix_nil.1 s; exact Nat.zero_le _)
  refine avg_share F _ _ k0 (fun τ => ex_le fun _ _ _ => ex_le fun _ _ _ => by split_ifs <;> norm_num) (fun _ => pr_nonneg)
    fun τ nb => two_phase (su τ) _ _ k0 (fun _ => ex_le fun _ _ _ => by split_ifs <;> norm_num) fun r D x K => ?_
  obtain ⟨Z, R, hk, w⟩ := hyp τ D
  have y := fun r E x => upheldH (E := E) (r := r) Z.hist (Z.soundL fun _ _ => nb _) hk w K x
  have z : (Sy τ D).sizeH Hs D = 0 := List.countP_eq_zero.2 fun c m => by
    simpa [cls, (h0 τ r D x c m).1, Z.noapp] using (h0 τ r D x c m).2
  refine le_trans (le_of_eq ?_) ((ex_le_pr (G := fun r E => ((Sy τ D).UpheldH Hs D r E ∧ ∀ i W, F (sec i W) ≠ τ) ∧ Count (Sy τ D) Hs (q + n * (k + 1)) E)
    fun r E x g => ⟨⟨(y r E x).2 (Z.evJ g), fun _ _ => nb _⟩, count_of K (fun H m => ⟨(Z.hist H m).1.toForm, g.mono fun _ _ _ e => .inr ⟨H, m, e⟩⟩)
      (((y r E x).1 E List.suffix_rfl (Z.evJ (g.suffix (List.tail_suffix E)))).trans (by omega))⟩).trans (eventLL_le Z R e0 RH
    (freeLL Z R (x.nodup trivial) (h0 τ r D x)) fun r E x G s f => ((y r E x).1 G s (Z.evJ f)).trans (by omega)))
  congr!
theorem light_twins (su : Tau → Sys.P T α) (Sy : Tau → L T → Sys T) (bd : Tau → L T → Com T)
    (A : Tau → L T → WorldMemo T) (hyp : ∀ τ D, (Sy τ D).Light (bd τ D) Hs (fun i W => F (sec i W) = τ) ∧
      (Sy τ D).RareRows fam p ε t εf a ∧ (A τ D).Cheap (Sy τ D) k ∧ (A τ D).Bound q n)
    (h0 : ∀ τ r D, Ends (su τ) [] r D → ∀ x ∈ D, (Sy τ D).parse x.1 = none ∧ ∀ H ∈ Hs, H.parse x.1 = none) :
    (avg fun τ => ex (fun _ D0 => pr ((A τ D0).prog (Sy τ D0) (bd τ D0) ∅) D0 fun E =>
      ¬ ((Sy τ D0).EndL (bd τ D0) Hs (fun i W => F (sec i W) = τ) D0 E ∧ Count (Sy τ D0) Hs (q + n * (k + 1)) E)) (su τ) []) ≤
      kapLt p ε t εf a Hs.length εh (q + n * (k + 1)) + Fintype.card Sec / Fintype.card Tau +
      avg fun τ => pr (su τ) [] fun D => ¬ (Sy τ D).Keys D := by
  have k0 : 0 ≤ kapLt p ε t εf a Hs.length εh (q + n * (k + 1)) := by
    obtain ⟨τ⟩ := ‹Nonempty Tau›
    exact pr_nonneg.trans (eventL_le (P := .ret ()) (D0 := []) (hyp τ []).1 (hyp τ []).2.1 e0 RH trivial
      fun _ _ x D s _ => by cases x; cases List.suffix_nil.1 s; exact Nat.zero_le _)
  refine avg_share F _ _ k0 (fun τ => ex_le fun _ _ _ => pr_le_one) (fun _ => pr_nonneg)
    fun τ nb => two_phase (su τ) _ _ k0 (fun _ => pr_le_one) fun r D x K => ?_
  obtain ⟨Z, R, hk, w⟩ := hyp τ D
  have z : (Sy τ D).sizeH Hs D = 0 := List.countP_eq_zero.2 fun c m => by
    simpa [cls, (h0 τ r D x c m).1, Z.noapp] using (h0 τ r D x c m).2
  have s : UptoX ((Sy τ D).sizeH Hs) ((Sy τ D).EvL Hs) ((A τ D).prog (Sy τ D) (bd τ D) ∅) D (q + n * (k + 1)) := fun r' E y G s f => by
    have := uptoL (Hs := Hs) (Z.soundBoth fun _ _ => nb _) _ hk w K r' E y G s (EvL.last f)
    omega
  exact (pr_mono fun r E y m g => m ⟨endL Z R e0 RH (fun _ _ => nb _) K g, count_of K (fun H m => ⟨(Z.hist H m).1.toForm,
    g.mono fun _ _ _ e => .inr ⟨H, m, e⟩⟩) (s r E y E List.suffix_rfl (g.suffix (List.tail_suffix E)))⟩).trans
    (eventL_le Z R e0 RH (freeL Z R (x.nodup trivial) (h0 τ r D x)) s)
end LazyTwins.Sys.Whole
#print axioms LazyTwins.Sys.Whole.full_twins
#print axioms LazyTwins.Sys.Whole.full_game
#print axioms LazyTwins.Sys.Whole.light_game
#print axioms LazyTwins.Sys.Whole.light_twins
