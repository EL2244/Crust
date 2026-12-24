import Twins.JudgeHistoryFormats
/-! Unfolding for the judge where no record cell exists, and with set-up. -/
open Classical Finset
namespace LazyTwins.Sys
variable {T : Ty} {U : HTy} {S : Sys T} {Hs : List (HSys T U)} {D0 : L T} [Fintype T.V] [Nonempty T.V] {J α β : Type}
  [Fintype J] {fam : T.PD → J} {p εf εh : ℝ} {ε : J → ℝ} {t : J → ℕ} {a k q n Q : ℕ} {P : P T α}
/-- the game has no mode rec -/
def NoRec (S : Sys T) : Prop := ∀ i R, S.enc none (.rcd i R) = none
/-- κ of the game on the log, less δ_K, for m history formats: no row for records, Q p a format for pairs -/
noncomputable def kapJ (p : ℝ) (ε : J → ℝ) (t : J → ℕ) (εf εh : ℝ) (a m Q : ℕ) : ℝ :=
  kapRows p ε t εf a Q - (Q ^ 2 / 2 * p + Q * p) + (Q * p + m * (Q * εh + Q ^ 2 * p / 2) + m * (Q * p))
theorem rowR_norec (N : S.NoRec) (f : Free S.RowR D0) : pr P D0 (S.Hits S.RowR Q) ≤ 0 := by
  have z : ∀ c i R, S.parse c ≠ some (.rcd i R) := fun c i R e => nomatch (N i R).symm.trans (cell_parse e)
  refine row (fun _ => 0) (fun D c v _ => ?_) (by simp) f
  rw [dens_false, add_zero]
  rintro v (⟨x, -⟩ | ⟨y, -, _, x, -⟩)
  · cases e : S.parse c with
    | none => simp only [cls, e, Option.map_none, Option.getD_none] at x; split_ifs at x
    | some w => rw [cls_parse e] at x; cases w <;> cases x; exact z _ _ _ e
  · unfold late at x; split at x
    exacts [z _ _ _ ‹_›, nomatch x]
theorem budget_norec (R : S.RareRows fam p ε t εf a) (N : S.NoRec) (f : Free S.Ev D0) :
    pr P D0 (S.Hits S.Ev Q) ≤ kapRows p ε t εf a Q - (Q ^ 2 / 2 * p + Q * p) :=
  have hX := stepEv_badCoin R fun D _ => D
  (shows_or (rows_iff R hX) f (fun f => shows_or (fun _ _ _ => .rfl) f (fun f => shows_or (fun _ _ _ => .rfl) f
    (fun f => shows_or (by simp) f (rowsN R hX Finset.univ) (rowF R hX)) (rowH R)) (rowR_norec N)) (rowL R)).trans_eq
    (by unfold kapRows; ring)
theorem budget_setup_norec {su : Sys.P T α} {Sig : L T → Sys T} (U : SetUp su Sig) (R : ∀ D, (Sig D).RareRows fam p ε t εf a)
    (N : ∀ D, (Sig D).NoRec) (A : L T → Sys.P T β) (Q : ℕ) :
    ex (fun _ D0 => pr (A D0) D0 ((Sig D0).Hits (Sig D0).Ev Q)) su [] ≤ (∑ j, (Q * ε j + (t j + 1) / 4 * Q ^ 2 * p)) +
      (Q * εf + (a + 1) / 4 * Q ^ 2 * p) + Q ^ 2 / 2 * p + 0 + (Q ^ 2 / 2 * p + Q * (p + p ^ 2)) := by
  have p0 := (dens_nonneg _).trans ((R []).dg (Sig []).zero)
  have b := budgetBound (ev := (Sig []).Led) (fun c => (Sig []).isApp c) (fun D =>
    (D.countP fun x => (Sig []).isApp x.1 : ℕ) ^ 2 / 2 * p + (D.countP fun x => (Sig []).isApp x.1 : ℕ) * (p + p ^ 2))
    Q (Q ^ 2 / 2 * p + Q * (p + p ^ 2)) (fun D c v _ _ => ?_) (fun D h => by gcongr) su A (D := []) trivial
    (by simp; positivity)
  swap
  · by_cases h : (Sig []).isApp c
    swap
    · rw [dens_false fun _ x => h x.1]; simp [h]
    have e : (D.map fun x => if (Sig []).isApp x.1 then p else 0).sum = (D.countP fun x => (Sig []).isApp x.1 : ℕ) * p := by
      clear * -
      induction D with
      | nil => simp
      | cons x D ih => by_cases h : (Sig []).isApp x.1 <;> simp [List.countP_cons, h, ih]; ring
    have := dens_or_le (G := (Sig []).Led D c) (fun _ x => x.2) ((dens_list D _ _ fun x _ => by
      split_ifs with y
      exacts [(dens_mono fun _ z => z.2.symm).trans ((R []).dg _), (dens_false fun _ z => y z.1).le]).trans_eq e)
      (dens_or_le (fun _ => id) ((R []).dg _) ((R []).trap c))
    simp [List.countP_cons, h]; linarith
  simp only [List.countP_nil, Nat.cast_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, sub_zero] at b
  refine le_trans ?_ (add_le_add (ex_const (P := su) (D := []) _).le b)
  rw [← ex_add]
  refine ex_mono fun r D0 e => ?_
  have hX := stepEv_badCoin (R D0) fun D _ => D
  obtain ⟨e1, e2, e3, e4⟩ := U.same D0
  refine (pr_mono fun _ _ _ h => h.or fun D c v => (rows_iff (R D0) hX D c v).1).trans (pr_or.trans (add_le_add
    (shows_or (fun _ _ _ => .rfl) ?_ (fun f => shows_or (fun _ _ _ => .rfl) f (fun f => shows_or (by simp) f
      (rowsN (R D0) hX univ) (rowF (R D0) hX)) (rowH (R D0))) (rowR_norec (N D0))) (pr_mono ?_)))
  · have d := e.nodup trivial
    have h := U.plain r D0 e
    generalize Sig D0 = S at h
    clear * - d h
    induction D0 with
    | nil => trivial
    | cons x D ih =>
      have c : ∀ y ∈ x :: D, S.cls y.1 = .app ∨ S.cls y.1 = .free := fun y m => by
        by_cases i : S.isApp y.1 <;> simp [cls, h y m, i]
      have nf : ∀ y ∈ x :: D, ¬ S.Fold y.1 := fun y m ⟨_, _, z⟩ => by rcases c y m with w | w <;> simp [w] at z
      refine ⟨d.1, ?_, ih d.tail fun y m => h y (List.mem_cons_of_mem _ m)⟩
      have c := c x List.mem_cons_self
      rintro (((⟨j, z, -⟩ | ⟨y, m, z | z | z | z, -⟩ | z) | z) | z | ⟨y, m, _, z, -⟩)
      · rcases c with w | w <;> simp [w, InFam] at z
      · exact nf y (List.mem_cons_of_mem _ m) z
      · exact nf x List.mem_cons_self z
      · simp [z] at c
      · simp [z] at c
      · exact nf x List.mem_cons_self z.1
      · simp [z.1] at c
      · simp [z.1] at c
      · simp [late, h y (List.mem_cons_of_mem _ m)] at z
  · rintro - E - ⟨D, x, y, z⟩
    refine ⟨D, x, le_trans (List.countP_mono_left fun c _ i => ?_) y, fun f => z (f.mono ?_)⟩
    · simpa using app_iff.2 (by simpa [e3] using i)
    · rintro D c v ⟨i, j⟩
      rw [Led, ← e1, ← e2, ← e3, ← e4]
      refine ⟨app_iff.1 i, j.imp_left fun ⟨y, m, z⟩ => ⟨y, m, ?_⟩⟩
      rw [i] at z
      rcases z with z | ⟨e, -, z⟩
      · exact ⟨app_iff.1 z.2.1, z.2.2⟩
      · rcases e with ⟨d | d, n, p, m⟩ | _ | _ | _ | _ | _ | _ | _ <;> simp [Arm] at z
theorem restJ (R : S.RareRows fam p ε t εf a) (e0 : 0 ≤ εh) (RH : ∀ H ∈ Hs, ∀ t b x, dens (H.bad t b x) ≤ εh)
    (FH : ∀ H ∈ Hs, H.Form S) (fLast : Free S.LastPair D0) (fh : ∀ H ∈ Hs, Free (H.Ev S) D0) (fHist : Free (S.HistPair Hs) D0)
    (q0 : S.sizeH Hs D0 ≤ Q) (s : ∀ r E, Ends P D0 r E → ∀ D, D <:+ E → Free (S.EvJ Hs) D.tail → S.sizeH Hs D ≤ Q) :
    pr P D0 (fun E => ¬ Free (S.EvJ Hs) E) ≤ pr P D0 (S.Hits S.Ev Q) +
      (Q * p + Hs.length * (Q * εh + Q ^ 2 * p / 2) + Hs.length * (Q * p)) := by
  have p0 := (dens_nonneg _).trans (R.dg S.zero)
  have u : ∀ l : List (HSys T U), l ⊆ Hs → pr P D0 (fun E => ∃ H ∈ l, ∃ D, D <:+ E ∧ H.size S D ≤ Q ∧ ¬ Free (H.Ev S) D) ≤
      l.length * (Q * εh + Q ^ 2 * p / 2) := fun l m => by
    induction l with
    | nil => rw [pr_zero (by simp)]; simp
    | cons H l ih =>
      have h := m List.mem_cons_self
      simp only [List.exists_mem_cons_iff, List.length_cons]
      refine pr_or.trans ((add_le_add (HSys.budget (FH H h) R.dg e0 (RH H h) P (fh H h) Q)
        (ih fun _ x => m (List.mem_cons_of_mem _ x))).trans_eq (by push_cast; ring))
  refine le_trans (pr_mono fun r E e n => ?_) (pr_or.trans (add_le_add le_rfl (pr_or.trans (add_le_add (pr_or.trans
    (add_le_add (rowLast p0 R.ok fLast) (u Hs fun _ => id))) (rowHist p0 R.ok fHist q0)))))
  obtain ⟨D, x, y, z⟩ := first_event n
  have q := s r E e D x y
  have q' : S.size D ≤ Q := le_trans (List.countP_mono_left fun p _ j => by simpa using .inl (by simpa using j)) q
  rcases D with _ | ⟨c, D⟩
  · exact (z trivial).elim
  by_cases i : Free S.Ev (c :: D)
  swap
  · exact .inl ⟨_, x, q', i⟩
  rcases (not_not.1 fun w => z ⟨i.1, w, y⟩ : S.EvJ Hs D c.1 c.2) with ((w | w) | ⟨H, h, w⟩) | w
  · exact (i.2.1 w).elim
  · exact .inr (.inl (.inl ⟨_, x, q', fun g => g.2.1 w⟩))
  · refine .inr (.inl (.inr ⟨H, h, _, x, le_trans (List.countP_mono_left fun p _ j => ?_) q, fun g => g.2.1 w⟩))
    simp only [decide_eq_true_eq] at j ⊢
    exact j.symm.imp (fun j => by rw [j.2]; simp) fun j => ⟨H, h, j⟩
  · exact .inr (.inr ⟨_, x, q, fun g => g.2.1 w⟩)
/-- for at most two formats this is below the sum whose term for records and pairs is Q² p / 2 + 2 Q p -/
theorem kapJ_le (p0 : 0 ≤ p) {m : ℕ} (hm : m ≤ 2) (hQ : 2 ≤ Q) :
    kapJ p ε t εf εh a m Q ≤ kapRows p ε t εf a Q + Q * p + m * (Q * εh + Q ^ 2 * p / 2) := by
  have h1 : (m : ℝ) ≤ 2 := by exact_mod_cast hm
  have h2 : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h3 : 0 ≤ (Q : ℝ) * p := by positivity
  unfold kapJ
  nlinarith [mul_le_mul_of_nonneg_right h1 h3, mul_le_mul_of_nonneg_right h2 h3]
/-- **Unfolding for the judge** with set-up; the last term is δ_K. -/
theorem judge_unfold_hist_setup {su : Sys.P T α} {Sig : L T → Sys T} (V : SetUp su Sig) (Hg : L T → List (HSys T U)) (A : L T → World T)
    {s0 m : ℕ} (e0 : 0 ≤ εh) (hyp : ∀ D, (Sig D).SoundL ∧ (Sig D).NoRec ∧ (Sig D).RareRows fam p ε t εf a ∧ (Hg D).length = m ∧
      (∀ H ∈ Hg D, (H.Sound (Sig D) ∧ H.ls = none) ∧ ∀ t b x, dens (H.bad t b x) ≤ εh) ∧
      (∀ u, Len ((Sig D).ver (Sig D).reg u) k) ∧ (A D).Bound q n)
    (h0 : ∀ r D, Ends su [] r D → (Sig D).sizeH (Hg D) D ≤ s0 ∧ ∀ x ∈ D, ∀ H ∈ Hg D, H.parse x.1 = none)
    (hQ : Q = s0 + q + n * (k + 1)) :
    ex (fun _ D0 => ex (fun r E => if (Sig D0).UpheldH (Hg D0) D0 r E then 0 else 1)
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
      (Sig D).regH (Hg D) D = [] ∧ Free ((Sig D).HistPair (Hg D)) D from (ex_le_pr fun r E x => (y r E x).2).trans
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
end LazyTwins.Sys
