import Twins.UnfoldingNestedTwins
import Twins.FourTwinsUnfolding
/-! Set-up calls inside the budget: δ_K is the chance that keys clash, and nothing else. -/
open Classical Finset
namespace LazyTwins
theorem budgetBound {C V α β : Type} [Fintype V] [Nonempty V] {ev : Log C V → C → V → Prop} (s : C → Bool)
    (Φ : Log C V → ℝ) (Q : ℕ) (κ : ℝ)
    (up : ∀ D c v, Free ev D → get D c = none → Φ D + dens (ev D c) ≤ Φ ((c, v) :: D))
    (top : ∀ D, D.countP (fun p => s p.1) ≤ Q → Φ D ≤ κ) (su : Prog C V α) (A : Log C V → Prog C V β) {D}
    (f : Free ev D) (k0 : Φ D ≤ κ) : ex (fun _ D0 => pr (A D0) D0 fun L =>
      ∃ D', D' <:+ L ∧ D'.countP (fun p => s p.1) ≤ Q ∧ ¬ Free ev D') su D ≤ κ - Φ D := by
  induction su generalizing D with
  | ret a => exact budget s Φ Q κ up top f k0
  | fail => exact budget s Φ Q κ up top f k0
  | call c k ih =>
    cases g : get D c with
    | some v => rw [ex_old g]; exact ih v f k0
    | none =>
      by_cases q : ∀ v, ((c, v) :: D).countP (fun p => s p.1) ≤ Q
      · have n : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
        rw [ex_new g, div_le_iff₀ n]
        refine (sum_le_sum (g := fun v => (if ev D c v then (1 : ℝ) else 0) + (κ - Φ D - dens (ev D c)))
          fun v _ => ?_).trans (le_of_eq ?_)
        · have a := up D c v f g
          have b := top _ (q v)
          split_ifs with e
          · exact (ex_le fun _ _ _ => pr_le_one).trans (by linarith)
          · exact (ih v (D := (c, v) :: D) ⟨g, e, f⟩ b).trans (by linarith)
        · rw [sum_add_distrib, dens_eq, sum_const, card_univ, nsmul_eq_mul]; field_simp; ring
      · refine ex_le fun r D0 e => (pr_zero ?_).trans_le (by linarith)
        rintro r L e' ⟨D', a, b, n⟩
        cases e with
        | old g' _ => rw [g] at g'; cases g'
        | new _ e =>
          rcases List.suffix_or_suffix_of_suffix a (e.suffix.trans e'.suffix) with x | x
          · rcases List.suffix_cons_iff.1 x with rfl | x
            · exact q fun v => by simpa [List.countP_cons] using b
            · exact n (f.suffix x)
          · exact q fun v => by simpa [List.countP_cons] using x.sublist.countP_le.trans b
namespace Sys
variable {T : Ty} [Fintype T.V] [Nonempty T.V] {J α β : Type} [Fintype J]
  {fam : T.PD → J} {p εf : ℝ} {ε : J → ℝ} {t : J → ℕ} {a s k q n : ℕ}
/-- the ledger row, free of keys -/
def Led (S : Sys T) (D : L T) (c : T.C) (v : T.V) : Prop :=
  S.isApp c ∧ ((∃ x ∈ D, S.isApp x.1 ∧ S.dg x.2 = S.dg v) ∨ S.dg v = S.zero ∨ S.trap c v)
/-- Set-up calls are no class entries; digest, 0, ledger cells and tau do not depend on their answers. -/
structure SetUp (su : P T α) (Sig : L T → Sys T) : Prop where
  plain : ∀ r D, Ends su [] r D → ∀ x ∈ D, (Sig D).parse x.1 = none
  same : ∀ D, (Sig D).dg = (Sig []).dg ∧ (Sig D).zero = (Sig []).zero ∧ (Sig D).isApp = (Sig []).isApp ∧
    (Sig D).trap = (Sig []).trap
omit [Fintype T.V] [Nonempty T.V] in
theorem app_iff {S : Sys T} {c} : (S.cls c = .app → S.isApp c) ∧ (S.isApp c → S.cls c ≠ .free) := by
  cases x : S.parse c with
  | none => by_cases h : S.isApp c <;> simp [cls, x, h]
  | some e => rw [cls_some x]; cases e <;> simp [Ent.cls]
/-- **Budget** with the set-up calls counted in Q. -/
theorem budget_setup {su : P T α} {Sig : L T → Sys T} (U : SetUp su Sig) (R : ∀ D, (Sig D).RareRows fam p ε t εf a)
    (A : L T → P T β) (Q : ℕ) :
    ex (fun _ D0 => pr (A D0) D0 ((Sig D0).Hits (Sig D0).Ev Q)) su [] ≤ kapRows p ε t εf a Q := by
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
      (rowsN (R D0) hX univ) (rowF (R D0) hX)) (rowH (R D0))) (rowR (R D0))) (pr_mono ?_)))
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
/-- **Extraction** with set-up, any caller; the last term is δ_K. -/
theorem extraction_setup_any {su : P T α} {Sig : L T → Sys T} (U : SetUp su Sig) (A : L T → P T β) {Q : ℕ}
    (hyp : ∀ D, (Sig D).Sound ∧ (Sig D).RareRows fam p ε t εf a ∧ ∀ i, s ≤ (Sig D).len i + 1)
    (b : ∀ r D, Ends su [] r D → (Sig D).Keys D → (Sig D).Spent (A D) D Q) :
    ex (fun _ D0 => pr (A D0) D0 fun E => ¬ (Free (Sig D0).Ev E ∧ (Sig D0).Always (Sig D0).AccM s D0 E)) su [] ≤
      kapRows p ε t εf a Q + pr su [] fun D => ¬ (Sig D).Keys D := by
  refine le_trans ?_ (add_le_add (budget_setup U (fun D => (hyp D).2.1) A Q) le_rfl)
  rw [pr, ← ex_add]
  refine ex_mono fun r D x => ?_
  by_cases K : (Sig D).Keys D
  · rw [if_neg (not_not.2 K), add_zero]
    exact (pr_mono fun _ _ _ n f => n ⟨f, always (hyp D).1 K f (hyp D).2.2⟩).trans (pr_event (b r D x K))
  · simpa [K] using pr_le_one.trans (le_add_of_nonneg_left pr_nonneg)
/-- **Extraction** with set-up, q own calls and n runs of TV with a memo. -/
theorem extraction_setup {su : P T α} {Sig : L T → Sys T} (U : SetUp su Sig) (A : L T → World T) {s0 : ℕ}
    (hyp : ∀ D, (Sig D).Sound ∧ (Sig D).RareRows fam p ε t εf a ∧ (∀ i, s ≤ (Sig D).len i + 1) ∧ (Sig D).Adds k ∧
      (A D).Bound q n) (h0 : ∀ r D, Ends su [] r D → (Sig D).size D ≤ s0) :
    ex (fun _ D0 => pr ((A D0).progM (Sig D0) ∅) D0 fun E => ¬ (Sig D0).Always (Sig D0).AccM s D0 E) su [] ≤
      kapRows p ε t εf a (s0 + q + n * (k + 2)) + pr su [] fun D => ¬ (Sig D).Keys D :=
  (ex_mono fun _ _ _ => pr_mono fun _ _ _ n f => n f.2).trans (extraction_setup_any U (fun D => (A D).progM (Sig D) ∅)
    (fun D => ⟨(hyp D).1, (hyp D).2.1, (hyp D).2.2.1⟩) fun r D x K =>
      spentM (hyp D).1 K (hyp D).2.2.2.1 (hyp D).2.2.2.2 (by have := h0 r D x; omega))
/-- **Extraction** for the four twins with set-up; the last term is δ_K. -/
theorem four_setup {su : P T α} {Sig : L T → Sys T} (U : SetUp su Sig) (bd : L T → Com T) (A : L T → WorldMemo T) {s0 nJ Q : ℕ}
    (hyp : ∀ D, (Sig D).SoundBoth (bd D) ∧ (Sig D).RareRows fam p ε t εf a ∧ (∀ i m U, ((bd D).cand i m U).length ≤ nJ) ∧
      (Sig D).Adds k ∧ (A D).Bound q n) (h0 : ∀ r D, Ends su [] r D → (Sig D).size D ≤ s0)
    (hQ : Q = s0 + q + n * (k + 1)) :
    ex (fun _ D0 => pr ((A D0).prog (Sig D0) (bd D0) ∅) D0 fun E =>
      ¬ (Sig D0).AlwaysBoth (bd D0) ((Sig D0).AccBoth (bd D0)) D0 E) su [] ≤ kapRows p ε t εf a Q + nJ * Q * p +
      pr su [] fun D => ¬ (Sig D).Keys D := by
  have p0 := (dens_nonneg _).trans ((hyp []).2.1.dg (Sig []).zero)
  refine le_trans ?_ (add_le_add (add_le_add (budget_setup U (fun D => (hyp D).2.1)
    (fun D => (A D).prog (Sig D) (bd D) ∅) Q) (ex_const (P := su) (D := []) _).le) le_rfl)
  rw [pr, ← ex_add, ← ex_add]
  refine ex_mono fun r D x => ?_
  obtain ⟨H, R, hJ, hk, w⟩ := hyp D
  by_cases K : (Sig D).Keys D
  · rw [if_neg (not_not.2 K), add_zero]
    have s := spentBoth (M := ∅) (Q := Q) H K hk w (by have := h0 r D x; omega)
    refine (pr_mono fun r E e n => Hits.or (ev := (Sig D).EvBoth (bd D)) (fun _ _ _ => id) ((first_event fun f =>
      n (alwaysBoth H K f)).imp fun D a => ⟨a.1, s r E e D a.1 a.2.1, a.2.2⟩)).trans
      (pr_or.trans (add_le_add le_rfl (rowAnchor p0 R.ok hJ ?_)))
    have d := x.nodup trivial
    have h := U.plain r D x
    generalize Sig D = S at h
    generalize bd D = b
    suffices S.regd b D = [] ∧ Free (S.AnchorPair b) D from this.2
    clear * - d h
    induction D with
    | nil => exact ⟨rfl, trivial⟩
    | cons y D ih =>
      obtain ⟨i, j⟩ := ih d.tail fun z m => h z (List.mem_cons_of_mem _ m)
      have : S.fresh b D y.1 = [] := by simp [fresh, h y List.mem_cons_self]
      exact ⟨by simp [regd, i, this], d.1, by simp [AnchorPair, i, this], j⟩
  · rw [if_pos K]
    exact pr_le_one.trans (le_add_of_nonneg_left (add_nonneg pr_nonneg (by positivity)))
end Sys
end LazyTwins
