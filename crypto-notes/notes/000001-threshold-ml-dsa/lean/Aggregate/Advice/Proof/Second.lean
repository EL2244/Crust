import Aggregate.Advice.Statement.Second
import Aggregate.Advice.Proof.Rounds
/-! The second hop. -/
noncomputable section
namespace Aggregate.Advice.Proof
open Classical Common Finset Function
open scoped ENNReal BigOperators
set_option linter.unusedSectionVars false
variable {C S S' A α : Type} {V : C → Type} [Fintype C] [∀ c, Fintype (V c)] [∀ c, Nonempty (V c)]

/-! ## Values drawn ahead -/
section Ahead
variable {Y : Type} (read : (c : C) → Y → V c) (D : C → Prop)
theorem names_fed {names : C → Finset S} {n : ℕ} (p : Prog C V α) (seen : Finset S) (T : Tab V) (z : List Y)
    (hp : Names names n p seen) : Names names n (Prod.fst <$> p.serve (feed read D) (T, z)) seen := by
  induction p generalizing seen T z with
  | ret a => exact hp
  | draw μ f ih => exact fun b => ih b seen T z (hp b)
  | ask c k ih =>
    have := fun v => names_mono _ subset_union_left (hp v)
    simp only [Prog.serve, feed]
    split_ifs
    · cases T c with
      | some v => exact ih v seen T z (this v)
      | none => cases z with
        | nil => exact fun v => ih v seen _ _ (this v)
        | cons y z => exact ih _ seen _ _ (this _)
    · exact fun v => ih v _ T z (hp v)
theorem fed [Fintype Y] [Nonempty Y] (hr : ∀ c, D c → (unif Y).map (read c) = unif (V c)) (O : Table V) (p : Prog C V α)
    (φ : α → ℝ≥0∞) (T : Tab V) (q : ℕ) :
    mean (each q fun _ => unif Y) (fun z => mean (fixed O (p.serve (feed read D) (T, List.ofFn z))) fun r => φ r.1) =
      mean (fixed O ((p.via (route D)).serve (keeps fun c => unif (V c)) T)) fun r => φ r.1 := by
  induction p generalizing T q with
  | ret a => simp [Prog.via, Prog.serve, fixed]
  | draw μ k ih =>
    simp only [Prog.via, Prog.serve, fixed, mean_bind, ← fun b => ih b T q]
    exact mean_comm _ _ _
  | ask c k ih =>
    by_cases h : D c
    · have e : (Prog.ask c k).via (route D) = .ask (Sum.inr c) fun v => (k v).via (route D) := by
        simp only [Prog.via, route, if_pos h]; rfl
      rw [e]
      cases hT : T c with
      | some v =>
        simp only [Prog.serve, keeps, feed, if_pos h, hT]
        exact ih v T q
      | none =>
        have : mean (fixed O ((Prog.ask (R := Two V V) (Sum.inr c) fun v => (k v).via (route D)).serve
            (keeps fun c => unif (V c)) T)) (fun r => φ r.1) = mean (unif (V c)) fun v =>
              mean (fixed O (((k v).via (route D)).serve (keeps fun c => unif (V c)) (update T c (some v)))) fun r => φ r.1 := by
          simp only [Prog.serve, keeps, hT]
          exact mean_bind _ _ _
        rw [this]
        cases q with
        | zero =>
          simp only [← fun v => ih v (update T c (some v)) 0, each, mean_pure', List.ofFn_zero, Prog.serve, feed, if_pos h, hT]
          exact mean_bind _ _ _
        | succ q =>
          simp only [← fun v => ih v (update T c (some v)) q, ← hr c h, mean_map, each, mean_bind', mean_pure',
            List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, Prog.serve, feed, if_pos h, hT]
          rfl
    · have e : (Prog.ask c k).via (route D) = .ask (Sum.inl c) fun v => (k v).via (route D) := by
        simp only [Prog.via, route, if_neg h]; rfl
      rw [e]
      simp only [Prog.serve, feed, if_neg h]
      exact ih (O c) T q
theorem win_ahead [Fintype Y] [Nonempty Y] (hr : ∀ c, D c → (unif Y).map (read c) = unif (V c)) (O : Table V)
    (p : Prog C V Prop) (q : ℕ) :
    mean (unif (Fin q → Y)) (fun z => win O (ahead read D (List.ofFn z) p)) = win O (redraw D p) := by
  have := fed read D hr O p ind (fun _ => none) q
  rw [unif_pi]
  simp only [win, redraw, ahead, aside, Law.map_eq, fixed_bind, mean_bind, fixed, mean_pure]
  exact this
end Ahead

/-! ## Names recorded as they are shown -/
/-- Two tables as one. -/
def pair (O O' : Table V) : (x : C ⊕ C) → Two V V x | .inl c => O c | .inr c => O' c
theorem aside_eq (O : Table V) (p : Prog (C ⊕ C) (Two V V) α) (φ : α → ℝ≥0∞) (T : Tab V) :
    mean (fixed O (p.serve (keeps fun c => unif (V c)) T)) (fun r => φ r.1) =
      mean (unif (Table V)) fun O' => mean (fixed (pair O fun c => (T c).getD (O' c)) p) φ := by
  induction p generalizing T with
  | ret a => simp [Prog.serve, fixed]
  | draw μ k ih => simp only [Prog.serve, fixed, mean_bind, ih]; exact mean_comm _ _ _
  | ask x k ih =>
    rcases x with c | c
    · exact ih (O c) T
    · cases hT : T c with
      | some v => simp only [Prog.serve, keeps, hT, fixed, pair, Option.getD_some]; exact ih v T
      | none =>
        have : mean (fixed O ((Prog.ask (Sum.inr c) k).serve (keeps fun c => unif (V c)) T)) (fun r => φ r.1) =
            mean (unif (V c)) fun v =>
              mean (fixed O ((k v).serve (keeps fun c => unif (V c)) (update T c (some v)))) fun r => φ r.1 := by
          simp only [Prog.serve, keeps, hT]
          exact mean_bind _ _ _
        rw [this, mean_update c]
        refine congrArg _ (funext fun v => (ih v _).trans (congrArg _ (funext fun O' => ?_)))
        have : (fun x => (update T c (some v) x).getD (O' x)) = fun x => (T x).getD (update O' c v x) := by
          funext x; by_cases hx : x = c
          · subst hx; simp [hT]
          · simp [hx]
        simp only [fixed, this, pair, hT, Option.getD_none, update_self]
theorem card_le_of_names {names : C → Finset S} {n : ℕ} (p : Prog C V α) (seen : Finset S) (h : Names names n p seen) :
    #seen ≤ n := by
  induction p generalizing seen with
  | ret a => exact h
  | draw μ k ih => obtain ⟨b, -⟩ := μ.support_nonempty; exact ih b seen (h b)
  | ask c k ih => exact (card_le_card subset_union_left).trans (ih (Classical.arbitrary _) _ (h _))

variable {Y : Type} [Fintype Y] [Nonempty Y] (read : (c : C) → Y → V c) (holds : Y → S') (names' : C → Finset S')
  (D : C → Prop) {p : ℝ≥0∞} (hp : ∀ s, mean (unif Y) (fun y => ind (holds y = s)) ≤ p) {q : ℕ}
include hp
theorem meets {k : ℕ} (hk : k ≤ q) (N : Finset S') :
    mean (each k fun _ => unif Y) (fun z => ind (∃ i, holds (z i) ∈ N)) ≤ q * p * #N := by
  calc _ ≤ mean (each k fun _ => unif Y) fun z => ind (∃ i ∈ univ, ∃ s ∈ N, holds (z i) = s) :=
        mean_ind_mono _ fun z _ ⟨i, h⟩ => ⟨i, mem_univ _, _, h, rfl⟩
    _ ≤ ∑ _i : Fin k, ∑ _s ∈ N, p := (mean_ind_exists_le ..).trans (sum_le_sum fun i _ =>
        (mean_each_at (unif Y) i fun y => ind (∃ s ∈ N, holds y = s)).le.trans
          ((mean_ind_exists_le ..).trans (sum_le_sum fun s _ => hp s)))
    _ ≤ _ := by
        rw [sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_comm _ p, ← mul_assoc]
        gcongr
/-- More names to avoid cost their share. -/
theorem widen {k : ℕ} (hk : k ≤ q) (old N : Finset S') {g : (Fin k → Y) → ℝ≥0∞} (hg : ∀ z, g z ≤ 1) :
    mean (each k fun _ => unif Y) (fun z => ind (∀ i, holds (z i) ∉ old) * g z) ≤
      mean (each k fun _ => unif Y) (fun z => ind (∀ i, holds (z i) ∉ old ∪ N) * g z) + q * p * #N := by
  refine le_trans (mean_le_add_bad _ (B := fun z => ∃ i, holds (z i) ∈ N) (fun z => mul_le_one' (ind_le_one _) (hg z))
    fun z _ hz => mul_le_mul_left (ind_mono fun h i hi => (mem_union.1 hi).elim (h i) fun e => hz ⟨i, e⟩) _) ?_
  exact add_le_add_right (meets holds hp hk N) _

theorem record_le {n' : ℕ} (O O' : Table V) (G : Prog C V Prop) (k : ℕ) (hk : k ≤ q) (T : Tab V) (shown seen : Finset S')
    (hn : Names names' n' G seen) (hc : G.Calls (fun c => D c) k) :
    mean (each k fun _ => unif Y) (fun z => ind (∀ i, holds (z i) ∉ shown ∪ seen) * mean (fixed
      (mix (fun c => ∃ s ∈ names' c, s ∈ shown ∨ ∃ i, holds (z i) = s) O O') (G.serve (feed read D) (T, List.ofFn z)))
        fun r => ind r.1) + q * p * #seen ≤
    mean (fixed (pair O O') (G.serve (recorder read holds names' D) ⟨T, shown, seen, False⟩))
      (fun r => ind (r.1 ∧ ¬ r.2.clash)) + q * p * (n' + k) := by
  have one : ∀ {β : Type} (μ : PMF (Prop × β)), mean μ (fun r => ind r.1) ≤ 1 := fun μ => mean_ind_le_one _ _
  induction G generalizing k T shown seen with
  | ret a =>
    simp only [Prog.serve, fixed, mean_pure, not_false_eq_true, and_true]
    refine add_le_add (mean_le _ fun z _ => mul_le_of_le_one_left zero_le (ind_le_one _)) ?_
    gcongr
    exact le_trans (by exact_mod_cast hn) le_self_add
  | draw μ f ih =>
    simp only [Prog.serve, fixed, mean_bind, ← mean_mul μ]
    rw [mean_comm, ← mean_add_const, ← mean_add_const]
    exact mean_mono _ fun b _ => ih b k hk T shown seen (hn b) (hc b)
  | ask c f ih =>
    have e : (#(names' c \ seen) : ℝ≥0∞) + #seen = #(seen ∪ names' c) := by
      rw [← Nat.cast_add, card_sdiff_add_card, union_comm]
    refine (add_le_add_left (widen holds hp hk _ (names' c \ seen) fun _ => one _) _).trans ?_
    rw [add_assoc, ← mul_add, e, union_assoc, union_sdiff_self_eq_union]
    by_cases h : D c
    · have h1 : 1 ≤ k := by simpa [h] using hc.1
      cases hT : T c with
      | some v =>
        simp only [Prog.serve, feed, recorder, if_pos h, hT]
        exact ih v k hk T shown _ (hn v) ((hc.2 v).mono (by omega))
      | none =>
        obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have hr : mean (fixed (pair O O') ((Prog.ask c f).serve (recorder read holds names' D) ⟨T, shown, seen, False⟩))
            (fun r => ind (r.1 ∧ ¬ r.2.clash)) = mean (unif Y) fun y => mean (fixed (pair O O') ((f (read c y)).serve
              (recorder read holds names' D) ⟨update T c (read c y), insert (holds y) shown, seen ∪ names' c,
                False ∨ holds y ∈ seen ∪ names' c ∪ shown⟩)) fun r => ind (r.1 ∧ ¬ r.2.clash) := by
          simp only [Prog.serve, recorder, if_pos h, hT]
          exact mean_bind _ _ _
        rw [hr]
        simp only [each, mean_bind', mean_pure', List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, Prog.serve, feed, if_pos h, hT,
          Fin.forall_fin_succ, Fin.exists_fin_succ]
        rw [← mean_add_const, ← mean_add_const]
        refine mean_mono _ fun y _ => ?_
        by_cases hy : holds y ∈ shown ∪ (seen ∪ names' c)
        · simp only [hy, not_true_eq_false, false_and, ind_false, zero_mul, mean_const, zero_add]
          refine le_add_left ?_
          gcongr
          exact le_trans (by exact_mod_cast card_le_of_names _ _ (hn (read c y))) le_self_add
        · have := ih (read c y) k (by omega) (update T c (read c y)) (insert (holds y) shown) _ (hn _)
            (by simpa [h] using hc.2 (read c y))
          simp only [hy, not_false_eq_true, true_and, union_comm (seen ∪ names' c) shown, or_self]
          refine (add_le_add_left (widen holds hp (Nat.le_of_succ_le hk) _ {holds y} fun _ => one _) _).trans ?_
          rw [card_singleton, Nat.cast_one, mul_one, add_right_comm, Nat.cast_succ, ← add_assoc (n' : ℝ≥0∞), mul_add _ _ 1,
            mul_one, ← add_assoc]
          refine add_le_add_left (le_trans (le_of_eq ?_) this) _
          simp only [mem_insert, insert_union, union_singleton, or_assoc, or_left_comm, eq_comm (a := holds y)]
          rfl
    · have hc' := fun v => (hc.2 v).mono (Nat.sub_le k _)
      simp only [Prog.serve, feed, recorder, if_neg h]
      split_ifs with hs
      · refine le_trans (le_of_eq ?_) (ih (O' c) k hk T shown _ (hn _) (hc' _))
        congr 2; funext z; congr 2
        obtain ⟨s, h1, h2⟩ := hs
        exact congrArg (fun v => fixed _ ((f v).serve _ _)) (if_pos ⟨s, h1, .inl h2⟩)
      · refine le_trans (add_le_add_left (mean_mono _ fun z _ => ?_) _) (ih (O c) k hk T shown _ (hn _) (hc' _))
        by_cases hz : ∀ i, holds (z i) ∉ shown ∪ (seen ∪ names' c)
        · refine mul_le_mul_right (le_of_eq (congrArg (mean · _) ?_)) _
          exact congrArg (fun v => fixed _ ((f v).serve _ _)) (if_neg fun ⟨s, h1, h2⟩ => h2.elim (fun h => hs ⟨s, h1, h⟩)
            fun ⟨i, e⟩ => hz i (by simp [e, h1]))
        · rw [ind_neg hz, zero_mul]; exact zero_le
omit hp
theorem weighs_recorded {w : C → ℕ} (G : Prog C V α) (k : ℕ) (r : Record V S') (h : Weighs w G k) {β : Type}
    (φ : α × Record V S' → β) (T : Tab V) :
    Weighs w (Prod.fst <$> (φ <$> G.serve (recorder read holds names' D) r).serve (keeps fun c => unif (V c)) T) k := by
  induction G generalizing k r T with
  | ret a => trivial
  | draw μ f ih => exact fun b => ih b k r (h b) T
  | ask c f ih =>
    have := fun v => weighs_mono _ (h.2 v) (Nat.sub_le k _)
    simp only [Prog.serve, recorder]
    split_ifs
    · cases r.table c with
      | some v => exact ih v k _ (this v) T
      | none => exact fun y => ih _ k _ (this _) T
    · show Weighs w (Prod.fst <$> (keeps (V := V) (fun c => unif (V c)) (.inr c) T).bind _) k
      simp only [keeps]
      cases T c with
      | some v => exact ih v k _ (this v) T
      | none => exact fun v => ih v k _ (this v) _
    · exact ⟨h.1, fun v => ih v _ _ (h.2 v) T⟩

variable [Fintype A] (G : Round C S A V) (names : C → Finset S) (f : Table V → A) (m n q n' : ℕ) (δ p : ℝ)
theorem steps : Steps read holds names' G names f q n' p := by
  intro ⟨hr, hG, hp, h⟩ G'
  refine ⟨?_, ?_, ?_⟩
  · rw [wins_real, wins_eq, realWin]
    refine congrArg _ (congrArg _ (funext fun O => Eq.trans ?_ (win_draw O G.coins _).symm))
    simp only [G', Round.next, mean_bind', mean_pure']
    exact congrArg _ (funext fun x => win_ahead read _ (fun c ⟨s, hs, _⟩ => hr c ⟨s, hs⟩) O _ q)
  · rw [mul_comm (q : ℝ), mul_assoc]
    refine sparse_of_pointwise G' names' n' (fun z a => names_fed read _ _ ∅ _ _ (hG z.1 a).2) (fun s => ?_) (by positivity)
    simp only [pr_eq, G', Round.next, mean_bind', mean_pure', mean_const, mem_image, unif_pi] at h ⊢
    refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => mean_ind_ne_top _ _) (mean_ind_exists_le ..)).trans ?_
    rw [ENNReal.toReal_sum fun _ _ => mean_ind_ne_top _ _]
    refine (sum_le_sum fun i _ => (congrArg _ (mean_each_at (unif Y) i fun y => ind (holds y = s))).le.trans (h s)).trans ?_
    simp
  · rw [wins_fresh, wins_eq]
    refine toReal_le_add_ofReal (mean_ne_top _ fun _ => win_le_one _ _) (by positivity) ?_
    rw [freshWin, ← mean_add_const]
    refine mean_mono _ fun O _ => ?_
    simp only [G', Round.next, mean_bind', mean_pure']
    refine le_trans ?_ (add_le_add_left (win_draw O G.coins _).ge _)
    rw [← mean_add_const]
    refine mean_mono _ fun x _ => ?_
    have e : ∀ P : Prog (C ⊕ C) (Two V V) Prop, win O (aside (fun c => unif (V c)) P) =
        mean (unif (Table V)) fun O' => mean (fixed (pair O O') P) ind := fun P => by
      rw [win, aside, Law.map_eq, fixed_bind, mean_bind]
      simp only [fixed, mean_pure]
      exact aside_eq O P ind fun _ => none
    refine le_trans ?_ (add_le_add_left (e _).ge _)
    rw [mean_comm, ← mean_add_const, unif_pi]
    refine mean_mono _ fun O' _ => ?_
    have := record_le read holds names' (fun c => ∃ s ∈ names c, s ∈ G.drawn x) (p := .ofReal p) (q := q) (fun s =>
      (ENNReal.le_ofReal_iff_toReal_le (mean_ind_ne_top _ _) hp).2 (pr_eq (unif Y) _ ▸ h s)) O O' (G.play x (f O)) q le_rfl
      (fun _ => none) ∅ ∅ (hG x _).2 ((hG x _).1.of_le fun c hc => by
        obtain ⟨s, hs, -⟩ := @of_decide_eq_true _ (propDecidable _) hc
        exact decide_eq_true ⟨s, hs⟩)
    rw [mul_right_comm (q : ℝ), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    simp only [ENNReal.ofReal_natCast, Law.map_eq, win, ahead, fixed_bind, mean_bind, fixed, mean_pure]
    simpa using this

theorem twice : Twice read holds names' G names f m n q n' δ p := fun hm hδ h => by
  obtain ⟨h1, h2, h3⟩ := steps read holds names' G names f q n' p h
  have a := (figures G names f m n δ hm hδ).1
  have b := (figures _ names' f m n' _ hm h2).2
  have c : 0 ≤ wins f ((G.next read holds names q).fresh names') := pr_nonneg _ _
  have d : 0 ≤ m * (q * n' * p) := by have := h.2.2.1; positivity
  linarith

theorem outerTwice (W : Type) [Fintype W] [Nonempty W] : OuterTwice S A read holds names' m n q n' p W :=
  fun G names f δ hm h => by
  have := expect_le_expect (s := univ) fun w _ => twice read holds names' (G w) (names w) (f w) m n q n' (δ w) p hm (h w).1 (h w).2
  simpa only [expect_add_distrib, ← mul_expect, Fintype.expect_const] using this

theorem recordedCounts (w : C → ℕ) (k : ℕ) : RecordedCounts read holds names' G names w k :=
  fun h a ω => weighs_recorded read holds names' _ _ k _ (h ω a) _ _
end Aggregate.Advice.Proof
