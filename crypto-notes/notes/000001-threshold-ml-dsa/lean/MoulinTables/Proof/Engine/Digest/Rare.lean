import MoulinTables.Proof.Engine.Digest.Plan

/-! # The digests of the trees in the log rarely meet each other or an early digest -/
noncomputable section
namespace MoulinTables.Digest
open Finset Function Classical Common Common.Prog Forest
open scoped ENNReal
namespace Scheme
variable {B : Scheme} {α : Type}

/-- The cells of trees in a table. -/
def cells (T : Tab (Wide.Ans B)) (τ : B.Tree) : Option B.D := T (.inr τ)
/-- Two cells hold one digest, or a cell holds a digest of `E`. -/
def Hit (E : List B.D) (c : B.Tree → Option B.D) : Prop :=
  (∃ τ τ' d, τ ≠ τ' ∧ c τ = some d ∧ c τ' = some d) ∨ ∃ τ, ∃ d ∈ E, c τ = some d
/-- The trees of the list whose cells are empty. -/
def pend (L : List B.Tree) (c : B.Tree → Option B.D) : ℕ := L.countP fun τ => decide (c τ = none)
/-- The chance that a new digest meets one of `n`. -/
def rate (B : Scheme) (n : ℕ) : ℝ≥0∞ := n * (Fintype.card B.D : ℝ≥0∞)⁻¹
theorem cells_tree (T : Tab (Wide.Ans B)) (τ : B.Tree) (d : B.D) {i : DecidableEq B.Wide} :
    cells (@update _ _ i T (.inr τ) (some d)) = update (cells T) τ (some d) := by
  funext σ
  by_cases e : σ = τ
  · subst e; simp [cells]
  · rw [update_of_ne e]; exact Layer.upd_ne (by simpa using e)
theorem cells_low {T : Tab (Wide.Ans B)} {z r} (h : r ∈ (ro B.wide (.inl z) T).support) : cells r.2 = cells T := by
  rw [(mem_ro _ h).1]; funext σ; exact Layer.upd_ne (by simp)
theorem pend_mono {L : List B.Tree} {c c' : B.Tree → Option B.D} (h : ∀ τ, c' τ = none → c τ = none) : pend L c' ≤ pend L c :=
  List.countP_mono_left fun τ _ e => by simpa using h τ (by simpa using e)
theorem pend_append (L L' : List B.Tree) (c) : pend (L ++ L') c ≤ L.length + pend L' c := by
  rw [pend, List.countP_append]; exact Nat.add_le_add_right List.countP_le_length _
theorem mean_mem (l : List B.D) : (mean (unif B.D) fun d => ind (d ∈ l)) ≤ l.length * (Fintype.card B.D : ℝ≥0∞)⁻¹ := by
  induction l with
  | nil => exact mean_le _ fun d _ => (ind_neg (by simp)).trans_le zero_le
  | cons a l ih =>
    refine (mean_mono _ fun d _ => (ind_congr List.mem_cons).le).trans ((mean_ind_or_le ..).trans ?_)
    rw [mean_ind_eq, unif_apply, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]; gcongr

variable {n : ℕ} {L : List B.Tree} {E : List B.D} {c : ℝ≥0∞}
/-- One call of the cell of a tree. -/
theorem tree_le {T : Tab (Wide.Ans B)} (cover : ∀ σ, cells T σ ≠ none → σ ∈ L) (size : L.length + E.length ≤ n) (τ : B.Tree)
    {G : B.D × Tab (Wide.Ans B) → ℝ≥0∞} (hG : ∀ d T', cells T' = update (cells T) τ (some d) → (cells T τ = none ∨ cells T τ = some d) →
      G (d, T') ≤ ind (Hit E (cells T')) + c) :
    mean (ro B.wide (.inr τ) T) G ≤ ind (Hit E (cells T)) + ind (cells T τ = none) * B.rate n + c := by
  rcases h : cells T τ with _ | d
  · rw [ro_none B.wide (z := .inr τ) (T := T) h, mean_map, ind_pos rfl, one_mul]
    refine (mean_mono (unif B.D) (g' := fun d => ind (Hit E (cells T)) + c + ind (d ∈ L.filterMap (cells T) ++ E)) fun d _ => ?_).trans ?_
    · refine (hG d _ (cells_tree ..) (.inl h)).trans ?_
      rw [add_right_comm]
      refine add_le_add ((ind_mono ?_).trans (ind_or_le _ _)) le_rfl
      rw [cells_tree]
      have old {σ} (e : cells T σ = some d) : d ∈ L.filterMap (cells T) ++ E :=
        List.mem_append_left _ (List.mem_filterMap.2 ⟨σ, cover σ (by simp [e]), e⟩)
      rintro (⟨σ, σ', v, ne, a, b⟩ | ⟨σ, v, m, a⟩)
      · by_cases e : σ = τ
        · subst e
          rw [update_self] at a; rw [update_of_ne ne.symm] at b
          cases a; exact .inr (old b)
        · rw [update_of_ne e] at a
          by_cases e' : σ' = τ
          · subst e'; rw [update_self] at b; cases b; exact .inr (old a)
          · rw [update_of_ne e'] at b; exact .inl (.inl ⟨σ, σ', v, ne, a, b⟩)
      · by_cases e : σ = τ
        · subst e; rw [update_self] at a; cases a; exact .inr (List.mem_append_right _ m)
        · rw [update_of_ne e] at a; exact .inl (.inr ⟨σ, v, m, a⟩)
    · rw [mean_add, mean_const, add_right_comm]
      refine add_le_add (add_le_add le_rfl ((mean_mem _).trans ?_)) le_rfl
      have := List.length_filterMap_le (cells T) L
      rw [rate, List.length_append]; gcongr; omega
  · rw [ro_some B.wide (z := .inr τ) (T := T) (v := d) h, mean_pure]
    refine (hG d T (by rw [← h, update_eq_self]) (.inr h)).trans ?_
    gcongr; exact le_self_add
/-- The calls at the end. -/
theorem last_le (l : List B.Tree) (sub : ∀ τ ∈ l, τ ∈ L) (size : L.length + E.length ≤ n) {T : Tab (Wide.Ans B)} (cover : ∀ σ, cells T σ ≠ none → σ ∈ L)
    {G : List (B.Tree × B.D) × Tab (Wide.Ans B) → ℝ≥0∞} (hG : ∀ r, (∀ σ d, cells T σ = some d → cells r.2 σ = some d) →
      (∀ x ∈ r.1, cells r.2 x.1 = some x.2) → G r ≤ ind (Hit E (cells r.2)) + c) :
    mean (lawWith (ro B.wide) (l.mapM fun τ => (τ, ·) <$> B.tree τ) T) G ≤ ind (Hit E (cells T)) + pend l (cells T) * B.rate n + c := by
  induction l generalizing T G with
  | nil =>
    rw [List.mapM_nil, mean_lawWith_pure]
    exact (hG _ (fun _ _ e => e) fun _ h => absurd h List.not_mem_nil).trans (by gcongr; exact le_self_add)
  | cons τ l ih =>
    rw [List.mapM_cons, mean_lawWith_seq, mean_lawWith_map, tree, lawWith_call]
    refine (tree_le (E := E) (c := pend l (cells T) * B.rate n + c) cover size τ fun d T' e o => ?_).trans (le_of_eq ?_)
    · have keep (σ v) (h : cells T σ = some v) : cells T' σ = some v := by
        rw [e]
        by_cases q : σ = τ
        · subst q; rw [update_self]; rcases o with o | o <;> simp_all
        · rwa [update_of_ne q]
      rw [mean_lawWith_seq]
      refine (ih (fun σ h => sub σ (List.mem_cons_of_mem _ h)) (fun σ h => ?_) fun r k a => ?_).trans ?_
      · by_cases q : σ = τ
        · exact q ▸ sub τ List.mem_cons_self
        · rw [e, update_of_ne q] at h; exact cover σ h
      · rw [mean_lawWith_pure]
        refine hG _ (fun σ v h => k σ v (keep σ v h)) fun x hx => ?_
        rcases List.mem_cons.1 hx with rfl | hx
        exacts [k τ d (by rw [e, update_self]), a x hx]
      · rw [add_assoc]
        gcongr
        refine pend_mono fun σ h => ?_
        rcases q : cells T σ with _ | v
        exacts [rfl, absurd ((keep σ v q).symm.trans h) nofun]
    · rw [pend, pend, List.countP_cons]
      by_cases q : cells T τ = none
      · rw [ind_pos q, if_pos (decide_eq_true q), Nat.cast_succ]; ring
      · rw [ind_neg q, if_neg (by simpa using q), add_zero]; ring

/-! ## The run -/
theorem read_seen {k : Seen B.Tag B.D} {ds : List B.D} {b} (h : k.read ds = some b) : ∀ d ∈ ds, k d ≠ none := by
  induction ds generalizing b with
  | nil => nofun
  | cons a l ih =>
    have e : k.read (a :: l) = (k a).bind fun x => cons x.1 x.2 <$> k.read l := rfl
    rcases q : k a with _ | x
    · rw [e, q] at h; cases h
    · rcases q' : k.read l with _ | f
      · rw [e, q, q'] at h; cases h
      · exact List.forall_mem_cons.2 ⟨by simp [q], ih q'⟩
theorem miss_none {s : B.Log} {ds d} (h : d ∈ s.miss ds) : s.seen d = none ∧ d ∈ ds := by
  have := Option.mem_toList.1 h
  exact ⟨by simpa using List.find?_some this, List.mem_of_find?_eq_some this⟩
theorem miss_le (s : B.Log) (ds) : (s.miss ds).length ≤ 1 := by unfold Log.miss; cases ds.find? _ <;> simp
theorem miss_read {s : B.Log} {ds b} (h : s.seen.read ds = some b) : s.miss ds = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun d m => read_seen h d (miss_none m).2 (miss_none m).1
theorem note_keeps {k : Seen B.Tag B.D} {t ds d e} (h : k e ≠ none) : k.note t ds d e ≠ none := by
  unfold Seen.note
  cases k.read ds with
  | none => exact h
  | some b =>
    by_cases q : e = d
    · subst q; simp
    · simpa [update_of_ne q] using h
/-- Each cell that was read belongs to a tree of the log, and its digest was seen. At most `m` trees and early digests were noted. -/
structure Kept' (s : B.Log) (c : B.Tree → Option B.D) (m : ℕ) : Prop where
  cover : ∀ σ, c σ ≠ none → σ ∈ s.trees
  noted : ∀ σ d, c σ = some d → s.seen d ≠ none
  size : s.trees.length + s.early.length ≤ m
/-- The potential. -/
def worth (n : ℕ) (s : B.Log) (c : B.Tree → Option B.D) : ℝ≥0∞ := ind (Hit s.early c) + pend s.trees c * B.rate n
theorem hit_miss {s : B.Log} {c m} (k : Kept' s c m) (ds) : ind (Hit (s.miss ds ++ s.early) c) ≤ ind (Hit s.early c) := ind_mono <| Or.imp_right
  fun ⟨σ, d, a, e⟩ => (List.mem_append.1 a).elim (fun a => absurd (miss_none a).1 (k.noted σ d e)) fun a => ⟨σ, d, a, e⟩
/-- New trees and one early digest beside the same cells. -/
theorem more {s s' : B.Log} {c m w} (k : Kept' s c m) (l : List B.Tree) (ds) (t : s'.trees = l ++ s.trees) (e : s'.early = s.miss ds ++ s.early)
    (v : ∀ d, s.seen d ≠ none → s'.seen d ≠ none) (len : l.length + (s.miss ds).length ≤ w) :
    Kept' s' c (m + w) ∧ worth n s' c ≤ worth n s c + w * B.rate n := by
  refine ⟨⟨fun σ h => t ▸ List.mem_append_right _ (k.cover σ h), fun σ d h => v d (k.noted σ d h), ?_⟩, ?_⟩
  · have := k.size; rw [t, e, List.length_append, List.length_append]; omega
  · rw [worth, worth, t, e, add_assoc, ← add_mul, ← Nat.cast_add]
    have := pend_append l s.trees c
    gcongr
    exacts [hit_miss k ds, by omega]
theorem low_le {z} {T : Tab (Wide.Ans B)} {G : B.Below z × Tab (Wide.Ans B) → ℝ≥0∞} {a : ℝ≥0∞} (h : ∀ r, cells r.2 = cells T → G r ≤ a) :
    mean (lawWith (ro B.wide) (B.low z) T) G ≤ a := by
  rw [low, lawWith_call]; exact mean_le _ fun r hr => h r (cells_low hr)
theorem step (x : B.Call) {s : B.Log} {T : Tab (Wide.Ans B)} {m} (k : Kept' s (cells T) m) (room : m + B.weight x ≤ n)
    {G : (B.Ans x × B.Log) × Tab (Wide.Ans B) → ℝ≥0∞} (hG : ∀ r, Kept' r.1.2 (cells r.2) (m + B.weight x) → G r ≤ worth n r.1.2 (cells r.2) + c) :
    mean (lawWith (ro B.wide) (B.ideal' x s) T) G ≤ worth n s (cells T) + B.weight x * B.rate n + c := by
  have fin {r : (B.Ans x × B.Log) × Tab (Wide.Ans B)} (e : cells r.2 = cells T)
      (h : Kept' r.1.2 (cells T) (m + B.weight x) ∧ worth n r.1.2 (cells T) ≤ worth n s (cells T) + B.weight x * B.rate n) :
      G r ≤ worth n s (cells T) + B.weight x * B.rate n + c := (hG r (e ▸ h.1)).trans (by rw [e]; exact add_le_add h.2 le_rfl)
  rcases x with (z | ⟨t | u, ds⟩) | y | ⟨t, b, d⟩
  · rw [ideal', mean_lawWith_map]
    exact low_le fun r e => fin e (more k [] [] rfl rfl (fun _ h => h) (Nat.zero_le _))
  · have one : ((s.seen.read ds).map (t, ·)).toList.length + (s.miss ds).length ≤ 1 := by
      rcases q : s.seen.read ds with _ | b
      · simpa using miss_le s ds
      · simp [miss_read q]
    have same (d : B.D) (M : B.Memo) := more (n := n) (s' := ⟨M, s.seen.note t ds d, ((s.seen.read ds).map (t, ·)).toList ++ s.trees, s.miss ds ++ s.early⟩)
      k _ ds rfl rfl (fun _ => note_keeps) one
    rw [ideal', mean_lawWith_map, take]
    rcases s.memo.1 (t, ds) with _ | d
    swap
    · exact (mean_lawWith_pure ..).trans_le (fin rfl (same d _))
    rcases q : (s.seen.read ds).filter fun b => decide ((t, b) ∉ s.memo.2) with _ | b
    · simp only [Option.elim, mean_lawWith_map]
      exact low_le fun r e => fin e (same _ _)
    have rd : s.seen.read ds = some b := (Option.filter_eq_some_iff.1 q).1
    simp only [Option.elim, mean_lawWith_map, tree, lawWith_call]
    have sz := k.size
    have w : B.weight (.inl (.inr (.inl t, ds))) = 1 := rfl
    refine (tree_le (E := s.early) (c := pend s.trees (cells T) * B.rate n + c) k.cover (n := n) (by omega) (t, b) fun d T' e o => ?_).trans ?_
    · have keep (σ) (h : cells T' σ = none) : cells T σ = none := by
        rw [e] at h
        by_cases q : σ = (t, b)
        · subst q; rw [update_self] at h; cases h
        · rwa [update_of_ne q] at h
      refine (hG _ ⟨fun σ h => ?_, fun σ v h => ?_, ?_⟩).trans ?_
      · simp only [rd, Option.map_some, Option.toList_some, List.singleton_append, List.mem_cons]
        by_cases q : σ = (t, b)
        · exact .inl q
        · rw [e, update_of_ne q] at h; exact .inr (k.cover σ h)
      · by_cases q : σ = (t, b)
        · subst q
          rw [e, update_self] at h; cases h
          simp [Seen.note, rd]
        · rw [e, update_of_ne q] at h; exact note_keeps (k.noted σ v h)
      · simp only [List.length_append]; omega
      · simp only [worth, rd, miss_read rd, Option.map_some, Option.toList_some, List.singleton_append, List.nil_append]
        rw [pend, List.countP_cons, if_neg (by simp [e]), add_zero, add_assoc]
        gcongr
        exact pend_mono keep
    · rw [worth, w, Nat.cast_one, ← add_assoc, add_right_comm (ind _)]
      gcongr
      exact ind_le_one _
  · rw [ideal', mean_lawWith_map]
    have h := more (n := n) (s' := { s with early := s.miss ds ++ s.early }) k [] ds rfl rfl (fun _ h => h) (by simpa using miss_le s ds)
    cases B.label u (s.seen.read ds) with
    | none => exact low_le fun r e => fin e h
    | some z => rw [Option.elim, mean_lawWith_map]; exact low_le fun r e => fin e h
  · rw [ideal', mean_lawWith_map]
    exact low_le fun r e => fin e (more k _ [] rfl rfl (fun _ h => h) le_rfl)
  · exact (mean_lawWith_pure ..).trans_le (fin rfl (more k _ [d] rfl rfl (fun _ h => h) (Nat.add_le_add_left (miss_le s [d]) _)))
theorem run_le (P : B.Code α) {l m : ℕ} (h : P.Spent B.weight l) (room : m + l ≤ n) {s : B.Log} {T : Tab (Wide.Ans B)} (k : Kept' s (cells T) m) :
    (mean (lawWith (ro B.wide) (P.serve B.ideal' s >>= fun r => r.2.clash) T) fun r => ind r.1) ≤ worth n s (cells T) + l * B.rate n := by
  induction P generalizing l m s T with
  | ret a =>
    show mean (lawWith _ s.clash T) _ ≤ _
    rw [Log.clash, mean_lawWith_map]
    have := k.size
    refine last_le s.trees (fun _ h => h) (by omega) k.cover fun r _ a => le_trans (ind_mono ?_) le_self_add
    rintro (⟨x, hx, y, hy, ne, e⟩ | ⟨d, hd, x, hx, e⟩)
    exacts [.inl ⟨x.1, y.1, x.2, ne, a x hx, e ▸ a y hy⟩, .inr ⟨x.1, d, hd, e ▸ a x hx⟩]
  | draw q f ih =>
    show mean (lawWith _ (sample q >>= fun b => (f b).serve B.ideal' s >>= fun r => r.2.clash) T) _ ≤ _
    rw [mean_lawWith_sample_seq]
    exact mean_le _ fun b _ => ih b (h b) room k
  | ask x f ih =>
    have w := h.1
    rw [ask_eq, serve_seq, serve_call, LawfulMonad.bind_assoc, mean_lawWith_seq]
    refine (step x k (by omega) (c := (l - B.weight x : ℕ) * B.rate n) fun r k' => ih r.1.1 (h.2 _) (by omega) k').trans (le_of_eq ?_)
    rw [add_assoc, ← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' w]
end Scheme
open Scheme

theorem rare : Rare := fun B P n h => by
  rw [← mean_ind_true, Layer.mean_lazy, idealRun]
  refine (run_le (n := n) (m := 0) P h (by omega) ⟨fun _ e => absurd rfl e, fun _ _ e => (by cases e), le_rfl⟩).trans (le_of_eq ?_)
  rw [worth, ind_neg (by rintro (⟨_, _, _, _, e, _⟩ | ⟨_, _, _, e⟩) <;> cases e), pend, List.countP_nil, Nat.cast_zero, zero_mul, zero_add, zero_add, rate,
    ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast, div_eq_mul_inv, sq, mul_assoc]

end MoulinTables.Digest
