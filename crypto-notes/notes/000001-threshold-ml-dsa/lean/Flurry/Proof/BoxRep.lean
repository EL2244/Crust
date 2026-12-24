import Flurry.Proof.BoxDefs
import Common.Oracle
import Common.Laws
import Common.OracleGames.Proof.Law
import Common.Dist
import Common.Prog
import Common.Tools.Mean
import Common.OracleGames.Statement.Hide
/-! # The early world is the middle world, but for openings that equal a secret of a smaller number -/
noncomputable section
open Common
namespace Flurry.Box
open Classical Function
open scoped ENNReal
variable {St Sd Z : Type} {Y : St → Type} {V : Z → Type}

/-- scan s n returns no secret at numbers from n on, and draws only secrets of the context s under n. -/
theorem scan_path (μ : (z : St × ℕ ⊕ Z) → PMF (Two (fun _ => Sd) V z)) (s : St) (n : ℕ) (T : Tab (Two (fun _ => Sd) V)) :
    ∀ r ∈ (lazyT μ (scan s n) T).support, (∀ i, n ≤ i → r.1 i = none) ∧
      ∀ z, (∀ i < n, z ≠ .inl (s, i)) → r.2 z = T z := by
  induction n with
  | zero =>
    intro r hr
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | succ k ih =>
    intro r hr
    simp only [scan, lazyT_bind, lazyT_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
    obtain ⟨a, ha, b, hb, rfl⟩ := hr
    obtain ⟨a1, a2⟩ := ih a ha
    refine ⟨fun i hi => ?_, fun z hz => ?_⟩
    · exact (update_of_ne (show i ≠ k by omega) _ _).trans (a1 i (by omega))
    refine Eq.trans ?_ (a2 z fun i hi => hz i (by omega))
    cases e : a.2 (.inl (s, k)) with
    | some v =>
      rw [lazyT_call_some _ e, PMF.mem_support_pure_iff] at hb
      rw [hb]
    | none =>
      rw [lazyT_call_none _ e, PMF.mem_support_map_iff] at hb
      obtain ⟨v, -, rfl⟩ := hb
      dsimp only
      rw [@update_of_ne _ _ (_) _ _ (hz k (by omega))]
theorem few_seeds {u : ℕ → Option Sd} {n : ℕ} (h : ∀ i, n ≤ i → u i = none) :
    {sd | ∃ i, u i = some sd}.encard ≤ n := by
  induction n generalizing u with
  | zero =>
    have : {sd | ∃ i, u i = some sd} = ∅ := Set.eq_empty_of_forall_notMem fun sd ⟨i, e⟩ => by
      rw [h i (Nat.zero_le i)] at e; cases e
    simp [this]
  | succ k ih =>
    have sub : {sd | ∃ i, u i = some sd} ⊆ {sd | ∃ i, update u k none i = some sd} ∪ {sd | u k = some sd} := by
      rintro sd ⟨i, e⟩
      by_cases hi : i = k
      · exact .inr (hi ▸ e)
      · exact .inl ⟨i, (update_of_ne hi _ _).trans e⟩
    have one : {sd | u k = some sd}.encard ≤ 1 :=
      Set.encard_le_one_iff.2 fun a b ha hb => Option.some.inj ((show u k = some a from ha).symm.trans hb)
    have less := ih (u := update u k none) fun i hi => by
      by_cases e : i = k
      · subst e; exact update_self ..
      · exact (update_of_ne e _ _).trans (h i (by omega))
    refine (Set.encard_le_encard sub).trans ((Set.encard_union_le _ _).trans ?_)
    exact_mod_cast add_le_add less one

variable [Fintype Sd] [Nonempty Sd] (ν : (s : St) → PMF (Y s)) (m : ℕ)
/-- No cell is written, the tables agree on the points, and no secret is drawn at a number that is still free. -/
def Paired (B : Box Sd Y) (T : Tab (Ans Sd Y)) (T' : Tab (Mid Sd Y)) : Prop :=
  B.cells = (fun _ => none) ∧ (∀ p, T' (.inr p) = T p) ∧ ∀ s n, B.next ≤ n → T' (.inl (s, n)) = none
/-- A bound on the probability that an opening with a number from k on equals a secret of a smaller number. -/
def ahead (Sd : Type) [Fintype Sd] (m k : ℕ) : ℝ≥0∞ := (∑ j ∈ Finset.Ico k m, (j : ℝ≥0∞)) / Fintype.card Sd
omit [Nonempty Sd] in
theorem ahead_step {k n : ℕ} (h : k ≤ n ∧ n < m) :
    (n : ℝ≥0∞) / Fintype.card Sd + ahead Sd m (n + 1) ≤ ahead Sd m k := by
  rw [ahead, ahead, ← ENNReal.add_div, ← Finset.sum_insert (f := fun j : ℕ => (j : ℝ≥0∞)) (by simp)]
  refine ENNReal.div_le_div_right (Finset.sum_le_sum_of_subset fun j hj => ?_) _
  simp only [Finset.mem_insert, Finset.mem_Ico] at hj ⊢
  omega
omit [Fintype Sd] [Nonempty Sd] in
theorem Paired.put {B : Box Sd Y} {T : Tab (Ans Sd Y)} {T' : Tab (Mid Sd Y)} (h : Paired B T T') (p : St × Sd)
    (v : Y p.1) {i : DecidableEq (St × Sd)} {i' : DecidableEq (St × ℕ ⊕ St × Sd)} :
    Paired B (@update _ _ i T p (some v)) (@update _ _ i' T' (.inr p) (some v)) := by
  refine ⟨h.1, fun q => ?_, fun s n hn => (update_of_ne (by simp) _ _).trans (h.2.2 s n hn)⟩
  by_cases e : q = p
  · subst e; rw [update_self, update_self]
  · exact (update_of_ne (by simpa using e) _ _).trans ((h.2.1 q).trans (update_of_ne e _ _).symm)
/-- A call at a point gives the same answer on both sides. -/
theorem call_le {B : Box Sd Y} {T : Tab (Ans Sd Y)} {T' : Tab (Mid Sd Y)} (h : Paired B T T') (p : St × Sd)
    {F : Y p.1 × Tab (Ans Sd Y) → ℝ≥0∞} {F' : Y p.1 × Tab (Mid Sd Y) → ℝ≥0∞} {c : ℝ≥0∞}
    (hF : ∀ v U U', Paired B U U' → F (v, U) ≤ F' (v, U') + c) :
    mean (lazyT (V := Ans Sd Y) (fun p => ν p.1) (call p) T) F ≤ mean (lazyT (midLaw ν) (call (.inr p)) T') F' + c := by
  cases e : T p with
  | some v =>
    rw [lazyT_call_some _ e, lazyT_call_some _ ((h.2.1 p).trans e), mean_pure, mean_pure]
    exact hF v T T' h
  | none =>
    rw [lazyT_call_none _ e, lazyT_call_none _ ((h.2.1 p).trans e), mean_map, mean_map, ← mean_const (ν p.1) c]
    refine le_trans (mean_mono _ fun v _ => ?_) (mean_add (ν p.1) _ _).le
    exact hF v _ _ (h.put p v)

/-- The events of the two worlds. -/
def finEarly : Bool → Box Sd Y → Tab (Ans Sd Y) → ℝ≥0∞ := fun b B _ => ind (b = true ∨ ¬ B.shown.Nodup)
def finMid : Bool → Box Sd Y × Prop → Tab (Mid Sd Y) → ℝ≥0∞ :=
  fun b s _ => ind ((b = true ∨ ¬ s.1.shown.Nodup) ∧ ¬ s.2)
theorem early_le (D : Player Sd Y Bool) : ∀ B T T', Paired B T T' →
    lval (V := Ans Sd Y) (fun p => ν p.1) (world ν m false) finEarly D B T ≤
      lval (midLaw ν) (mid m) finMid D (B, False) T' + ahead Sd m B.next := by
  induction D with
  | ret b =>
    intro B T T' _
    rw [lval_ret, lval_ret]
    exact (ind_mono fun h => ⟨h, id⟩).trans le_self_add
  | draw p k ih =>
    intro B T T' h
    rw [lval_draw, lval_draw, ← mean_const p (ahead Sd m B.next), ← mean_add]
    exact mean_mono p fun b _ => ih b B T T' h
  | ask c k ih =>
    intro B T T' h
    rw [lval_ask, lval_ask]
    have read : ∀ p : St × Sd, (B.cells p).elim (call p : Prog _ (Ans Sd Y) _) pure = call p := fun p => by rw [h.1]; rfl
    rcases c with (⟨s, n⟩ | n) | p | p
    · by_cases hc : B.next ≤ n ∧ n < m
      swap
      · simp only [world, mid, if_neg hc, lazyT_pure, mean_pure]
        exact ih _ B T T' h
      simp only [world, mid, if_pos hc, Bool.false_eq_true, if_false, lazyT_bind, lazyT_pure, lazyT_sample, mean_bind,
        mean_map, mean_pure]
      refine le_trans ?_ (add_le_add le_rfl (ahead_step m hc))
      rw [← mean_const (lazyT (midLaw ν) (scan s n) T') (_ + ahead Sd m (n + 1)), ← mean_add]
      refine (mean_const (lazyT (midLaw ν) (scan s n) T') _).ge.trans (mean_mono _ fun r hr => ?_)
      obtain ⟨r1, r2⟩ := scan_path _ s n T' r hr
      have fresh : r.2 (.inl (s, n)) = none :=
        (r2 _ fun i hi e => by cases e; exact lt_irrefl _ hi).trans (h.2.2 s n hc.1)
      rw [lazyT_call_none _ fresh, mean_map]
      refine le_trans ?_ (add_le_add le_rfl (add_le_add (mean_unif_set _ n (few_seeds r1)) le_rfl))
      rw [← mean_const (unif Sd) (ahead Sd m (n + 1)), ← mean_add]
      refine le_trans (mean_mono _ fun sd _ => ?_) (mean_add (unif Sd) _ _).le
      by_cases hit : ∃ i, r.1 i = some sd
      · refine le_trans (mean_le _ fun _ _ => mean_le _ fun _ _ => ind_le_one _) (le_add_left (le_add_right ?_))
        exact (if_pos hit).ge
      have e : (False ∨ ∃ i, r.1 i = some sd) = False := by simp [hit]
      refine le_trans ?_ (add_le_add le_rfl le_add_self)
      simp only [e]
      have h' : Paired { B with next := n + 1 } T
          (@update _ _ (fun a b => propDecidable (a = b)) r.2 (.inl (s, n)) (some sd)) := by
        refine ⟨h.1, fun p => ?_, fun s' n' hn => ?_⟩
        · exact (@update_of_ne _ _ (_) _ _ (by simp) _ _).trans ((r2 _ fun i _ => by simp).trans (h.2.1 p))
        · have hn : n + 1 ≤ n' := hn
          refine (@update_of_ne _ _ (_) _ _ (fun e => by cases e; omega) _ _).trans
            ((r2 _ fun i hi e => ?_).trans ?_)
          · cases e; omega
          · exact h.2.2 s' n' (by omega)
      refine call_le ν h' (s, sd) fun v U U' hU => ?_
      exact ih (some v) { B with next := n + 1, made := update B.made n (some ⟨s, sd, v⟩) } U U' hU
    · simp only [world, mid]
      rcases e : B.made n with _ | ⟨s, sd, v⟩
      · simp only [Option.elim, lazyT_pure, mean_pure]
        exact ih _ B T T' h
      · simp only [Option.elim, Bool.false_eq_true, if_false, lazyT_bind, lazyT_pure, mean_bind, mean_pure]
        exact ih _ { B with made := update B.made n none, shown := (s, sd) :: B.shown } T T' h
    · simp only [world, mid, read, lazyT_map, mean_map]
      exact call_le ν h p fun v U U' hU => ih v B U U' hU
    · simp only [world, mid, read, lazyT_map, mean_map]
      exact call_le ν h p fun v U U' hU => ih v B U U' hU

/-- The mass of True under an event of the output and the last state. -/
theorem lazy_event {Q α σ : Type} {R : Q → Type} (μ : (z : Z) → PMF (V z)) (h : (x : Q) → σ → Prog Z V (R x × σ))
    (E : α × σ → Prop) (p : Prog Q R α) (s : σ) (T : Tab V) :
    lazy μ (E <$> p.serve h s) T True = lval μ h (fun a s _ => ind (E (a, s))) p s T := by
  rw [← mean_ind_true, lazy_map, lazy_eq_map, mean_map, mean_map]; rfl
theorem ahead_zero : (ahead Sd m 0).toReal ≤ (m : ℝ) ^ 2 / (2 * Fintype.card Sd) := by
  have c : (0 : ℝ) < Fintype.card Sd := by exact_mod_cast Fintype.card_pos
  have two : (∑ j ∈ Finset.range m, j) * 2 ≤ m * m :=
    (Finset.sum_range_id_mul_two m).le.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have two' : ((∑ j ∈ Finset.range m, j : ℕ) : ℝ) * 2 ≤ m * m := by exact_mod_cast two
  rw [ahead, ← Finset.range_eq_Ico, ← Nat.cast_sum, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, div_le_div_iff₀ c (by positivity)]
  nlinarith
theorem repeats : Repeats := by
  intro St Sd Y _ _ ν m D
  have key := early_le ν m D Box.empty (fun _ => none) (fun _ => none) ⟨rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  have a : lval (midLaw ν) (mid m) finMid D (Box.empty, False) (fun _ => none) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun _ _ => ind_le_one _)
  have b : ahead Sd m 0 ≠ ⊤ := by
    rw [ahead, ← Nat.cast_sum]
    exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by exact_mod_cast Fintype.card_ne_zero)
  rw [chance, midChance, lazy_event, lazy_event]
  simp only [true_and]
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨a, b⟩) key).trans ?_
  rw [ENNReal.toReal_add a b]
  exact add_le_add le_rfl (ahead_zero m)
end Flurry.Box
