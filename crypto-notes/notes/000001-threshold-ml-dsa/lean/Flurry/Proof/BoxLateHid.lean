import Flurry.Proof.BoxDefs
import Common.Laws
import Common.OracleGames.Proof.Law
import Common.Prog
import Common.Dist
import Common.Tools.Mean
import Common.Oracle
import Common.OracleGames.Statement.Hide
/-! # The secrets of the box's host stay hidden in world false

World false reads a secret only when it shows it, and it then writes the cell at that opening. So each secret that could
meet a named point with no cell is still undrawn at the end. -/
noncomputable section
open Common
namespace Flurry.Box
open Classical Function
open scoped ENNReal
variable {St Sd Z α : Type} {Y : St → Type} {V : Z → Type}

theorem call_support {μ : (z : Z) → PMF (V z)} {z : Z} {T : Tab V} {r : V z × Tab V}
    (h : r ∈ (lazyT μ (call z) T).support) : (T z = some r.1 ∧ r.2 = T) ∨ (T z = none ∧ r.2 = update T z (some r.1)) := by
  cases e : T z with
  | some v =>
    rw [lazyT_call_some μ e, PMF.mem_support_pure_iff] at h
    subst h; exact .inl ⟨rfl, rfl⟩
  | none =>
    rw [lazyT_call_none μ e, PMF.mem_support_map_iff] at h
    obtain ⟨v, -, rfl⟩ := h; exact .inr ⟨rfl, rfl⟩
theorem call_other {μ : (z : Z) → PMF (V z)} {z z' : Z} {T : Tab V} {r : V z × Tab V}
    (h : r ∈ (lazyT μ (call z) T).support) (e : z' ≠ z) : r.2 z' = T z' := by
  rcases call_support h with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
  exact update_of_ne e ..
theorem map_true (p : PMF α) (f : α → Bool) : p.map f true = mean p fun a => ind (f a = true) := by
  rw [← mean_map p f fun b => ind (b = true), mean, tsum_fintype]
  simp [ind]

section
variable {μ : (z : St × ℕ ⊕ Z) → PMF (Two (fun _ => Sd) V z)} (s : St)
theorem lazyT_scan (k : ℕ) (T : Tab (Two (fun _ : St × ℕ => Sd) V)) : lazyT μ (scan s (k + 1)) T =
    (lazyT μ (scan s k) T).bind fun r => (lazyT μ (call (Sum.inl (s, k))) r.2).map fun a =>
      (update r.1 k (some a.1), a.2) := by
  rw [scan, lazyT_bind]
  exact congrArg _ (funext fun r => lazyT_bind ..)
/-- scan s k draws no secret with a number from k on. -/
theorem scan_frame (k : ℕ) (T : Tab (Two (fun _ : St × ℕ => Sd) V)) {j : ℕ} (hj : k ≤ j) :
    ∀ r ∈ (lazyT μ (scan s k) T).support, r.2 (.inl (s, j)) = T (.inl (s, j)) := by
  induction k with
  | zero => intro r hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; rfl
  | succ k ih =>
    intro r hr
    rw [lazyT_scan, PMF.mem_support_bind_iff] at hr
    obtain ⟨r1, h1, h2⟩ := hr
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h2
    exact (call_other ha fun e => by simp at e; omega).trans (ih (by omega) r1 h1)
/-- Secrets that differ from sd or are undrawn meet sd with probability at most k over the number of openings. -/
theorem scan_meets [Fintype Sd] [Nonempty Sd] (hμ : ∀ q, μ (.inl q) = unif Sd) (sd : Sd) (k : ℕ) (T : Tab (Two (fun _ : St × ℕ => Sd) V))
    (hT : ∀ i, T (.inl (s, i)) ≠ some sd) :
    mean (lazyT μ (scan s k) T) (fun r => ind (∃ i, r.1 i = some sd)) ≤ k / Fintype.card Sd := by
  induction k with
  | zero => exact (mean_pure _ _).le.trans (by simp [ind])
  | succ k ih =>
    rw [lazyT_scan, mean_bind, Nat.cast_succ, ENNReal.add_div, ← mean_const (lazyT μ (scan s k) T) (1 / _)]
    refine le_trans ?_ (add_le_add ih le_rfl)
    rw [← mean_add]
    refine mean_mono _ fun r hr => ?_
    have one : mean (lazyT μ (call (Sum.inl (s, k))) r.2) (fun a => ind (a.1 = sd)) ≤ 1 / Fintype.card Sd := by
      have e := scan_frame s k T le_rfl r hr
      cases h : r.2 (.inl (s, k)) with
      | some v =>
        have : v ≠ sd := fun h' => hT k (by rw [← e, h, h'])
        rw [lazyT_call_some μ h, mean_pure]; simp [ind, this]
      | none =>
        rw [lazyT_call_none μ h, mean_map, hμ]
        simpa using mean_unif_set ({sd} : Set Sd) 1 (by simp)
    refine le_trans ?_ (add_le_add le_rfl one)
    rw [mean_map, ← mean_const (lazyT μ (call (Sum.inl (s, k))) r.2) (ind _), ← mean_add]
    refine mean_mono _ fun a _ => (ind_mono ?_).trans (ind_or_le _ _)
    rintro ⟨i, hi⟩
    by_cases e : i = k
    · subst e; exact .inr (by simpa using hi)
    · exact .inl ⟨i, by simpa [update_of_ne e] using hi⟩
end

/-- Each drawn secret has its cell. -/
def Celled (B : Box Sd Y) (T : Tab (Bot Sd Y)) : Prop := ∀ s i sd, T (.inl (s, i)) = some sd → B.cells (s, sd) ≠ none
variable [Fintype Sd] [Nonempty Sd] (ν : (s : St) → PMF (Y s)) (m : ℕ)
theorem hit_le {B : Box Sd Y} {T : Tab (Bot Sd Y)} (h : Celled B T) (p : St × Sd) :
    lazy (botLaw ν) (hit m B p) T true ≤ m / Fintype.card Sd := by
  unfold hit
  split_ifs with e
  · rw [lazy_map, lazy_eq_map, PMF.map_comp, map_true]
    simpa using scan_meets (μ := botLaw ν) p.1 (fun _ => rfl) p.2 m T fun i hi => h _ i _ hi e
  · simp [lazy_pure]
theorem celled_step (c : Hide.Call (Msg St) (St × Sd)) {B : Box Sd Y} {T : Tab (Bot Sd Y)} (h : Celled B T) :
    ∀ r : (c.Reply (Msg.Reply Sd Y) (Ans Sd Y) × Box Sd Y) × Tab (Bot Sd Y),
      r ∈ (lazyT (botLaw ν) ((host ν m).answer false c B) T).support → Celled r.1.2 r.2 := by
  have reads (p : St × Sd) : ∀ r ∈ (lazyT (botLaw ν) (read m false B p) T).support, Celled B r.2 := by
    intro r hr
    unfold read at hr
    cases e : B.cells p with
    | some v => rw [e] at hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact h
    | none =>
      rw [e] at hr
      exact fun s i sd hs => h s i sd ((call_other (z := Sum.inr (p.1, Sum.inl p.2)) hr (by simp)).symm.trans hs)
  intro r hr
  rcases c with (⟨s, n⟩ | n) | p | p
  · replace hr : r ∈ (lazyT (botLaw ν) (send m (.close s n) B) T).support := hr
    simp only [send] at hr
    split_ifs at hr
    · simp only [lazyT_bind, lazyT_sample, lazyT_pure, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
        PMF.mem_support_pure_iff] at hr
      obtain ⟨_, ⟨a, -, rfl⟩, b, hb, rfl⟩ := hr
      exact fun s' i sd hs => h s' i sd ((call_other hb (by simp)).symm.trans hs)
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact h
  · replace hr : r ∈ (lazyT (botLaw ν) (send m (.reveal n) B) T).support := hr
    simp only [send] at hr
    rcases e : B.made n with _ | ⟨s, x, v⟩
    · rw [e] at hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact h
    · simp only [e, Option.elim, lazyT_bind, lazyT_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
      obtain ⟨b, hb, rfl⟩ := hr
      intro s' i sd hs
      show update B.cells (s, b.1) (some v) (s', sd) ≠ none
      by_cases e' : (s', sd) = (s, b.1)
      · cases e'; simp
      rw [update_of_ne e']
      refine h s' i sd ?_
      by_cases e'' : (s', i) = (s, n)
      · cases e''
        rcases call_support hb with ⟨-, h2⟩ | ⟨-, h2⟩
        · rwa [h2] at hs
        · rw [h2] at hs; simp only [update_self, Option.some.injEq] at hs; exact absurd (by rw [hs]) e'
      · exact (call_other hb fun x => e'' (Sum.inl.inj x)).symm.trans hs
  all_goals
    replace hr : r ∈ (lazyT (botLaw ν) ((·, B) <$> read m false B p) T).support := hr
    rw [lazyT_map, PMF.mem_support_map_iff] at hr
    obtain ⟨a, ha, rfl⟩ := hr
    exact reads p a ha
theorem named_le (P : Player Sd Y (Option (St × Sd))) : ∀ (B : Box Sd Y) (T : Tab (Bot Sd Y)), Celled B T →
    lval (botLaw ν) ((host ν m).answer false)
      (fun o B T => lazy (botLaw ν) (o.elim (pure false) (hit m B)) T true) P B T ≤ m / Fintype.card Sd := by
  induction P with
  | ret o =>
    intro B T h
    refine (lval_ret ..).le.trans ?_
    cases o with
    | none => simp [lazy_pure]
    | some p => exact hit_le ν m h p
  | draw p k ih => intro B T h; exact (lval_draw ..).le.trans (mean_le _ fun b _ => ih b B T h)
  | ask c k ih => intro B T h; exact (lval_ask ..).le.trans (mean_le _ fun r hr => ih _ _ _ (celled_step ν m c h r hr))
theorem secret : Secret := fun St Sd Y _ _ ν m P => by
  have h := named_le ν m P Box.empty (fun _ => none) fun _ _ _ e => by cases e
  have c : (Fintype.card Sd : ℝ≥0∞) ≠ 0 := by simp
  refine (ENNReal.toReal_mono (ENNReal.div_ne_top (by simp) c) ((lazy_run _ _ P _ _ _ true).le.trans h)).trans ?_
  simp [ENNReal.toReal_div]
end Flurry.Box
