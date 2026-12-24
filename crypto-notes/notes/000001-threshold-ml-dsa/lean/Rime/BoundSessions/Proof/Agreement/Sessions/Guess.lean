import Common.Hops.Proof.Eval
import Common.Hops.Proof.HiddenLate
import Common.Hops.Proof.LawVal
import Common.OracleGames.Proof.SearchBase
import Common.Tools.Mean
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.Model.Functions
import Shared.Circuit.Base1
open Common.Hop
noncomputable section
namespace Rime.BoundSessions.Agreement.Sessions
open Classical Function Common
open scoped ENNReal
variable {Q α σ τ β O X : Type} {R : Q → Type} {VO : O → Type} {Y : X → Type}

theorem until_won {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
    (Rel : σ → τ → Prop) (Won : τ → Prop) (one : ∀ a s, fin a s ≤ 1) (won : ∀ a t, Won t → 1 ≤ fin' a t)
    (stay : ∀ x t, Won t → ∀ r ∈ (h' x t).support, Won r.2) (last : ∀ a s t, Rel s t → fin a s ≤ fin' a t)
    (step : ∀ x s t (F : R x × σ → ℝ≥0∞) (F' : R x × τ → ℝ≥0∞), Rel s t → (∀ r, F r ≤ 1) → (∀ r, Won r.2 → 1 ≤ F' r) →
      (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) → avg (h x s) F ≤ avg (h' x t) F')
    (p : Prog Q R α) : ∀ s t, Rel s t → val h fin p s ≤ val h' fin' p t := by
  have full (p : Prog Q R α) : ∀ t, Won t → 1 ≤ val h' fin' p t := by
    induction p with
    | ret a => exact fun t w => (won a t w).trans (Eq.ge (val_ret ..))
    | draw q k ih => intro t w; rw [val_draw]; exact (avg_const q 1).ge.trans (avg_le_avg fun b _ => ih b t w)
    | ask x k ih => intro t w; rw [val_ask]; exact (avg_const _ 1).ge.trans (avg_le_avg fun r hr => ih r.1 r.2 (stay x t w r hr))
  induction p with
  | ret a => intro s t r; rw [val_ret, val_ret]; exact last a s t r
  | draw q k ih => intro s t r; rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b s t r
  | ask x k ih =>
    intro s t r; rw [val_ask, val_ask]
    exact step x s t _ _ r (fun y => val_le_falls (fun _ => 1) one (fun _ _ => (avg_const ..).le) _ _) (fun y w => full _ _ w)
      fun y s' t' r' => ih y s' t' r'

abbrev Low (O X : Type) := O ⊕ X ⊕ X
abbrev Ans (VO : O → Type) (Y : X → Type) : Low O X → Type := Two VO (Two (fun _ => Key) Y)
abbrev head (x : X) : Low O X := .inr (.inl x)
def unit : ℝ≥0∞ := (Fintype.card Key : ℝ≥0∞)⁻¹
def worth (T : Tab (Ans VO Y)) (e : X × Key) : ℝ≥0∞ := (T (head e.1)).elim unit fun k => indB (decide (k = e.2))
def total (T : Tab (Ans VO Y)) (l : List (X × Key)) : ℝ≥0∞ := (l.map (worth T)).sum
variable {νO : (z : O) → PMF (VO z)} {μ : (x : X) → PMF (Y x)}
abbrev law (νO : (z : O) → PMF (VO z)) (μ : (x : X) → PMF (Y x)) : (z : Low O X) → PMF (Ans VO Y z) :=
  laws νO (laws (fun _ => unif Key) μ)
theorem hit (x : X) (t : Key) : avg (law (VO := VO) (Y := Y) νO μ (head x)) (fun k => indB (decide (k = t))) ≤ unit := by
  have := Key.avg_point (N := Key) t
  refine le_trans (le_of_eq ?_) this.le
  show avg (unif Key) _ = _
  congr 1; funext k; congr 1; exact decide_eq_decide.2 Iff.rfl
theorem worth_stays (e : X × Key) (p : Prog (Low O X) (Ans VO Y) β) :
    ∀ T, avg (lazyT (law νO μ) p T) (fun r => worth r.2 e) ≤ worth T e := by
  induction p with
  | ret a => exact fun T => (avg_pure ..).le
  | draw q k ih => exact fun T => (avg_bind ..).le.trans ((avg_le_avg fun b _ => ih b T).trans (avg_const ..).le)
  | ask z k ih =>
    intro T
    rcases h : T z with _ | v
    · rw [lazyT_ask_none _ h, avg_bind]
      refine (avg_le_avg fun v _ => ih v _).trans ?_
      by_cases c : z = head e.1
      · subst c
        simp only [worth, update_self, h, Option.elim_some, Option.elim_none]
        exact hit _ _
      · refine (avg_le_avg fun v _ => ?_).trans (avg_const _ (worth T e)).le
        unfold worth; rw [upd_ne (Ne.symm c)]
    · rw [lazyT_ask_some _ h]; exact ih v T
theorem total_stays (l : List (X × Key)) (p : Prog (Low O X) (Ans VO Y) β) (T) :
    avg (lazyT (law νO μ) p T) (fun r => total r.2 l) ≤ total T l := by
  induction l with
  | nil => simp [total, avg]
  | cons e l ih =>
    simp only [total, List.map_cons, List.sum_cons]
    exact (mean_add _ _ _).le.trans (add_le_add (worth_stays e p T) ih)
def check : List (X × Key) → Prog (Low O X) (Ans VO Y) Bool
  | [] => pure false
  | e :: l => .ask (head e.1) fun k => (fun b => decide (k = e.2) || b) <$> check l
theorem check_le (l : List (X × Key)) : ∀ T, lazy (law νO μ) (check l) T true ≤ total T l := by
  have one (x y : Bool) : indB (x || y) ≤ indB x + indB y := by cases x <;> cases y <;> simp [indB]
  have tail (l : List (X × Key)) (x : Bool) (T) : lazy (law νO μ) ((fun b => x || b) <$> check l) T true ≤
      indB x + lazy (law νO μ) (check l) T true := by
    rw [lazy_map, map_true, ← avg_true, ← avg_const (lazy _ _ T) (indB x)]
    exact (avg_le_avg fun b _ => one x b).trans (mean_add _ _ _).le
  induction l with
  | nil => intro T; simp [check, lazy_pure, total]
  | cons e l ih =>
    intro T
    simp only [total, List.map_cons, List.sum_cons, check]
    rcases h : T (head e.1) with _ | v
    · have s := total_stays (νO := νO) (μ := μ) l (call (head e.1)) T
      rw [call, lazyT_ask_none _ h, avg_bind] at s
      rw [lazy_ask_none _ h, bind_true]
      refine (avg_le_avg fun v _ => (tail l _ _).trans (add_le_add le_rfl (ih _))).trans ((mean_add _ _ _).le.trans (add_le_add ?_ ?_))
      · simp only [worth, h, Option.elim_none]; exact hit _ _
      · exact le_trans (avg_le_avg fun v _ => (avg_pure (v, _) fun r : Key × Tab (Ans VO Y) => total r.2 l).ge) s
    · rw [lazy_ask_some _ h]
      exact (tail l _ T).trans (add_le_add (by simp only [worth, h, Option.elim_some]; exact le_rfl) (ih T))
theorem check_fixed (g : (z : Low O X) → Ans VO Y z) (l : List (X × Key)) :
    fixed g (check l) = .pure (decide (∃ e ∈ l, g (head e.1) = e.2)) := by
  induction l with
  | nil => simp [check]; rfl
  | cons e l ih =>
    show fixed g (_ <$> check l) = _
    rw [fixed_map, ih, PMF.pure_map]; congr 1; simp
theorem lazy_keeps {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {c : Z → Bool} {p : Prog Z V β} (hp : Law.Calls c p 0) :
    ∀ T, ∀ r ∈ (lazyT ν p T).support, ∀ z, c z → r.2 z = T z := by
  induction p with
  | ret a => intro T r hr z _; cases (PMF.mem_support_pure_iff ..).1 hr; rfl
  | draw q k ih =>
    intro T r hr z hz
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b (hp b hb) T r hr z hz
  | ask y k ih =>
    intro T r hr z hz
    have n : z ≠ y := by rintro rfl; have := hp.1; simp [hz] at this
    have next (v) := ih v (Law.calls_mono (hp.2 v) (Nat.sub_le _ _))
    rcases h : T y with _ | v
    · rw [lazyT_ask_none _ h] at hr
      obtain ⟨v, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      exact (next v _ r hr z hz).trans (update_of_ne n ..)
    · rw [lazyT_ask_some _ h] at hr; exact next v T r hr z hz
theorem guesses {h : (x : Q) → σ → Prog (Low O X) (Ans VO Y) (R x × σ)} {o : Q → Bool} (list : σ → List (X × Key))
    (Inv : σ → Tab (Ans VO Y) → Prop)
    (step : ∀ x s T, Inv s T → (∀ r ∈ (lazyT (law νO μ) (h x s) T).support, Inv r.1.2 r.2 ∧ list r.1.2 = list s) ∨
      o x = false ∧ ∃ r s' e, h x s = pure (r, s') ∧ list s' = e :: list s ∧ T (head e.1) = none ∧ Inv s' T)
    (p : Prog Q R α) : ∀ k s T, Law.Calls (!o ·) p k → Inv s T →
      lazy (law νO μ) (p.serve h s >>= fun r => check (list r.2)) T true ≤ total T (list s) + k * unit := by
  intro k s T c i
  rw [lazy_run (l := fun _ s => check (list s))]
  induction p generalizing k s T with
  | ret a => rw [val_ret]; exact (check_le _ _).trans le_self_add
  | draw q f ih => rw [val_draw]; exact (avg_le_avg fun b hb => ih b k s T (c b hb) i).trans (avg_const ..).le
  | ask x f ih =>
    rw [val_ask, avg_map]
    rcases step x s T i with e | ⟨m, r, s', e, hx, hl, hT, i'⟩
    · refine (avg_le_avg (F' := fun r => total r.2 (list s) + k * unit) fun r hr => ?_).trans ?_
      · have := ih r.1.1 _ _ _ (c.2 _) (e r hr).1
        rw [(e r hr).2] at this
        exact this.trans (add_le_add le_rfl (by gcongr; exact Nat.sub_le _ _))
      · exact (mean_add _ _ _).le.trans (add_le_add (total_stays _ _ _) (avg_const ..).le)
    · rw [hx]
      refine (avg_pure (((r, s'), T)) _).le.trans ?_
      have c1 := c.1; have c2 := c.2 r
      simp only [m, Bool.not_false, Bool.toNat_true] at c1 c2
      refine (ih r _ s' T c2 i').trans ?_
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [hl, total, List.map_cons, List.sum_cons, worth, hT, Option.elim_none, Nat.add_sub_cancel, Nat.cast_succ, add_mul, one_mul]
      exact le_of_eq (by ring)
theorem unit_real : unit.toReal = 1 / 2 ^ 256 := by
  simp only [unit, Fintype.card_fun, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]; norm_num
end Rime.BoundSessions.Agreement.Sessions
