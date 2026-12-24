import LateApproval.Proof.Plan
import MoulinTables.Proof.Early.Defs

/-! # The worth of a run, with the log inside the state -/
noncomputable section
namespace LateApproval.Hide
open Common Common.KeyOnly Finset Function Classical MoulinTables
open scoped ENNReal

section Worth
variable {Q Q' S T L α : Type} {R : Q → Type} {R' : Q' → Type}
/-- The mean of `φ` at the end of a run that is not lost. A call outside `ok` loses. -/
def worth (ok : Q → S → Prop) (h : (x : Q) → S → PMF (R x × Option S)) (φ : α → S → ℝ≥0∞) : Prog Q R α → S → ℝ≥0∞
  | .ret a, s => φ a s
  | .draw d k, s => mean d fun b => worth ok h φ (k b) s
  | .ask x k, s => if ok x s then mean (h x s) fun r => r.2.elim 0 (worth ok h φ (k r.1)) else 0
variable {ok : Q → S → Prop} {h : (x : Q) → S → PMF (R x × Option S)}
theorem mean_guarded (no) (φ : α → S → ℝ≥0∞) (D : Prog Q R α) (s : Option S) :
    mean (lawWith (guarded ok no h) D s) (fun r => r.2.elim 0 (φ r.1)) = s.elim 0 (worth ok h φ D) := by
  induction D generalizing s with
  | ret a => cases s <;> simp [lawWith, worth]
  | draw d k ih => simp only [lawWith, mean_bind, ih]; cases s <;> simp [worth]
  | ask x k ih =>
    simp only [lawWith, mean_bind, ih]
    rcases s with _ | s
    · simp [guarded]
    · simp only [guarded, worth, Option.elim_some]
      split_ifs <;> simp
/-- The host `h` behind a map of calls and replies, which keeps the log of its own calls. -/
def noted (up : Q → Q') (dn : (x : Q) → R' (up x) → R x) (note : (x : Q') → R' x → L → L) (h : (x : Q') → S → PMF (R' x × Option S))
    (x : Q) (u : S × L) : PMF (R x × Option (S × L)) :=
  (h (up x) u.1).map fun r => (dn x r.1, r.2.map (·, note (up x) r.1 u.2))
theorem mean_logged (up : Q → Q') (dn : (x : Q) → R' (up x) → R x) (note : (x : Q') → R' x → L → L) (ok : Q' → S → Prop) (no)
    (h : (x : Q') → S → PMF (R' x × Option S)) (φ : α → S × L → ℝ≥0∞) (D : Prog Q R α) (s : Option S) (l : L) :
    mean (lawWith (guarded ok no h) (logged note (D.via fun x => dn x <$> call (up x)) l) s) (fun r => r.2.elim 0 fun t => φ r.1.1 (t, r.1.2)) =
      s.elim 0 fun s => worth (fun x u => ok (up x) u.1) (noted up dn note h) φ D (s, l) := by
  induction D generalizing s l with
  | ret a => cases s <;> simp [logged, Prog.via, Prog.serve, lawWith, worth]
  | draw d k ih =>
    refine (mean_bind d _ _).trans ((mean_congr _ fun b _ => ih b s l).trans ?_)
    cases s <;> simp [worth]
  | ask x k ih =>
    refine (mean_bind (guarded ok no h (up x) s) _ _).trans ((mean_congr _ fun r _ => ih (dn x r.1) r.2 (note _ r.1 l)).trans ?_)
    rcases s with _ | s
    · simp [guarded]
    · simp only [guarded, worth, Option.elim_some, noted]
      split_ifs
      · rw [Common.mean_map]
        exact mean_congr _ fun r _ => by obtain ⟨r, _ | t⟩ := r <;> rfl
      · simp
theorem via_same (D : Prog Q R α) : (D.via fun x => id <$> call (R := R) x) = D := by
  induction D with
  | ret a => rfl
  | draw d k ih => simp only [Prog.via, ih]
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun r => ih r)
theorem worth_le_one {φ : α → S → ℝ≥0∞} (one : ∀ a s, φ a s ≤ 1) (D : Prog Q R α) (s : S) : worth ok h φ D s ≤ 1 := by
  induction D generalizing s with
  | ret a => exact one a s
  | draw d k ih => exact mean_le_one _ fun b => ih b s
  | ask x k ih =>
    simp only [worth]
    split_ifs
    · exact mean_le_one _ fun r => by obtain ⟨r, _ | t⟩ := r; exacts [zero_le, ih r t]
    · exact zero_le
/-- A bound on the values at the end holds for the whole run. -/
theorem worth_split {φ φ₁ φ₂ : α → S → ℝ≥0∞} (c : ℝ≥0∞) (le : ∀ a s, c * φ a s ≤ φ₁ a s + c * φ₂ a s) (D : Prog Q R α) (s : S) :
    c * worth ok h φ D s ≤ worth ok h φ₁ D s + c * worth ok h φ₂ D s := by
  induction D generalizing s with
  | ret a => exact le a s
  | draw d k ih =>
    simp only [worth, ← mean_mul, ← mean_add]
    exact mean_mono _ fun b _ => ih b s
  | ask x k ih =>
    simp only [worth]
    split_ifs
    · simp only [← mean_mul, ← mean_add]
      exact mean_mono _ fun r _ => by obtain ⟨r, _ | t⟩ := r; exacts [by simp, ih r t]
    · simp
/-- A potential that no answer raises in the mean bounds the worth. -/
theorem worth_le {φ : α → S → ℝ≥0∞} (Inv : S → Prop) (Ψ : S → ℝ≥0∞) (last : ∀ a s, Inv s → φ a s ≤ Ψ s)
    (keeps : ∀ x s, Inv s → ok x s → ∀ r ∈ (h x s).support, ∀ t ∈ r.2, Inv t)
    (step : ∀ x s, Inv s → ok x s → mean (h x s) (fun r => r.2.elim 0 Ψ) ≤ Ψ s) (D : Prog Q R α) : ∀ s, Inv s → worth ok h φ D s ≤ Ψ s := by
  induction D with
  | ret a => exact last a
  | draw d k ih => exact fun s i => mean_le _ fun b _ => ih b s i
  | ask x k ih =>
    intro s i
    simp only [worth]
    split_ifs with y
    · refine le_trans (mean_mono _ fun r hr => ?_) (step x s i y)
      obtain ⟨r, _ | t⟩ := r
      exacts [le_rfl, ih r t (keeps x s i y _ hr t rfl)]
    · exact zero_le
/-- A state of the first host stands for a distribution of states of the second. -/
theorem couple {ok' : Q → T → Prop} {h' : (x : Q) → T → PMF (R x × Option T)} {φ : α → S → ℝ≥0∞} {ψ : α → T → ℝ≥0∞}
    (Fits : S → PMF T → Prop) (last : ∀ a s μ, Fits s μ → φ a s ≤ mean μ (ψ a)) (allow : ∀ x s μ, Fits s μ → ok x s → ∀ t ∈ μ.support, ok' x t)
    (step : ∀ x s μ, Fits s μ → ok x s → ∀ (g : R x → S → ℝ≥0∞) (G : R x → T → ℝ≥0∞), (∀ r s' μ', Fits s' μ' → g r s' ≤ mean μ' (G r)) →
      mean (h x s) (fun r => r.2.elim 0 (g r.1)) ≤ mean μ fun t => mean (h' x t) fun r => r.2.elim 0 (G r.1)) (D : Prog Q R α) :
    ∀ s μ, Fits s μ → worth ok h φ D s ≤ mean μ (worth ok' h' ψ D) := by
  induction D with
  | ret a => exact last a
  | draw d k ih =>
    intro s μ f
    show mean d _ ≤ mean μ fun t => mean d fun b => worth ok' h' ψ (k b) t
    rw [mean_comm]
    exact mean_mono _ fun b _ => ih b s μ f
  | ask x k ih =>
    intro s μ f
    simp only [worth]
    split_ifs with y
    · exact (step x s μ f y _ _ fun r s' μ' f' => ih r s' μ' f').trans (mean_mono _ fun t ht => (if_pos (allow x s μ f y t ht)).ge)
    · exact zero_le
end Worth

variable {F : Form} {p : Profile} (N : Counts) (ball : Seed → Out) (k : Public)
/-- The late game with the log of a caller that sees no flag. -/
abbrev left (test : Test F) : (x : Use F p) → Seen F p × Log → PMF (x.Shown × Option (Seen F p × Log)) :=
  noted id (fun _ => id) (Log.note fun _ => false) (lateAnswer ball k test)
/-- The late game with bits, behind the map that hides them. -/
abbrev right (test : Test (flagged F)) : (x : Use F p) → Seen (flagged F) p × Log → PMF (x.Shown × Option (Seen (flagged F) p × Log)) :=
  noted up (fun x r => (down x r.1, r.2)) (Log.note Prod.snd) (lateAnswer ball k test)
/-- The event of `unreleased`. -/
def Free (a : Prop × Bytes × High) (L : Log) : Prop := a.1 ∧ a.2.1 ∉ L.released
/-- The event of `unflagged`. -/
def Clear (a : Prop × Bytes × High) (L : Log) : Prop := a.1 ∧ ∀ y ∈ L.points, y.2.1 = a.2.1 → a.2.2 ∈ y.2.2 → L.may y.1 = false
theorem ind_kept {S : Type} (E : Prop) (s : Option S) : ind (E ∧ s ≠ none) = s.elim 0 fun _ => ind E := by cases s <;> simp
theorem odds_left (test : Test F) (D : Namer F p) : (kept (late N ball k test) {}).odds (unreleased D) =
    (worth (fun x u => u.1.Allows N x) (left ball k test) (fun a u => ind (Free a u.2)) D ({}, {})).toReal := by
  have e := mean_logged id (fun _ => id) (Log.note fun _ => false) (fun x (s : Seen F p) => s.Allows N x) (fun x => (x.refuse, []))
    (lateAnswer ball k test) (fun a u => ind (Free a u.2)) D (some {}) {}
  rw [show (D.via fun x => (fun _ => id) x <$> call (R := Use.Shown) (id x)) = D from via_same D] at e
  rw [Run.odds, ← mean_ind, unreleased, mean_lawWith_map]
  simp only [ind_kept]
  exact congrArg _ e
theorem odds_right (test : Test (flagged F)) (D : Namer F p) : (kept (late N ball k test) {}).odds (unflagged D) =
    (worth (fun x u => u.1.Allows N (up x)) (right ball k test) (fun a u => ind (Clear a u.2)) D ({}, {})).toReal := by
  have e := mean_logged up (fun x r => (down x r.1, r.2)) (Log.note Prod.snd) (fun x (s : Seen (flagged F) p) => s.Allows N x) (fun x => (x.refuse, []))
    (lateAnswer ball k test) (fun a u => ind (Clear a u.2)) D (some {}) {}
  rw [Run.odds, ← mean_ind, unflagged, mean_lawWith_map]
  simp only [ind_kept]
  exact congrArg _ e

end LateApproval.Hide
