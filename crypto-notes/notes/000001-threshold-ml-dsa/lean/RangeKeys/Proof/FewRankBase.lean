import RangeKeys.Statement.Few
import RangeKeys.Proof.GuessBase
/-! # A guess of the rank of a session in place of its name

A host that depends on a target `τ` only at calls that touch `τ`. Summed over all targets, runs that win only once their target is
touched win no more often than runs that take as target the session of rank `j` in the order of first touches, summed over the
ranks that occur. -/
noncomputable section
namespace RangeKeys.Lists
open Common Common.Hop ShortLived Classical Finset Function
open scoped ENNReal

section Generic
variable {Q K σ α : Type} {R : Q → Type} (touch : Q → Option K)
/-- The order of first touches, after the call `x`. -/
def grow (o : List K) (x : Q) : List K := match touch x with
  | some κ => if κ ∈ o then o else o ++ [κ]
  | none => o
/-- On every path, at most `u` sessions are touched, counting those of `o`. -/
def RankWithin (u : ℕ) : List K → Prog Q R α → Prop
  | _, .ret _ => True
  | o, .draw _ k => ∀ b, RankWithin u o (k b)
  | o, .ask x k => (grow touch o x).length ≤ u ∧ ∀ r, RankWithin u (grow touch o x) (k r)
variable (H : Option K → (x : Q) → σ → PMF (R x × σ))
/-- The host whose target is the session of rank `j`. -/
def rankHost (j : ℕ) (x : Q) (u : List K × σ) : PMF (R x × List K × σ) :=
  (H (grow touch u.1 x)[j]? x u.2).map fun r => (r.1, grow touch u.1 x, r.2)
variable {touch H} (fin : α → σ → ℝ≥0∞)
theorem lw_ret (h : (x : Q) → σ → PMF (R x × σ)) (a : α) (s : σ) : lawWith h (.ret a) s = .pure (a, s) := rfl
theorem lw_draw (h : (x : Q) → σ → PMF (R x × σ)) {β : Type} (l : PMF β) (k : β → Prog Q R α) (s : σ) :
    lawWith h (.draw l k) s = l.bind fun b => lawWith h (k b) s := rfl
theorem lw_ask (h : (x : Q) → σ → PMF (R x × σ)) (x : Q) (k : R x → Prog Q R α) (s : σ) :
    lawWith h (.ask x k) s = (h x s).bind fun r => lawWith h (k r.1) r.2 := rfl
def val (τ : Option K) (p : Prog Q R α) (s : σ) : ℝ≥0∞ := mean (lawWith (H τ) p s) fun r => fin r.1 r.2
def valRank (j : ℕ) (p : Prog Q R α) (u : List K × σ) : ℝ≥0∞ := mean (lawWith (rankHost touch H j) p u) fun r => fin r.1 r.2.2
theorem grow_get {o : List K} {j : ℕ} {τ : K} (h : o[j]? = some τ) (x : Q) : (grow touch o x)[j]? = some τ := by
  unfold grow; split
  · split
    · exact h
    · have : j < o.length := by by_contra c; rw [List.getElem?_eq_none (by omega)] at h; cases h
      rw [List.getElem?_append_left this]; exact h
  · exact h
theorem val_fixed {o : List K} {j : ℕ} {τ : K} (h : o[j]? = some τ) (p : Prog Q R α) (s : σ) :
    valRank (touch := touch) (H := H) fin j p (o, s) = val (H := H) fin (some τ) p s := by
  induction p generalizing o s with
  | ret a => simp only [valRank, val, lw_ret, mean_pure]
  | draw l k ih =>
    simp only [valRank, val, lw_draw, mean_bind] at ih ⊢
    exact congrArg _ (funext fun b => ih b h s)
  | ask x k ih =>
    simp only [valRank, val, lw_ask, mean_bind] at ih ⊢
    simp only [rankHost, grow_get h x, mean_map]
    exact congrArg _ (funext fun r => ih r.1 (grow_get h x) r.2)
variable [Fintype K] [DecidableEq K]
/-- The sum over targets not yet touched is at most the sum over the ranks not yet given. -/
theorem sum_le (off : ∀ τ x s, (∀ κ, touch x = some κ → τ ≠ some κ) → H τ x s = H none x s)
    (Z : σ → Prop) (keep : ∀ x s, Z s → ∀ r ∈ (H none x s).support, Z r.2) (zero : ∀ a s, Z s → fin a s = 0) (u : ℕ) :
    ∀ (p : Prog Q R α) (o : List K) (s : σ), Z s → RankWithin touch u o p →
      ∑ τ ∈ univ.filter (· ∉ o), val (H := H) fin (some τ) p s ≤
        ∑ j ∈ Ico o.length u, valRank (touch := touch) (H := H) fin j p (o, s) := by
  intro p
  induction p with
  | ret a => intro o s z _; simp [val, lw_ret, zero a s z]
  | draw l k ih =>
    intro o s z w
    simp only [val, valRank, lw_draw, mean_bind] at ih ⊢
    rw [← mean_sum, ← mean_sum]
    exact mean_mono _ fun b _ => ih b o s z (w b)
  | ask x k ih =>
    intro o s z w
    have same (τ : K) (hτ : τ ∉ o) (c : ∀ κ, touch x = some κ → κ ∈ o) : H (some τ) x s = H none x s :=
      off _ x s fun κ e h => hτ (Option.some.inj h ▸ c κ e)
    by_cases new : ∃ c, touch x = some c ∧ c ∉ o
    · obtain ⟨c, hc, hco⟩ := new
      have g : grow touch o x = o ++ [c] := by simp [grow, hc, hco]
      obtain ⟨w1, w2⟩ := w
      rw [g] at w1 w2
      have lt : o.length < u := by simp at w1; omega
      have split1 : univ.filter (· ∉ o) = insert c (univ.filter (· ∉ o ++ [c])) := by
        ext τ; by_cases e : τ = c <;> simp [e, hco]
      have split2 : Ico o.length u = insert o.length (Ico (o ++ [c]).length u) := by
        ext j; simp; omega
      rw [split1, sum_insert (by simp), split2, sum_insert (by simp)]
      refine add_le_add (le_of_eq ?_) ?_
      · have e : (o ++ [c])[o.length]? = some c := by simp
        simp only [val, valRank, lw_ask, mean_bind, rankHost, g, mean_map, e]
        exact congrArg _ (funext fun r => (val_fixed fin e _ _).symm)
      · have o2 (τ : K) (hτ : τ ∈ univ.filter (· ∉ o ++ [c])) : H (some τ) x s = H none x s :=
          off _ x s fun κ e h => by
            rw [hc] at e; obtain rfl := Option.some.inj e; obtain rfl := Option.some.inj h; simp at hτ
        have o3 (j : ℕ) (hj : j ∈ Ico (o ++ [c]).length u) : (o ++ [c])[j]? = none :=
          List.getElem?_eq_none (by simp at hj ⊢; omega)
        have l1 : ∑ τ ∈ univ.filter (· ∉ o ++ [c]), val (H := H) fin (some τ) (.ask x k) s =
            mean (H none x s) fun r => ∑ τ ∈ univ.filter (· ∉ o ++ [c]), val (H := H) fin (some τ) (k r.1) r.2 := by
          rw [mean_sum]; exact sum_congr rfl fun τ hτ => by simp only [val, lw_ask, mean_bind, o2 τ hτ]
        have l2 : ∑ j ∈ Ico (o ++ [c]).length u, valRank (touch := touch) (H := H) fin j (.ask x k) (o, s) =
            mean (H none x s) fun r => ∑ j ∈ Ico (o ++ [c]).length u, valRank (touch := touch) (H := H) fin j (k r.1) (o ++ [c], r.2) := by
          rw [mean_sum]; exact sum_congr rfl fun j hj => by simp only [valRank, lw_ask, mean_bind, rankHost, g, o3 j hj, mean_map]
        rw [l1, l2]
        exact mean_mono _ fun r hr => ih r.1 _ r.2 (keep x s z r hr) (w2 r.1)
    · push Not at new
      have c (κ : K) (e : touch x = some κ) : κ ∈ o := by_contra fun h => absurd (new κ e) (by simpa using h)
      have g : grow touch o x = o := by
        unfold grow; split
        · rename_i κ e; simp [c κ e]
        · rfl
      obtain ⟨w1, w2⟩ := w
      rw [g] at w1 w2
      have o3 (j : ℕ) (hj : j ∈ Ico o.length u) : o[j]? = none := List.getElem?_eq_none (by simp at hj; omega)
      have l1 : ∑ τ ∈ univ.filter (· ∉ o), val (H := H) fin (some τ) (.ask x k) s =
          mean (H none x s) fun r => ∑ τ ∈ univ.filter (· ∉ o), val (H := H) fin (some τ) (k r.1) r.2 := by
        rw [mean_sum]; exact sum_congr rfl fun τ hτ => by simp only [val, lw_ask, mean_bind, same τ (by simpa using hτ) c]
      have l2 : ∑ j ∈ Ico o.length u, valRank (touch := touch) (H := H) fin j (.ask x k) (o, s) =
          mean (H none x s) fun r => ∑ j ∈ Ico o.length u, valRank (touch := touch) (H := H) fin j (k r.1) (o, r.2) := by
        rw [mean_sum]; exact sum_congr rfl fun j hj => by simp only [valRank, lw_ask, mean_bind, rankHost, g, o3 j hj, mean_map]
      rw [l1, l2]
      exact mean_mono _ fun r hr => ih r.1 o r.2 (keep x s z r hr) (w2 r.1)
theorem sum_le_ranks (off : ∀ τ x s, (∀ κ, touch x = some κ → τ ≠ some κ) → H τ x s = H none x s)
    (Z : σ → Prop) (keep : ∀ x s, Z s → ∀ r ∈ (H none x s).support, Z r.2) (zero : ∀ a s, Z s → fin a s = 0) (u : ℕ)
    (p : Prog Q R α) (s : σ) (z : Z s) (w : RankWithin touch u [] p) :
    ∑ τ, val (H := H) fin (some τ) p s ≤ ∑ j ∈ range u, valRank (touch := touch) (H := H) fin j p ([], s) := by
  have := sum_le fin off Z keep zero u p [] s z w
  simpa using this
end Generic

/-! ## Hosts on reshaped states -/
theorem lawWith_shape {Q σ σ' α : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → σ' → PMF (R x × σ')}
    (e : σ → σ') (he : ∀ x s, h' x (e s) = (h x s).map fun r => (r.1, e r.2)) (p : Prog Q R α) (s : σ) :
    lawWith h' p (e s) = (lawWith h p s).map fun r => (r.1, e r.2) := by
  induction p generalizing s with
  | ret a => exact (PMF.pure_map (fun r => (r.1, e r.2)) (a, s)).symm
  | draw l k ih => exact (congrArg l.bind (funext fun b => ih b s)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    rw [lw_ask, lw_ask, he, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
end RangeKeys.Lists
