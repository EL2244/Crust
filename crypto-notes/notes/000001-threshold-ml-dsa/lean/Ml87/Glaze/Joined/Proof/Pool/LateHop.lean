import Ml87.Glaze.Centred.Game.Proof.Pool.LateHop
import Ml87.Glaze.Joined.Proof.Pool.LateDefs
import Ml87.Glaze.Joined.Proof.Pool.LateCount
-- A copy of `Glaze.Joined.Proof.Pool.LateHop` at the constants of ML-DSA-87.
/-! # The hop to late secrets -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid.Lazy
open Common hiding Vec
open Common.Threshold Function Classical
open Glaze.Game.Hybrid (Paid Ends odds)
open Glaze.Game.Hybrid.Late (mean_redraw ro_new mean_eq_B32)
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α : Type}

/-- A secret for each name. -/
abbrev Draws (Γ : Setting) := Name Γ → B32
@[irreducible] def allSecrets : PMF (Draws Γ) := Common.unif _
theorem secrets_redraw (h : Name Γ) (φ : Draws Γ → ℝ≥0∞) :
    mean allSecrets φ = mean (Common.unif B32) fun a => mean allSecrets fun K => φ (update K h a) := by
  unfold allSecrets; convert mean_redraw h φ
def filled (T : Name Γ → Option B32) (K : Draws Γ) : Name Γ → Option B32 := fun h => some ((T h).getD (K h))
theorem filled_update {T : Name Γ → Option B32} {h : Name Γ} (e : T h = none) (K : Draws Γ) (a : B32) :
    filled T (update K h a) = filled (update T h (some a)) K := by
  funext g; by_cases c : g = h
  · subst c; simp [filled, e]
  · simp [filled, c]
theorem ro_filled (T : Name Γ → Option B32) (K : Draws Γ) (h : Name Γ) :
    ro (V := fun _ => B32) (fun _ => Common.unif B32) h (filled T K) = .pure ((T h).getD (K h), filled T K) := ro_some _ rfl
theorem mean_names (T : Name Γ → Option B32) (h : Name Γ) (H : B32 → (Name Γ → Option B32) → ℝ≥0∞) :
    mean (ro (V := fun _ => B32) (fun _ => Common.unif B32) h T) (fun a => mean allSecrets fun K => H a.1 (filled a.2 K)) =
      mean allSecrets fun K => H ((T h).getD (K h)) (filled T K) := by
  rcases e : T h with _ | a
  · rw [ro_new _ e, mean_map, secrets_redraw h (fun K => H ((none : Option B32).getD (K h)) (filled T K))]
    simp only [filled_update e, update_self, Option.getD_none]
  · rw [ro_some _ e, mean_pure]; rfl
def fill (s : SecSt Γ) (K : Draws Γ) : SecSt Γ := { s with names := filled s.names K }
theorem eager_step (x : SecOp Γ) (s : SecSt Γ) (G : x.Ans × SecSt Γ → ℝ≥0∞) :
    mean (plainHost x s) (fun r => mean allSecrets fun K => G (r.1, fill r.2 K)) =
      mean allSecrets fun K => mean (plainHost x (fill s K)) G := by
  cases x with
  | ask z => simp only [plainHost, mean_map]; exact mean_comm ..
  | make h =>
    simp only [plainHost, mean_map, mean_bind, fill, ro_filled, mean_pure]
    rw [← mean_names s.names h fun a T => mean (ro (V := fun _ => Dig) (fun _ => Common.unif Dig) (h, a) s.table) fun r =>
      G (r.1, { s with names := T, table := r.2, made := update s.made h (some r.1) })]
    exact mean_congr _ fun a _ => mean_comm ..
  | «show» h =>
    simp only [plainHost, secHost, mean_map, fill, ro_filled, mean_pure]
    exact mean_names s.names h fun a T =>
      G (a, { s with names := T, seen := (s.made h).elim s.seen fun m => update s.seen (h, a) (some m) })
  | seen => simp only [plainHost, secHost, mean_pure]; rfl
  | accept => simp only [plainHost, mean_pure]
variable (F : α → ℝ≥0∞)
/-- All secrets may be drawn at the start. -/
theorem eager (p : Prog (SecOp Γ) SecOp.Ans α) (s : SecSt Γ) :
    mean (lawWith plainHost p s) (fun r => F r.1) = mean allSecrets fun K => mean (lawWith plainHost p (fill s K)) fun r => F r.1 := by
  induction p generalizing s with
  | ret a => simp only [lawWith, mean_pure]; exact (mean_const _ _).symm
  | draw l k ih => simp only [lawWith, mean_bind]; rw [mean_comm]; exact mean_congr _ fun b _ => ih b s
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    rw [← eager_step x s fun r => mean (lawWith plainHost (k r.1) r.2) fun r => F r.1]
    exact mean_congr _ fun r _ => ih r.1 r.2

/-- The table with the commitments of the secrets that are not drawn yet. -/
def overlay (t : SecSt Γ) (K : Draws Γ) (z : Point Γ) : Option Dig :=
  if t.names z.1 = none ∧ z.2 = K z.1 ∧ t.made z.1 ≠ none then t.made z.1 else t.table z
/-- The state with early secrets that a late state stands for. -/
def ahead (t : SecSt Γ) (K : Draws Γ) : SecSt Γ := { t with names := filled t.names K, table := overlay t K }
/-- A secret was asked before it was drawn. -/
def Guessed (t : SecSt Γ) (K : Draws Γ) : Prop := ∃ h, t.names h = none ∧ t.table (h, K h) ≠ none
/-- The mean of a test over the secrets that were not guessed. -/
def unguessed (t : SecSt Γ) (H : SecSt Γ → ℝ≥0∞) : ℝ≥0∞ := mean allSecrets fun K => ind (¬ Guessed t K) * H (ahead t K)
theorem ahead_named {t : SecSt Γ} {h : Name Γ} (e : t.names h = none) (K : Draws Γ) (a : B32) :
    ahead t (update K h a) = ahead (named t h a) K := by
  simp only [ahead, named, filled_update e, SecSt.mk.injEq, true_and, and_true]
  funext ⟨g, b⟩
  by_cases c : g = h
  · subst c
    rcases m : t.made g with _ | v
    · simp [overlay, m]
    · by_cases d : b = a
      · subst d; simp [overlay, m, e]
      · have : ((g, b) : Point Γ) ≠ (g, a) := by rintro ⟨⟩; exact d rfl
        simp [overlay, m, e, d, update_of_ne this]
  · rcases m : t.made h with _ | v <;> simp [overlay, c]
theorem draw_step (t : SecSt Γ) (h : Name Γ) (H : SecSt Γ → ℝ≥0∞) : unguessed t H ≤ mean (draw t h) fun t' => unguessed t' H := by
  unfold draw; split_ifs with e
  · rw [mean_map, unguessed, secrets_redraw h]
    refine mean_mono _ fun a _ => mean_mono _ fun K _ => ?_
    rw [ahead_named e]; gcongr
    refine ind_mono fun n ⟨g, b₁, b₂⟩ => n ⟨g, ?_⟩
    have c : g ≠ h := by rintro rfl; simp [named] at b₁
    have : ((g, K g) : Point Γ) ≠ (h, a) := fun d => c (congrArg Prod.fst d)
    rcases m : t.made h with _ | v <;> simpa [named, c, m, update_of_ne this] using And.intro b₁ b₂
  · rw [mean_pure]
theorem draw_names {t t' : SecSt Γ} {h : Name Γ} (m : t' ∈ (draw t h).support) : ∃ a, t'.names h = some a := by
  unfold draw at m; split_ifs at m with e
  · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact ⟨a, by simp [named]⟩
  · rw [(PMF.mem_support_pure_iff ..).1 m]; exact Option.ne_none_iff_exists'.1 e
/-- A read of the table away from the secrets that are not drawn yet. -/
theorem table_step (t : SecSt Γ) (K : Draws Γ) {z : Point Γ} (far : ¬ (t.names z.1 = none ∧ z.2 = K z.1))
    (H : Dig × (Point Γ → Option Dig) → ℝ≥0∞) :
    ind (¬ Guessed t K) * mean (ro (V := fun _ => Dig) (fun _ => Common.unif Dig) z (overlay t K)) H ≤
      mean (ro (V := fun _ => Dig) (fun _ => Common.unif Dig) z t.table) fun r =>
        ind (¬ Guessed { t with table := r.2 } K) * H (r.1, overlay { t with table := r.2 } K) := by
  have o : overlay t K z = t.table z := if_neg fun c => far ⟨c.1, c.2.1⟩
  rcases e : t.table z with _ | v
  · rw [ro_new _ e, ro_new _ (o.trans e), mean_map, mean_map, ← mean_mul]
    refine mean_mono _ fun v _ => mul_le_mul' (ind_mono fun n ⟨g, b₁, b₂⟩ => n ⟨g, b₁, ?_⟩) (le_of_eq ?_)
    · have : ((g, K g) : Point Γ) ≠ z := by rintro rfl; exact far ⟨b₁, rfl⟩
      simpa [update_of_ne this] using b₂
    · congr 2; funext y; by_cases c : y = z
      · subst c; rw [update_self, overlay, if_neg fun c => far ⟨c.1, c.2.1⟩]; simp
      · simp [overlay, update_of_ne c]
  · rw [ro_some _ e, ro_some _ (o.trans e), mean_pure, mean_pure]
theorem late_step (x : SecOp Γ) (t : SecSt Γ) {G : x.Ans × SecSt Γ → ℝ≥0∞} (one : ∀ r, G r ≤ 1) :
    unguessed t (fun s => mean (plainHost x s) G) ≤
      mean (lateHost x t) (fun r => unguessed r.2 fun s => G (r.1, s)) + touches x * (2 ^ 256)⁻¹ := by
  cases x with
  | ask z =>
    simp only [late_ask, plainHost, mean_map, unguessed, touches, Nat.cast_one, one_mul]
    rw [mean_comm]
    refine (mean_le_add_bad _ (B := fun K => K z.1 = z.2) (fun K => mul_le_one' (ind_le_one _) (mean_le_one _ fun _ => one _))
      fun K _ n => table_step t K (fun c => n c.2.symm) fun r =>
        G (r.1, { ahead t K with table := r.2, seen := update t.seen z (some r.1) })).trans (add_le_add_right (le_of_eq ?_) _)
    rw [secrets_redraw z.1]; simp only [update_self, mean_const, mean_eq_B32]
  | make h =>
    refine le_trans ?_ le_self_add
    by_cases c : t.names h = none ∧ t.made h = none
    · simp only [late_make c.1 c.2, plainHost, mean_map, mean_bind, unguessed, ahead, ro_filled, mean_pure, c.1, Option.getD_none]
      rw [mean_comm]
      refine mean_mono _ fun K _ => ?_
      by_cases g : Guessed t K
      · simp [ind_neg (not_not.2 g)]
      have e : overlay t K (h, K h) = none := by
        rw [overlay, if_neg (by simp [c.2])]; by_contra n; exact g ⟨h, c.1, n⟩
      rw [ro_new _ e, mean_map, ← mean_mul]
      refine mean_mono _ fun v _ => mul_le_mul' le_rfl (le_of_eq ?_)
      congr 3; funext ⟨g, b⟩
      by_cases d : g = h
      · subst d
        by_cases d : b = K g
        · subst d; simp [overlay, c.1]
        · have : ((g, b) : Point Γ) ≠ (g, K g) := fun n => d (congrArg Prod.snd n)
          simp [overlay, c.1, c.2, d, update_of_ne this]
      · simp [overlay, d]
    · rw [lateHost, if_neg c, mean_bind]
      refine (draw_step t h _).trans (mean_mono _ fun t' m => ?_)
      obtain ⟨a, e⟩ := draw_names m
      simp only [plainHost, mean_map, mean_bind, unguessed, ahead, ro_filled, mean_pure, e, Option.getD_some, ro_some _ e]
      rw [mean_comm]
      refine mean_mono _ fun K _ => (table_step t' K (z := (h, a)) (by simp [e]) _).trans (mean_mono _ fun r _ => mul_le_mul' le_rfl (le_of_eq ?_))
      congr 3; funext ⟨g, b⟩
      by_cases d : g = h
      · subst d; simp [overlay, e]
      · simp [overlay, d]
  | «show» h =>
    refine le_trans ?_ le_self_add
    rw [lateHost, mean_bind]
    refine (draw_step t h _).trans (mean_mono _ fun t' m => ?_)
    obtain ⟨a, e⟩ := draw_names m
    simp only [plainHost, secHost, mean_map, unguessed, ahead, ro_filled, mean_pure, e, Option.getD_some, ro_some _ e]
    rfl
  | seen => simp only [late_seen, plainHost, secHost, mean_pure]; exact le_self_add
  | accept => simp only [lateHost, plainHost, mean_pure]; exact le_self_add
variable {F}
theorem late_ahead (one : ∀ r, F r ≤ 1) {p : Prog (SecOp Γ) SecOp.Ans α} {n : ℕ} (paid : Paid touches p n) (t : SecSt Γ) :
    unguessed t (fun s => mean (lawWith plainHost p s) fun r => F r.1) ≤
      mean (lawWith lateHost p t) (fun r => F r.1) + n * (2 ^ 256)⁻¹ := by
  induction p generalizing t n with
  | ret a =>
    simp only [lawWith, mean_pure]
    exact le_trans (mean_le _ fun K _ => mul_le_of_le_one_left' (ind_le_one _)) le_self_add
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    rw [← mean_add_const]
    refine le_trans (le_of_eq ?_) (mean_mono _ fun b hb => ih b (paid b hb) t)
    unfold unguessed; rw [mean_comm]
    exact mean_congr _ fun K _ => (mean_mul ..).symm
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    refine (late_step x t fun r => mean_le_one _ fun _ => one _).trans ?_
    refine (add_le_add_left (mean_mono _ fun r _ => ih r.1 (paid.2 r.1) r.2) _).trans ?_
    rw [mean_add_const, add_assoc, ← add_mul, ← Nat.cast_add, Nat.sub_add_cancel paid.1]
theorem late_alone (one : ∀ r, F r ≤ 1) {p : Prog (SecOp Γ) SecOp.Ans α} {n : ℕ} (paid : Paid touches p n) :
    mean (lawWith secHost p {}) (fun r => F r.1) ≤ mean (lawWith lateHost p {}) (fun r => F r.1) + n * (2 ^ 256)⁻¹ := by
  refine le_trans (le_of_eq ?_) (late_ahead one paid {})
  rw [mean_plain, eager]
  refine mean_congr _ fun K _ => ?_
  rw [ind_pos (by simp [Guessed]), one_mul]
  congr 2
  simp only [fill, ahead, SecSt.mk.injEq, true_and, and_true]
  funext z; simp [overlay]
/-- **Late secrets.** A test of the tosses alone gains at most `m / 2 ^ 256` from early secrets. -/
theorem late_odds (ν : PMF (Option Trial)) (C : Finset (Party Γ.ρ)) (N : Γ.ρ.N ≤ 25) (Qa : ℕ) (priv set split : Bool) {D : Prog (Mid Γ) Mid.Ans α} {m : ℕ}
    (paid : Paid cost D m) (E : TossSt Γ → Prop) :
    odds (run ν C Qa priv set split D) (fun e => E e.2.2.2) ≤ odds (lateRun ν C Qa priv set split D) (fun e => E e.2.2.2) + m / 2 ^ 256 := by
  have : mean (run ν C Qa priv set split D) (fun e => ind (E e.2.2.2)) ≤
      mean (lateRun ν C Qa priv set split D) (fun e => ind (E e.2.2.2)) + m / 2 ^ 256 := by
    rw [run, lateRun, mean_bind, mean_bind, ← mean_add_const]
    refine mean_mono _ fun K _ => ?_
    rw [mean_apart C priv set (h := secHost) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl),
      mean_apart C priv set (h := lateHost) (B := lateBase C priv set) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl), div_eq_mul_inv]
    exact late_alone (F := fun r => ind (E r.2.2)) (fun _ => ind_le_one _) (paid_layers ν C N Qa priv set split paid _)
  simpa [Game.Hybrid.odds] using toReal_le_add (mean_ind_ne_top _ _) (ENNReal.div_ne_top (by simp) (by simp)) this

end Glaze.Game.Joined.Hybrid.Lazy
