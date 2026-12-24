import Ml87.Glaze.Centred.Game.Proof.Pool.LateDefs
-- A copy of `Glaze.Centred.Game.Proof.Pool.LateHop` at the constants of ML-DSA-87.
/-! # Late secrets, for programs on the secrets alone -/
noncomputable section
namespace Glaze.Game.Hybrid.Late
open Common hiding Vec
open Common.Threshold Function Classical
open scoped ENNReal
variable {Γ : Setting} {α : Type}

theorem mean_redraw {ι K : Type} [Fintype ι] [DecidableEq ι] [Fintype K] [Nonempty K] (i : ι) (φ : (ι → K) → ℝ≥0∞) :
    mean (Common.unif (ι → K)) φ = mean (Common.unif K) fun k => mean (Common.unif (ι → K)) fun v => φ (update v i k) := by
  let e : K × (ι → K) ≃ K × (ι → K) := Involutive.toPerm (fun y => (y.2 i, update y.2 i y.1)) fun y => by simp
  have := mean_unif_equiv e fun y => φ y.2
  rw [mean_unif_prod, mean_unif_prod] at this
  simp only [mean_const] at this
  exact this.symm
theorem ro_new {Z : Type} {V : Z → Type} [DecidableEq Z] (ν : (z : Z) → PMF (V z)) {z : Z} {T : Tab V} (h : T z = none) :
    ro ν z T = (ν z).map fun v => (v, update T z (some v)) := by convert ro_none ν h
theorem card_B32 : (Fintype.card B32 : ℝ≥0∞) = 2 ^ 256 := by
  have : Fintype.card B32 = 256 ^ 32 := by simp [B32]
  rw [this, Nat.cast_pow, show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
theorem mean_eq_B32 (a : B32) : mean (Common.unif B32) (fun b => ind (b = a)) = (2 ^ 256)⁻¹ := by
  rw [mean_ind_eq, unif_apply, card_B32]

/-- A secret for each name. -/
abbrev Secrets (Γ : Setting) := Name Γ → B32
@[irreducible] def allSecrets : PMF (Secrets Γ) := Common.unif _
theorem secrets_redraw (h : Name Γ) (φ : Secrets Γ → ℝ≥0∞) :
    mean allSecrets φ = mean (Common.unif B32) fun a => mean allSecrets fun K => φ (update K h a) := by
  unfold allSecrets; convert mean_redraw h φ
def filled (T : Name Γ → Option B32) (K : Secrets Γ) : Name Γ → Option B32 := fun h => some ((T h).getD (K h))
theorem filled_update {T : Name Γ → Option B32} {h : Name Γ} (e : T h = none) (K : Secrets Γ) (a : B32) :
    filled T (update K h a) = filled (update T h (some a)) K := by
  funext g; by_cases c : g = h
  · subst c; simp [filled, e]
  · simp [filled, c]
theorem ro_filled (T : Name Γ → Option B32) (K : Secrets Γ) (h : Name Γ) :
    ro (V := fun _ => B32) (fun _ => Common.unif B32) h (filled T K) = .pure ((T h).getD (K h), filled T K) := ro_some _ rfl
theorem mean_names (T : Name Γ → Option B32) (h : Name Γ) (H : B32 → (Name Γ → Option B32) → ℝ≥0∞) :
    mean (ro (V := fun _ => B32) (fun _ => Common.unif B32) h T) (fun a => mean allSecrets fun K => H a.1 (filled a.2 K)) =
      mean allSecrets fun K => H ((T h).getD (K h)) (filled T K) := by
  rcases e : T h with _ | a
  · rw [ro_new _ e, mean_map, secrets_redraw h (fun K => H ((none : Option B32).getD (K h)) (filled T K))]
    simp only [filled_update e, update_self, Option.getD_none]
  · rw [ro_some _ e, mean_pure]; rfl
def _root_.Glaze.Game.Hybrid.SecSt.fill (s : SecSt Γ) (K : Secrets Γ) : SecSt Γ := { s with names := filled s.names K }
theorem eager_step (x : SecOp Γ) (s : SecSt Γ) (G : x.Ans × SecSt Γ → ℝ≥0∞) :
    mean (secHost x s) (fun r => mean allSecrets fun K => G (r.1, r.2.fill K)) =
      mean allSecrets fun K => mean (secHost x (s.fill K)) G := by
  cases x with
  | ask z => simp only [secHost, mean_map]; exact mean_comm ..
  | make h x =>
    simp only [secHost, mean_map, mean_bind, SecSt.fill, ro_filled, mean_pure]
    rw [← mean_names s.names h fun a T => mean (ro (V := fun _ => Dig) (fun _ => Common.unif Dig) (h, x, a) s.table) fun r =>
      G (r.1, { s with names := T, table := r.2, made := update s.made h (some (x, r.1)) })]
    exact mean_congr _ fun a _ => mean_comm ..
  | «show» h =>
    simp only [secHost, mean_map, SecSt.fill, ro_filled, mean_pure]
    exact mean_names s.names h fun a T =>
      G (a, { s with names := T, seen := (s.made h).elim s.seen fun m => update s.seen (h, m.1, a) (some m.2) })
  | seen => simp only [secHost, mean_pure]; rfl
/-- What a test may read of the state. -/
def _root_.Glaze.Game.Hybrid.SecSt.view (s : SecSt Γ) := (s.seen, s.made)
variable (F : α × (Point Γ → Option Dig) × (Name Γ → Option (Ext × Dig)) → ℝ≥0∞)
/-- All secrets may be drawn at the start. -/
theorem eager (p : Prog (SecOp Γ) SecOp.Ans α) (s : SecSt Γ) :
    mean (lawWith secHost p s) (fun r => F (r.1, r.2.view)) =
      mean allSecrets fun K => mean (lawWith secHost p (s.fill K)) fun r => F (r.1, r.2.view) := by
  induction p generalizing s with
  | ret a => simp only [lawWith, mean_pure]; exact (mean_const _ _).symm
  | draw l k ih => simp only [lawWith, mean_bind]; rw [mean_comm]; exact mean_congr _ fun b _ => ih b s
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    rw [← eager_step x s fun r => mean (lawWith secHost (k r.1) r.2) fun r => F (r.1, r.2.view)]
    exact mean_congr _ fun r _ => ih r.1 r.2

/-- The table with the commitments of the secrets that are not drawn yet. -/
def overlay (t : SecSt Γ) (K : Secrets Γ) (z : Point Γ) : Option Dig :=
  if t.names z.1 = none ∧ z.2.2 = K z.1 ∧ (t.made z.1).map Prod.fst = some z.2.1 then (t.made z.1).map Prod.snd else t.table z
/-- The state with early secrets that a late state stands for. -/
def _root_.Glaze.Game.Hybrid.SecSt.ahead (t : SecSt Γ) (K : Secrets Γ) : SecSt Γ := { t with names := filled t.names K, table := overlay t K }
/-- A secret was asked before it was drawn. -/
def Guessed (t : SecSt Γ) (K : Secrets Γ) : Prop := ∃ h x, t.names h = none ∧ t.table (h, x, K h) ≠ none
/-- The mean of a test over the secrets that were not guessed. -/
def unguessed (t : SecSt Γ) (H : SecSt Γ → ℝ≥0∞) : ℝ≥0∞ := mean allSecrets fun K => ind (¬ Guessed t K) * H (t.ahead K)
theorem ahead_named {t : SecSt Γ} {h : Name Γ} (e : t.names h = none) (K : Secrets Γ) (a : B32) :
    t.ahead (update K h a) = (t.named h a).ahead K := by
  simp only [SecSt.ahead, SecSt.named, filled_update e, SecSt.mk.injEq, true_and, and_true]
  funext ⟨g, x, b⟩
  by_cases c : g = h
  · subst c
    rcases m : t.made g with _ | ⟨y, v⟩
    · simp [overlay, m]
    · by_cases d : b = a ∧ y = x
      · obtain ⟨rfl, rfl⟩ := d; simp [overlay, m, e]
      · have : ((g, x, b) : Point Γ) ≠ (g, y, a) := by rintro ⟨⟩; exact d ⟨rfl, rfl⟩
        simp [overlay, m, e, d, update_of_ne this]
  · rcases m : t.made h with _ | ⟨y, v⟩ <;> simp [overlay, c]
theorem draw_step (t : SecSt Γ) (h : Name Γ) (H : SecSt Γ → ℝ≥0∞) : unguessed t H ≤ mean (t.draw h) fun t' => unguessed t' H := by
  unfold SecSt.draw; split_ifs with e
  · rw [mean_map, unguessed, secrets_redraw h]
    refine mean_mono _ fun a _ => mean_mono _ fun K _ => ?_
    rw [ahead_named e]; gcongr
    refine ind_mono fun n ⟨g, x, b₁, b₂⟩ => n ⟨g, x, ?_⟩
    have c : g ≠ h := by rintro rfl; simp [SecSt.named] at b₁
    have (y : Ext) : ((g, x, K g) : Point Γ) ≠ (h, y, a) := by rintro ⟨⟩; exact c rfl
    rcases m : t.made h with _ | ⟨y, v⟩ <;> simpa [SecSt.named, c, m, update_of_ne (this _)] using And.intro b₁ b₂
  · rw [mean_pure]
theorem draw_names {t t' : SecSt Γ} {h : Name Γ} (m : t' ∈ (t.draw h).support) : ∃ a, t'.names h = some a := by
  unfold SecSt.draw at m; split_ifs at m with e
  · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact ⟨a, by simp [SecSt.named]⟩
  · rw [(PMF.mem_support_pure_iff ..).1 m]; exact Option.ne_none_iff_exists'.1 e
/-- A read of the table away from the secrets that are not drawn yet. -/
theorem table_step (t : SecSt Γ) (K : Secrets Γ) {z : Point Γ} (far : ¬ (t.names z.1 = none ∧ z.2.2 = K z.1))
    (H : Dig × (Point Γ → Option Dig) → ℝ≥0∞) :
    ind (¬ Guessed t K) * mean (ro (V := fun _ => Dig) (fun _ => Common.unif Dig) z (overlay t K)) H ≤
      mean (ro (V := fun _ => Dig) (fun _ => Common.unif Dig) z t.table) fun r =>
        ind (¬ Guessed { t with table := r.2 } K) * H (r.1, overlay { t with table := r.2 } K) := by
  have o : overlay t K z = t.table z := if_neg fun c => far ⟨c.1, c.2.1⟩
  rcases e : t.table z with _ | v
  · rw [ro_new _ e, ro_new _ (o.trans e), mean_map, mean_map, ← mean_mul]
    refine mean_mono _ fun v _ => mul_le_mul' (ind_mono fun n ⟨g, x, b₁, b₂⟩ => n ⟨g, x, b₁, ?_⟩) (le_of_eq ?_)
    · have : ((g, x, K g) : Point Γ) ≠ z := by rintro rfl; exact far ⟨b₁, rfl⟩
      simpa [update_of_ne this] using b₂
    · congr 2; funext y; by_cases c : y = z
      · subst c; rw [update_self, overlay, if_neg fun c => far ⟨c.1, c.2.1⟩]; simp
      · simp [overlay, update_of_ne c]
  · rw [ro_some _ e, ro_some _ (o.trans e), mean_pure, mean_pure]
/-- A public call of a commitment costs one. -/
def asks : SecOp Γ → ℕ | .ask _ => 1 | _ => 0
theorem late_step (x : SecOp Γ) (t : SecSt Γ) {G : x.Ans × SecSt Γ → ℝ≥0∞} (one : ∀ r, G r ≤ 1) :
    unguessed t (fun s => mean (secHost x s) G) ≤
      mean (lateHost x t) (fun r => unguessed r.2 fun s => G (r.1, s)) + asks x * (2 ^ 256)⁻¹ := by
  cases x with
  | ask z =>
    simp only [late_ask, secHost, mean_map, unguessed, asks, Nat.cast_one, one_mul]
    rw [mean_comm]
    refine (mean_le_add_bad _ (B := fun K => K z.1 = z.2.2) (fun K => mul_le_one' (ind_le_one _) (mean_le_one _ fun _ => one _))
      fun K _ n => table_step t K (fun c => n c.2.symm) fun r =>
        G (r.1, { t.ahead K with table := r.2, seen := update t.seen z (some r.1) })).trans (add_le_add_right (le_of_eq ?_) _)
    rw [secrets_redraw z.1]; simp only [update_self, mean_const, mean_eq_B32]
  | make h x =>
    simp only [asks, Nat.cast_zero, zero_mul, add_zero]
    by_cases c : t.names h = none ∧ t.made h = none
    · simp only [late_make x c.1 c.2, secHost, mean_map, mean_bind, unguessed, SecSt.ahead, ro_filled, mean_pure, c.1, Option.getD_none]
      rw [mean_comm]
      refine mean_mono _ fun K _ => ?_
      by_cases g : Guessed t K
      · simp [ind_neg (not_not.2 g)]
      have e : overlay t K (h, x, K h) = none := by
        rw [overlay, if_neg (by simp [c.2])]; by_contra n; exact g ⟨h, x, c.1, n⟩
      rw [ro_new _ e, mean_map, ← mean_mul]
      refine mean_mono _ fun v _ => mul_le_mul' le_rfl (le_of_eq ?_)
      congr 3; funext ⟨g, y, b⟩
      by_cases d : g = h
      · subst d
        by_cases d : b = K g ∧ x = y
        · obtain ⟨rfl, rfl⟩ := d; simp [overlay, c.1]
        · have : ((g, y, b) : Point Γ) ≠ (g, x, K g) := by rintro ⟨⟩; exact d ⟨rfl, rfl⟩
          simp [overlay, c.1, c.2, d, update_of_ne this]
      · simp [overlay, d]
    · rw [lateHost, if_neg c, mean_bind]
      refine (draw_step t h _).trans (mean_mono _ fun t' m => ?_)
      obtain ⟨a, e⟩ := draw_names m
      simp only [secHost, mean_map, mean_bind, unguessed, SecSt.ahead, ro_filled, mean_pure, e, Option.getD_some, ro_some _ e]
      rw [mean_comm]
      refine mean_mono _ fun K _ => (table_step t' K (z := (h, x, a)) (by simp [e]) _).trans (mean_mono _ fun r _ => mul_le_mul' le_rfl (le_of_eq ?_))
      congr 3; funext ⟨g, y, b⟩
      by_cases d : g = h
      · subst d; simp [overlay, e]
      · simp [overlay, d]
  | «show» h =>
    simp only [asks, Nat.cast_zero, zero_mul, add_zero]
    rw [lateHost, mean_bind]
    refine (draw_step t h _).trans (mean_mono _ fun t' m => ?_)
    obtain ⟨a, e⟩ := draw_names m
    simp only [secHost, mean_map, unguessed, SecSt.ahead, ro_filled, mean_pure, e, Option.getD_some, ro_some _ e]
    rfl
  | seen => simp only [late_seen, secHost, mean_pure]; exact le_self_add
variable {F}
theorem late_ahead (one : ∀ r, F r ≤ 1) {p : Prog (SecOp Γ) SecOp.Ans α} {n : ℕ} (paid : Paid asks p n) (t : SecSt Γ) :
    unguessed t (fun s => mean (lawWith secHost p s) fun r => F (r.1, r.2.view)) ≤
      mean (lawWith lateHost p t) (fun r => F (r.1, r.2.view)) + n * (2 ^ 256)⁻¹ := by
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
theorem late_alone (one : ∀ r, F r ≤ 1) {p : Prog (SecOp Γ) SecOp.Ans α} {n : ℕ} (paid : Paid asks p n) :
    mean (lawWith secHost p {}) (fun r => F (r.1, r.2.view)) ≤
      mean (lawWith lateHost p {}) (fun r => F (r.1, r.2.view)) + n * (2 ^ 256)⁻¹ := by
  refine le_trans (le_of_eq ?_) (late_ahead one paid {})
  rw [eager]
  refine mean_congr _ fun K _ => ?_
  rw [ind_pos (by simp [Guessed]), one_mul]
  congr 2
  simp only [SecSt.fill, SecSt.ahead, SecSt.mk.injEq, true_and, and_true]
  funext z; simp [overlay]

end Glaze.Game.Hybrid.Late
