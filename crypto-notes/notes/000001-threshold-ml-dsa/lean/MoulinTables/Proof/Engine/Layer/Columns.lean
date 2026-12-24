import MoulinTables.Proof.Engine.Layer.Plan
import SeedEngine.Keyed.Proof.Eager
import Common.Tools.OracleTable
import Common.Tools.StatDistBind

/-! # Tables read entry by entry -/
noncomputable section
namespace MoulinTables.Layer.Scheme
open Finset Function Classical Common
open scoped ENNReal
variable (B : Scheme) {α : Type}

/-- The type of an entry of a table. -/
abbrev Val (t : B.T) : B.Co t ⊕ B.Cj t → Type := Two (fun c => B.Msg ⟨t, c⟩) fun _ => B.Spare
instance valFin (t : B.T) : (c : B.Co t ⊕ B.Cj t) → Fintype (B.Val t c) | .inl c => B.msg ⟨t, c⟩ | .inr _ => B.spares
instance valSome (t : B.T) : (c : B.Co t ⊕ B.Cj t) → Nonempty (B.Val t c) | .inl c => B.msg' ⟨t, c⟩ | .inr _ => B.spares'
/-- The entries that were drawn. -/
abbrev Rows := (t : B.T) → (c : B.Co t ⊕ B.Cj t) → Option (B.Val t c)
/-- The hidden keys, and the fresh bytes and the short seed of each draw. -/
abbrev Secret := (B.I → B.K) × ((Σ t, B.Cj t) → Option (B.Fresh × B.Short))
abbrev St := Tab B.V × B.Rows × B.Secret
variable {B}
def Rows.set (M : B.Rows) (t : B.T) (c : B.Co t ⊕ B.Cj t) (v : B.Val t c) : B.Rows := update M t (update (M t) c (some v))
def entry (t : B.T) (c : B.Co t ⊕ B.Cj t) (M : B.Rows) : PMF (B.Val t c × B.Rows) :=
  match M t c with
  | some v => .pure (v, M)
  | none => (unif (B.Val t c)).map fun v => (v, M.set t c v)
theorem entry_some {t c} {M : B.Rows} {v} (h : M t c = some v) : entry t c M = .pure (v, M) := by simp only [entry, h]
theorem entry_none {t c} {M : B.Rows} (h : M t c = none) : entry t c M = (unif (B.Val t c)).map fun v => (v, M.set t c v) := by simp only [entry, h]
/-- The first values of an index stay. -/
def Secret.note (ω : B.Secret) (j : Σ t, B.Cj t) (x : B.Fresh × B.Short) : B.Secret := (ω.1, update ω.2 j (some ((ω.2 j).getD x)))
variable (B) in
/-- The host in the middle: entries are drawn one by one, and nobody reads the secret. -/
def mid : (c : B.A ⊕ B.Want) → B.St → PMF (Two B.V (Want.Ans B) c × B.St)
  | .inl z, s => (ro B.ν z s.1).map fun r => (r.1, r.2, s.2)
  | .inr (.inl l), s => (entry l.1 (.inl l.2) s.2.1).map fun r => (r.1, s.1, r.2, s.2.2)
  | .inr (.inr (j, u)), s => (unif (B.Fresh × B.Short)).bind fun x => (entry j.1 (.inr j.2) s.2.1).bind fun r =>
      (B.noise u).map fun y => ((y, r.1), s.1, r.2, s.2.2.note j x)
theorem mean_ask {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (x : Q) (k : R x → Prog Q R α) (s : σ) (φ : α × σ → ℝ≥0∞) :
    mean (lawWith h (.ask x k) s) φ = mean (h x s) fun r => mean (lawWith h (k r.1) r.2) φ := by simp only [lawWith, mean_bind]
theorem mean_draw {Q σ β : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (l : PMF β) (k : β → Prog Q R α) (s : σ) (φ : α × σ → ℝ≥0∞) :
    mean (lawWith h (.draw l k) s) φ = mean l fun b => mean (lawWith h (k b) s) φ := by simp only [lawWith, mean_bind]
theorem mean_ret {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (a : α) (s : σ) (φ : α × σ → ℝ≥0∞) :
    mean (lawWith h (.ret a : Prog Q R α) s) φ = φ (a, s) := by simp only [lawWith, mean_pure]

/-- All entries of one table, with the values `w` where none was drawn. -/
def Rows.fill (M : B.Rows) (t : B.T) (w : (c : B.Co t ⊕ B.Cj t) → B.Val t c) : B.Rows := update M t fun c => some ((M t c).getD (w c))
/-- One entry may be read before or after the table is filled. -/
theorem entry_fill (t : B.T) (M : B.Rows) (t' c) (G : B.Val t' c → B.Rows → ℝ≥0∞) :
    (mean (entry t' c M) fun r => mean (unif _) fun w => G r.1 (r.2.fill t w)) =
      mean (unif _) fun w => mean (entry t' c (M.fill t w)) fun r => G r.1 r.2 := by
  by_cases e : t' = t
  · subst e
    have f (w) : M.fill t' w t' c = some ((M t' c).getD (w c)) := by simp only [Rows.fill, update_self]
    simp only [fun w => entry_some (f w), mean_pure]
    rcases h : M t' c with _ | v
    · rw [entry_none h, mean_map, SeedEngine.Keyed.Proof.mean_unif_update c]
      refine congrArg _ (funext fun v => congrArg _ (funext fun w => ?_))
      simp only [Option.getD_none, update_self]
      congr 1
      simp only [Rows.fill, Rows.set, update_self, update_idem]
      congr 1; funext d
      by_cases a : d = c
      · subst a; simp [h]
      · simp only [update_of_ne a]
        exact congrArg (fun y => some ((M t' d).getD y)) (@update_of_ne _ _ (_) _ _ a _ _).symm
    · rw [entry_some h, mean_pure]; rfl
  · have f (w) : M.fill t w t' c = M t' c := by simp only [Rows.fill, update_of_ne e]
    rcases h : M t' c with _ | v
    · simp only [fun w => entry_none ((f w).trans h), entry_none h, mean_map]
      rw [mean_comm]
      refine congrArg _ (funext fun w => congrArg _ (funext fun v => congrArg _ ?_))
      simp only [Rows.fill, Rows.set, update_of_ne e, update_of_ne (Ne.symm e), update_comm e]
    · simp only [fun w => entry_some ((f w).trans h), entry_some h, mean_pure]
/-- A table may be filled at any time. -/
theorem mid_fill (φ : α → ℝ≥0∞) (t : B.T) (D : B.Code α) (T : Tab B.V) (M : B.Rows) (ω : B.Secret) :
    (mean (lawWith B.mid D (T, M, ω)) fun r => φ r.1) = mean (unif _) fun w => mean (lawWith B.mid D (T, M.fill t w, ω)) fun r => φ r.1 := by
  induction D generalizing T M ω with
  | ret a => simp only [mean_ret, mean_const]
  | draw l k ih => simp only [mean_draw]; rw [mean_comm]; exact congrArg _ (funext fun b => ih b ..)
  | ask x k ih =>
    simp only [mean_ask]
    rcases x with z | l | ⟨j, u⟩ <;> simp only [mid, mean_map, mean_bind]
    · rw [mean_comm]; exact congrArg _ (funext fun r => ih ..)
    · rw [← entry_fill t M l.1 (.inl l.2) fun v M => mean (lawWith B.mid (k v) (T, M, ω)) fun r => φ r.1]
      exact congrArg _ (funext fun r => ih ..)
    · rw [mean_comm (unif ((c : B.Co t ⊕ B.Cj t) → B.Val t c))]
      refine congrArg _ (funext fun x => ?_)
      rw [← entry_fill t M j.1 (.inr j.2) fun v M => mean (B.noise u) fun y => mean (lawWith B.mid (k (y, v)) (T, M, ω.note j x)) fun r => φ r.1]
      refine congrArg _ (funext fun r => ?_)
      rw [mean_comm]
      exact congrArg _ (funext fun y => ih ..)

/-- The entries of a table. -/
def entries (t : B.T) (v : B.V (B.table t)) : (c : B.Co t ⊕ B.Cj t) → B.Val t c | .inl c => B.pick t v c | .inr j => B.spare t v j
theorem mean_entries {δ} (ok : B.Ok δ) (t : B.T) (G : ((c : B.Co t ⊕ B.Cj t) → B.Val t c) → ℝ≥0∞) :
    (mean (B.ν (B.table t)) fun v => G (entries t v)) = mean (unif _) G := by
  let e : (((c : B.Co t) → B.Msg ⟨t, c⟩) × (B.Cj t → B.Spare)) ≃ ((c : B.Co t ⊕ B.Cj t) → B.Val t c) := (Equiv.sumPiEquivProdPi (B.Val t)).symm
  rw [← mean_unif_congr e G, ← ok.tables t, mean_map]
  refine congrArg _ (funext fun v => congrArg G (funext fun c => ?_))
  cases c <;> rfl
/-- The two states hold the same tables. -/
def Alike (T : Tab B.V) (M : B.Rows) (T' : Tab B.V) : Prop :=
  (∀ z, z ∉ Set.range B.table → T z = T' z) ∧ ∀ t c, M t c = (T' (B.table t)).map (entries t · c)
theorem table_inj {δ} (ok : B.Ok δ) : Injective B.table := fun _ _ e =>
  Sum.inr_injective (Sum.inr_injective (Sum.inr_injective (ok.apart (a₁ := .inr (.inr (.inr _))) (a₂ := .inr (.inr (.inr _))) e)))
theorem mid_ideal {δ} (ok : B.Ok δ) (φ : α → ℝ≥0∞) (D : B.Code α) (hD : D.Calls B.onTable 0) {T : Tab B.V} {M : B.Rows} {T'} (ω : B.Secret) (a : Alike T M T') :
    (mean (lawWith B.mid D (T, M, ω)) fun r => φ r.1) = mean (lawWith (fun x T => lawWith (ro B.ν) (B.ideal x) T) D T') fun r => φ r.1 := by
  induction D generalizing T M T' ω with
  | ret a => simp only [mean_ret]
  | draw l k ih => simp only [mean_draw]; exact congrArg _ (funext fun b => ih b (hD b) ω a)
  | ask x k ih =>
    have hk (r) : (k r).Calls B.onTable 0 := by simpa using hD.2 r
    have filled (t) (h : T' (B.table t) = none) (v) : Alike T (M.fill t (entries t v)) (update T' (B.table t) (some v)) := by
      refine ⟨fun z hz => (a.1 z hz).trans (update_of_ne (fun e => hz ⟨t, e.symm⟩) _ _).symm, fun t' c => ?_⟩
      by_cases e : t' = t
      · subst e; simp [Rows.fill, a.2, h]
      · rw [Rows.fill, update_of_ne e, update_of_ne ((table_inj ok).ne e), a.2]
    have got (t) (v) (c) (h : T' (B.table t) = none) : M.fill t (entries t v) t c = some (entries t v c) := by simp [Rows.fill, a.2, h]
    rcases x with z | l | ⟨j, u⟩
    · have hz : z ∉ Set.range B.table := by simpa [onTable] using hD.1
      simp only [mean_ask, mid, ideal, lawWith_call, mean_map]
      have keep (v) : Alike (update T z (some v)) M (update T' z (some v)) := ⟨fun y hy => by
        by_cases e : y = z
        · subst e; simp
        · simp only [update_of_ne e, a.1 y hy], fun t c => by rw [update_of_ne (fun e => hz ⟨t, e⟩), a.2]⟩
      rcases h : T' z with _ | v
      · rw [ro_none _ h, ro_none _ ((a.1 z hz).trans h), mean_map, mean_map]
        exact congrArg _ (funext fun v => ih v (hk v) ω (keep v))
      · rw [ro_some _ h, ro_some _ ((a.1 z hz).trans h), mean_pure, mean_pure]
        exact ih v (hk v) ω a
    · rcases h : T' (B.table l.1) with _ | v
      · rw [mid_fill φ l.1, ← mean_entries ok]
        simp only [mean_ask, mid, ideal, mean_lawWith_map, lawWith_call, mean_map, ro_none _ h, fun v => entry_some (got l.1 v (.inl l.2) h), mean_pure]
        exact congrArg _ (funext fun v => ih _ (hk _) ω (filled l.1 h v))
      · simp only [mean_ask, mid, ideal, mean_lawWith_map, lawWith_call, mean_map, ro_some _ h,
          entry_some ((a.2 l.1 (.inl l.2)).trans (congrArg _ h)), mean_pure]
        exact ih _ (hk _) ω a
    · rcases h : T' (B.table j.1) with _ | v
      · rw [mid_fill φ j.1, ← mean_entries ok]
        simp only [mean_ask, mid, ideal, mean_lawWith_sample_seq, mean_lawWith_map, lawWith_call, mean_map, mean_bind, ro_none _ h,
          fun v => entry_some (got j.1 v (.inr j.2) h), mean_pure]
        rw [mean_comm (B.noise u)]
        refine congrArg _ (funext fun v => ?_)
        rw [mean_comm]
        refine congrArg _ (funext fun y => ?_)
        exact (mean_congr _ fun x _ => ih _ (hk _) _ (filled j.1 h v)).trans (mean_const ..)
      · simp only [mean_ask, mid, ideal, mean_lawWith_sample_seq, mean_lawWith_map, lawWith_call, mean_map, mean_bind, ro_some _ h,
          entry_some ((a.2 j.1 (.inr j.2)).trans (congrArg _ h)), mean_pure]
        rw [mean_comm]
        refine congrArg _ (funext fun y => ?_)
        exact (mean_congr _ fun x _ => ih _ (hk _) _ a).trans (mean_const ..)

end MoulinTables.Layer.Scheme
