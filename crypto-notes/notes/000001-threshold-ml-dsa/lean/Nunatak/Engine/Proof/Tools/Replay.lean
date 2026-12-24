import Nunatak.Engine.Proof.Tools.Statement
/-! # Replay: proofs

Each claim goes by induction on the program. A call whose point is in the table returns the stored value and leaves the
table as it is (`ro_some`); any call leaves every stored value in place (`mem_ro`). -/
noncomputable section
namespace Nunatak.Engine.Tools
open Classical Function Common
open scoped ENNReal

section
variable {Z α : Type} {V : Z → Type}

theorem extends_refl (T : Tab V) : Extends T T := fun _ _ h => h

theorem extends_trans {T T' T'' : Tab V} (h : Extends T T') (h' : Extends T' T'') : Extends T T'' :=
  fun z v e => h' z v (h z v e)

theorem extends_ro (ν : (z : Z) → PMF (V z)) {z : Z} {T : Tab V} {r : V z × Tab V} (hr : r ∈ (ro ν z T).support) :
    Extends T r.2 := by
  obtain ⟨h2, h1⟩ := mem_ro ν hr
  intro z' v e
  rw [h2]
  by_cases hz : z' = z
  · subst hz
    rw [h1 v e]
    simp
  · rw [update_of_ne hz]
    exact e
end

theorem replayGrows : ReplayGrows := by
  intro Z α V ν p
  induction p with
  | ret a =>
    intro T r hr
    rw [show lawWith (ro ν) (Prog.ret a) T = PMF.pure (a, T) from rfl, PMF.mem_support_pure_iff] at hr
    subst hr
    exact extends_refl T
  | draw l k ih =>
    intro T r hr
    change r ∈ (l.bind fun b => lawWith (ro ν) (k b) T).support at hr
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b T r hb
  | ask z k ih =>
    intro T r hr
    change r ∈ ((ro ν z T).bind fun r' => lawWith (ro ν) (k r'.1) r'.2).support at hr
    obtain ⟨r', hr', hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact extends_trans (extends_ro ν hr') (ih r'.1 r'.2 r hr)

theorem replayMono : ReplayMono := by
  intro Z α V p
  induction p with
  | ret a =>
    intro T T' b _ h
    exact h
  | draw l k _ =>
    intro T T' b _ h
    simp [replay] at h
  | ask z k ih =>
    intro T T' b hT h
    cases e : T z with
    | none => simp [replay, e] at h
    | some v =>
      simp only [replay, e] at h
      simp only [replay, hT z v e]
      exact ih v T T' b hT h

theorem replayHolds : Replay := by
  intro Z α V ν p
  induction p with
  | ret a =>
    intro T b h
    simp only [replay, Option.some.injEq] at h
    subst h
    rfl
  | draw l k _ =>
    intro T b h
    simp [replay] at h
  | ask z k ih =>
    intro T b h
    cases e : T z with
    | none => simp [replay, e] at h
    | some v =>
      simp only [replay, e] at h
      show ((ro ν z T).bind fun r => lawWith (ro ν) (k r.1) r.2) = PMF.pure (b, T)
      rw [ro_some ν e, PMF.pure_bind]
      exact ih v T b h

theorem replayRecords : ReplayRecords := by
  intro Z α V ν p
  induction p with
  | ret a =>
    intro T _ r hr
    rw [show lawWith (ro ν) (Prog.ret a) T = PMF.pure (a, T) from rfl, PMF.mem_support_pure_iff] at hr
    subst hr
    rfl
  | draw l k _ =>
    intro T hp
    exact absurd hp (by simp [NoDraw])
  | ask z k ih =>
    intro T hp r hr
    have hk : ∀ v, NoDraw (k v) := hp
    change r ∈ ((ro ν z T).bind fun r' => lawWith (ro ν) (k r'.1) r'.2).support at hr
    obtain ⟨r', hr', hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    have h2 : r'.2 z = some r'.1 := by rw [(mem_ro ν hr').1]; simp
    have h3 : r.2 z = some r'.1 := replayGrows ν (k r'.1) r'.2 r hr z r'.1 h2
    simp only [replay, h3]
    exact ih r'.1 r'.2 (hk r'.1) r hr

theorem replayLater : ReplayLater := by
  intro Z α V ν p T₀ T hp r hr hT
  exact replayHolds ν p T r.1 (replayMono p r.2 T r.1 hT (replayRecords ν p T₀ hp r hr))

end Nunatak.Engine.Tools
