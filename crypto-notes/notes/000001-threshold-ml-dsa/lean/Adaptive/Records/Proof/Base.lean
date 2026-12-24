import Adaptive.Records.Statement
import Common.Tools.Law
/-! # Values of programs over a host and a table of cells -/
noncomputable section
namespace Adaptive.Records
open Classical Common Function Net
open scoped ENNReal
variable {X Z β γ τ : Type} {RX : X → Type} {V : Z → Type} (g : (x : X) → τ → PMF (RX x × τ)) (ν : (z : Z) → PMF (V z))

/-- The mean of F at the end of q, under the host g and a table that is drawn as it is read. -/
def ev (q : Prog (X ⊕ Z) (Two RX V) β) (T : Tab V) (e : τ) (F : β → Tab V → τ → ℝ≥0∞) : ℝ≥0∞ :=
  mean (lawWith (under g (keeps ν)) q (T, e)) fun r => F r.1 r.2.1 r.2.2
variable {g ν} {T : Tab V} {e : τ}
theorem ev_pure (a : β) (F) : ev g ν (pure a) T e F = F a T e := mean_lawWith_pure ..
theorem ev_ret (a : β) (F) : ev g ν (.ret a) T e F = F a T e := mean_lawWith_pure ..
theorem ev_bind (q : Prog (X ⊕ Z) (Two RX V) β) (f : β → Prog (X ⊕ Z) (Two RX V) γ) (F) :
    ev g ν (q >>= f) T e F = ev g ν q T e fun a T e => ev g ν (f a) T e F := mean_lawWith_seq ..
theorem ev_map (q : Prog (X ⊕ Z) (Two RX V) β) (f : β → γ) (F) :
    ev g ν (f <$> q) T e F = ev g ν q T e fun a => F (f a) := mean_lawWith_map ..
theorem ev_sample (p : PMF β) (F) : ev g ν (sample p) T e F = mean p fun a => F a T e := mean_lawWith_sample ..
theorem ev_draw (p : PMF β) (k : β → Prog (X ⊕ Z) (Two RX V) γ) (F) :
    ev g ν (.draw p k) T e F = mean p fun a => ev g ν (k a) T e F := mean_bind ..
theorem ev_up (x : X) (F) : ev g ν (call (Sum.inl x)) T e F = mean (g x e) fun r => F r.1 T r.2 := by
  simp only [ev, lawWith_call, under, keeps, mean_map, mean_lawWith_map]
theorem ev_some {z : Z} {v : V z} (h : T z = some v) (F) : ev g ν (cell z) T e F = F v T e := by
  simp only [ev, cell, lawWith_call, under, keeps, h, mean_map, mean_lawWith_pure]
theorem ev_none {z : Z} (h : T z = none) (F) :
    ev g ν (cell z) T e F = mean (ν z) fun v => F v (update T z (some v)) e := by
  simp only [ev, cell, lawWith_call, under, keeps, h, mean_map, mean_lawWith_map, mean_lawWith_sample]
theorem ev_left (p : Prog X RX β) (F) : ev g ν (left p) T e F = mean (lawWith g p e) fun r => F r.1 T r.2 := by
  induction p using Prog.induction_do generalizing e with
  | hp a => rw [mean_lawWith_pure]; exact ev_pure ..
  | hs β l k ih => simp only [left, via_bind, via_sample, ev_bind, ev_sample, mean_lawWith_sample_seq] at *; simp only [ih]
  | hc x k ih =>
    simp only [left, via_bind, via_call, ev_bind, mean_lawWith_call_seq] at *
    exact (ev_up x _).trans (mean_congr _ fun r _ => ih r.1)
theorem ev_mono (q : Prog (X ⊕ Z) (Two RX V) β) {F F'} (h : ∀ a T e, F a T e ≤ F' a T e) : ev g ν q T e F ≤ ev g ν q T e F' :=
  mean_mono _ fun _ _ => h ..
theorem ev_le_one (q : Prog (X ⊕ Z) (Two RX V) β) {F} (h : ∀ a T e, F a T e ≤ 1) : ev g ν q T e F ≤ 1 :=
  mean_le_one _ fun _ => h ..
theorem ev_add_const (q : Prog (X ⊕ Z) (Two RX V) β) (F) (c) :
    ev g ν q T e (fun a T e => F a T e + c) = ev g ν q T e F + c := mean_add_const ..

/-- A value does not change if an empty cell is drawn now. -/
def Early (ν : (z : Z) → PMF (V z)) (f : Tab V → ℝ≥0∞) : Prop :=
  ∀ T z, T z = none → f T = mean (ν z) fun v => f (update T z (some v))
theorem ev_early (q : Prog (X ⊕ Z) (Two RX V) β) {F : β → Tab V → τ → ℝ≥0∞} (hF : ∀ a e, Early ν fun T => F a T e) (e : τ) :
    Early ν fun T => ev g ν q T e F := by
  induction q using Prog.induction_do generalizing e with
  | hp a => simpa only [ev_pure] using hF a e
  | hs β l k ih =>
    intro T z h; simp only [ev_bind, ev_sample]
    rw [mean_comm]; exact mean_congr _ fun b _ => ih b e T z h
  | hc x k ih =>
    intro T z h
    rcases x with x | y
    · simp only [ev_bind]
      rw [ev_up x, mean_congr _ fun v _ => ev_up (T := update T z (some v)) x _, mean_comm]
      exact mean_congr _ fun r _ => ih r.1 r.2 T z h
    · simp only [ev_bind]
      change ev g ν (cell y) T e _ = mean _ fun v => ev g ν (cell y) _ e _
      by_cases hy : y = z
      · subst hy
        rw [ev_none h]
        exact mean_congr _ fun v _ => by rw [ev_some (v := v) (update_self ..)]
      · rcases hT : T y with _ | w
        · rw [ev_none hT, mean_congr _ fun v _ => ev_none (T := update T z (some v)) (by simp [hy, hT]) _, mean_comm]
          refine mean_congr _ fun w _ => (ih w e _ z (by simp [Ne.symm hy, h])).trans (mean_congr _ fun v _ => ?_)
          rw [update_comm hy]
        · rw [ev_some hT, mean_congr _ fun v _ => ev_some (T := update T z (some v)) (v := w) (by simp [hy, hT]) _]
          exact ih w e T z h
theorem early_const (c : ℝ≥0∞) : Early ν fun _ => c := fun _ _ _ => (mean_const ..).symm
/-- A read whose value is not used changes nothing. -/
theorem ev_silent (z : Z) {f : Tab V → ℝ≥0∞} (hf : Early ν f) : ev g ν (cell z) T e (fun _ T _ => f T) = f T := by
  rcases h : T z with _ | v
  · rw [ev_none h]; exact (hf T z h).symm
  · exact ev_some h _
theorem pr_aside (E : Env X RX) (q : Prog (X ⊕ Z) (Two RX V) Prop) :
    E.law (aside ν q) True = mean E.start fun e => ev E.answer ν q (fun _ => none) e fun b _ _ => ind b := by
  simp only [Env.law_true, aside, mean_lawWith_map, mean_lawWith_serve, ev]

theorem pick_some {P : β → Prop} {b : β} (h : pick P = some b) : P b := by
  unfold pick at h; split at h
  · next e => exact Option.some.inj h ▸ e.choose_spec
  · cases h
theorem pick_none {P : β → Prop} (h : pick P = none) (b : β) : ¬ P b := fun hb => by
  unfold pick at h; rw [dif_pos ⟨b, hb⟩] at h; cases h
theorem pick_eq {P : β → Prop} {b : β} (h : P b) (u : ∀ b', P b' → b' = b) : pick P = some b := by
  rcases e : pick P with _ | b'
  · exact absurd h (pick_none e b)
  · rw [u b' (pick_some e)]
end Adaptive.Records
