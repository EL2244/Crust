import Rime.Estimates.Repair.Proof.ToolLastDead
noncomputable section
namespace Rime.Estimates.Repair.Last
open Classical Function Shared.Games Common Rime.Tool.Hyb Rime.Estimates.Repair.Lasting
open scoped ENNReal
variable {K : Kem} {L D : Type}

def Agree {Z : Type} {V : Z → Type} (A : Z → Prop) (T T' : Tab V) : Prop := ∀ z, ¬ A z → T z = T' z
theorem Agree.update {Z : Type} {V : Z → Type} {A : Z → Prop} {T T' : Tab V} (h : Agree A T T') (z : Z) (w : Option (V z)) :
    Agree A (_root_.Function.update T z w) (_root_.Function.update T' z w) := fun z' hz' => by
  by_cases e : z' = z
  · subst e; simp
  · rw [update_of_ne e, update_of_ne e]; exact h z' hz'
theorem avg_tab_avg {ω Z : Type} {V : Z → Type} (μ : PMF ω) (ν : (z : Z) → PMF (V z)) {z : Z} {T T' : Tab V}
    (h : T z = T' z) (G : ω → V z × Tab V → ℝ≥0∞) (G' : V z × Tab V → ℝ≥0∞)
    (same : ∀ v, T z = some v → avg μ (fun w => G w (v, T)) = G' (v, T'))
    (new : T z = none → ∀ v, avg μ (fun w => G w (v, update T z (some v))) = G' (v, update T' z (some v))) :
    avg μ (fun w => avg (tab ν z T) (G w)) = avg (tab ν z T') G' := by
  unfold tab; rw [← h]
  cases e : T z with
  | none => simp only [Option.elim, avg_map]; rw [avg_comm]; exact congrArg _ (funext fun v => new e v)
  | some v => simp only [Option.elim, avg_pure]; exact same v e
theorem avg_tab_same {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {z : Z} {T T' : Tab V} (h : T z = T' z)
    (G G' : V z × Tab V → ℝ≥0∞) (same : ∀ v, T z = some v → G (v, T) = G' (v, T'))
    (new : T z = none → ∀ v, G (v, update T z (some v)) = G' (v, update T' z (some v))) :
    avg (tab ν z T) G = avg (tab ν z T') G' := by
  have := avg_tab_avg (PMF.pure ()) ν h (fun _ => G) G' (fun v e => by rw [avg_pure]; exact same v e)
    (fun e v => by rw [avg_pure]; exact new e v)
  simpa only [avg_pure] using this
theorem tab_some {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {z : Z} {T : Tab V} {v : V z} (h : T z = some v) :
    tab ν z T = PMF.pure (v, T) := by
  unfold tab; rw [h]; rfl
theorem find_snoc {α : Type} {p : α → Bool} {l : List α} {q : α} (h : l.find? p ≠ none) : (l ++ [q]).find? p = l.find? p := by
  rw [List.find?_append]; cases e : l.find? p
  · exact absurd e h
  · rfl
theorem again_snoc_ne {s : Book K L D} {l : L} {d : D} {q : L × D × K.CT × Key} (h : s.again l d ≠ none) :
    ({ s with made := s.made ++ [q] } : Book K L D).again l d = s.again l d := by
  unfold Book.again at h ⊢; rw [find_snoc (fun e => h (by rw [e]; rfl))]
theorem given_snoc_ne {s : Book K L D} {l : L} {ct : K.CT} {q : L × D × K.CT × Key} (h : s.given l ct ≠ none) :
    ({ s with made := s.made ++ [q] } : Book K L D).given l ct = s.given l ct := by
  unfold Book.given at h ⊢; rw [find_snoc (fun e => h (by rw [e]; rfl))]
theorem idx_iff {s : Book K L D} {lv l : L} {v : ℕ} (hl : lv ∈ s.keys) (hi : s.keys.idxOf lv = v) (h : l ∈ s.keys) :
    s.keys.idxOf l = v ↔ l = lv := by
  rw [← hi]; exact List.idxOf_inj h
theorem idx_new {s : Book K L D} {l : L} (h : l ∉ s.keys) : (s.add l).keys.idxOf l = s.keys.length := by
  unfold Book.add; rw [if_neg h, List.idxOf_append_of_notMem h]; simp
theorem idx_add_iff {s : Book K L D} {lv l : L} {v : ℕ} (hl : lv ∈ s.keys) (hi : s.keys.idxOf lv = v) :
    (s.add l).keys.idxOf l = v ↔ l = lv := by
  by_cases h : l ∈ s.keys
  · rw [idxOf_add h]; exact idx_iff hl hi h
  · rw [idx_new h]
    refine ⟨fun e => absurd (hi ▸ List.idxOf_lt_length_iff.mpr hl) (by omega), fun e => absurd (e ▸ hl) h⟩
end Rime.Estimates.Repair.Last
