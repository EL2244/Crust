import Freshet.Proof.Views.Abs
/-! # Two locks: what the reduction's notes read of the game's state

The reduction's notes and tables (`extraOf`, `coreOf`, `gtabOf`) read only the records of the target key: its key and
nonces, the votes in its views, and the tables and polynomials behind those votes. Two states that agree there
(`AgreeK`) give the same notes (`absParts_congr`). -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}

/-- Party `i` voted in view `v`. -/
def Voted (s : State St) (i : Fin St.N) (v : ℕ) : Prop := (s.v1 i v).isSome ∨ (s.v3 i v).isSome

/-- Two states agree on the records of key `κ`. -/
structure AgreeK (κ : ℕ) (s s' : State St) : Prop where
  keys : s.keys κ = s'.keys κ
  nonces : s.nonces κ = s'.nonces κ
  v1 : ∀ i v, v / St.L = κ → s.v1 i v = s'.v1 i v
  v3 : ∀ i v, v / St.L = κ → s.v3 i v = s'.v3 i v
  tabs : ∀ i v, v / St.L = κ → Voted s i v → s.tabs i κ = s'.tabs i κ
  locks : ∀ v, v / St.L = κ → (∃ i, Voted s i v) → s.locks v = s'.locks v

variable {κ : ℕ} {s s' : State St}

theorem notarizers_congr {v : ℕ} (h : ∀ i, s.v1 i v = s'.v1 i v) (dig : Dig) :
    notarizers s v dig = notarizers s' v dig := by
  simp only [notarizers, h]
theorem finalizers_congr {v : ℕ} (h : ∀ i, s.v3 i v = s'.v3 i v) (M : Bytes) :
    finalizers s v M = finalizers s' v M := by
  simp only [finalizers, h]
theorem opened_congr {v : ℕ} (h : ∀ i, s.v3 i v = s'.v3 i v) (M : Bytes) : Opened s v M ↔ Opened s' v M := by
  simp only [Opened, finalizers_congr h]

theorem fullOf_congr {v : ℕ} (h : ∀ i, s.v1 i v = s'.v1 i v) : fullOf s v = fullOf s' v := by
  simp only [fullOf, h, notarizers_congr h]

theorem fullOf_voter {v : ℕ} {M : Bytes} {dig : Dig} {i : Fin St.N} (h : fullOf s v = some (M, dig, i)) :
    i ∉ St.C ∧ ∃ c, s.v1 i v = some (M, dig, c) := by
  simp only [fullOf] at h
  split_ifs at h with hx
  have e := Option.some.inj h
  have hs := Classical.choose_spec hx
  rw [e] at hs
  exact ⟨hs.1, hs.2.1⟩

theorem bindingOf_congr (a : Rho × Mat) (hA : AgreeK κ s s') (T : PTab St) {v : ℕ} (hv : v / St.L = κ) :
    bindingOf a s T v = bindingOf a s' T v := by
  have hf := fullOf_congr (s := s) (s' := s') (v := v) fun i => hA.v1 i v hv
  simp only [bindingOf]
  rw [← hf]
  rcases hfo : fullOf s v with _ | ⟨M, dig, i⟩
  · rfl
  · obtain ⟨-, c, hc⟩ := fullOf_voter hfo
    have hvt : Voted s i v := Or.inl (by simp [hc])
    have he : entOf s i v = entOf s' i v := by simp only [entOf, hv, hA.tabs i v hv hvt]
    have hk : s.keys (v / St.L) = s'.keys (v / St.L) := by rw [hv]; exact hA.keys
    have hl : keyOf s T v dig = keyOf s' T v dig := by simp only [keyOf, hA.locks v hv ⟨i, hvt⟩]
    simp only [he, hk, hl]

theorem padOf_congr (hA : AgreeK κ s s') (T : PTab St) (i : Fin St.N) {v : ℕ} (hv : v / St.L = κ) :
    padOf s T i v = padOf s' T i v := by
  simp only [padOf]
  rw [← hA.v3 i v hv]
  rcases h3 : s.v3 i v with _ | M
  · rfl
  · have hvt : Voted s i v := Or.inr (by simp [h3])
    have hd : digOf s T i v M = digOf s' T i v M := by simp only [digOf, hv, hA.tabs i v hv hvt]
    rw [hA.locks v hv ⟨i, hvt⟩]
    cases s'.locks v <;> simp [hd]

theorem padPoint_congr (hA : AgreeK κ s s') (T : PTab St) (i : Fin St.N) {v : ℕ} (hv : v / St.L = κ) :
    padPoint s T i v = padPoint s' T i v := by
  simp only [padPoint]
  rw [← hA.v3 i v hv]
  rcases h3 : s.v3 i v with _ | M
  · rfl
  · have hvt : Voted s i v := Or.inr (by simp [h3])
    have hd : digOf s T i v M = digOf s' T i v M := by simp only [digOf, hv, hA.tabs i v hv hvt]
    rw [hA.locks v hv ⟨i, hvt⟩]
    cases s'.locks v <;> simp [hd]

theorem targetPending_congr (hA : AgreeK κ s s') (T : PTab St) (z : GIn St) :
    TargetPending St κ s T z ↔ TargetPending St κ s' T z := by
  simp only [TargetPending]
  constructor
  · rintro ⟨i, v, M, hv, hi, h3, ho, hp⟩
    exact ⟨i, v, M, hv, hi, (hA.v3 i v hv) ▸ h3, fun h => ho ((opened_congr fun j => hA.v3 j v hv) M |>.2 h),
      (padPoint_congr hA T i hv) ▸ hp⟩
  · rintro ⟨i, v, M, hv, hi, h3, ho, hp⟩
    exact ⟨i, v, M, hv, hi, (hA.v3 i v hv).symm ▸ h3, fun h => ho ((opened_congr fun j => hA.v3 j v hv) M |>.1 h),
      (padPoint_congr hA T i hv).symm ▸ hp⟩

theorem slotView_congr (a : Rho × Mat) (hA : AgreeK κ s s') (T : PTab St) (n : ℕ) :
    slotView a κ s T n = slotView a κ s' T n := by
  have e : (fun p : ℕ × Core.Binding => p.1 / St.L = κ ∧ ∃ m : Fin St.L, (m : ℕ) = n ∧ bindingOf a s T p.1 = some (m, p.2)) =
      (fun p => p.1 / St.L = κ ∧ ∃ m : Fin St.L, (m : ℕ) = n ∧ bindingOf a s' T p.1 = some (m, p.2)) := by
    funext p; apply propext; constructor
    · rintro ⟨hv, m, hm, hb⟩; exact ⟨hv, m, hm, (bindingOf_congr a hA T hv) ▸ hb⟩
    · rintro ⟨hv, m, hm, hb⟩; exact ⟨hv, m, hm, (bindingOf_congr a hA T hv).symm ▸ hb⟩
  simp only [slotView, e]

theorem slotView_view {a : Rho × Mat} {T : PTab St} {n : ℕ} {p : ℕ × Core.Binding}
    (h : slotView a κ s T n = some p) : p.1 / St.L = κ := by
  simp only [slotView] at h
  split_ifs at h with hx
  have e := Option.some.inj h
  have hs := Classical.choose_spec hx
  rw [e] at hs
  exact hs.1

/-- **The notes read only the records of the target key.** -/
theorem absParts_congr (a : Rho × Mat) (b : Pair) (hA : AgreeK κ s s') (T : PTab St) :
    extraOf St a κ b s T = extraOf St a κ b s' T ∧ coreOf St a κ b s T = coreOf St a κ b s' T ∧
      gtabOf St κ s T = gtabOf St κ s' T := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [extraOf]
    congr 1
    · funext v; split_ifs with hv
      · rw [bindingOf_congr a hA T hv, hA.keys, hA.nonces]
        simp only [opened_congr fun j => hA.v3 j v hv]
      · rfl
    · funext i v; split_ifs with hv
      · rw [hA.v3 i v hv.1, bindingOf_congr a hA T hv.1, padOf_congr hA T i hv.1, hA.keys, hA.nonces]
        simp only [opened_congr fun j => hA.v3 j v hv.1]
      · rfl
  · have hslot := slotView_congr a hA T
    have hop : ∀ n, (∃ p, slotView a κ s' T n = some p ∧ Opened s p.1 (St.block (p.1 / St.L) p.2.msg)) ↔
        (∃ p, slotView a κ s' T n = some p ∧ Opened s' p.1 (St.block (p.1 / St.L) p.2.msg)) := fun n => by
      constructor
      · rintro ⟨p, hp, ho⟩; exact ⟨p, hp, (opened_congr fun j => hA.v3 j p.1 (slotView_view hp)) _ |>.1 ho⟩
      · rintro ⟨p, hp, ho⟩; exact ⟨p, hp, (opened_congr fun j => hA.v3 j p.1 (slotView_view hp)) _ |>.2 ho⟩
    simp only [coreOf, hA.keys, hA.nonces, hslot, hop]
  · funext z; simp only [gtabOf, targetPending_congr hA T z]
end Freshet.Views
