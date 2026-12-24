import LowerBounds.Reject.Talk.Calls.Held.Statement
import LowerBounds.Reject.Talk.Calls.Proof.Paste
import LowerBounds.Reject.Talk.Calls.Witness.Grouped
import LowerBounds.Reject.Talk.Witness.Mldsa
/-! # Eight pairs whose calls hold the terms

Seventeen parties form eight pairs and one single party. The call of each pair holds a key part and a piece, and its two
parties hold none. So nine signers remain, and each says in turn whether the local cut keeps its term. -/
noncomputable section
namespace LowerBounds.Reject.Talk.Held
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State hell negacyclic width65)
open scoped ENNReal

variable {D : Type} [MeasurableSpace D]

/-- The deviations of a key part on the two blocks. -/
def hard (r : Fin 11) : ℝ := if r.val < 5 then 6.3 else 1.41

/-- The parties `2c` and `2c + 1`. -/
def pair (c : Fin 8) : Finset (Fin 17) := {j | j.val / 2 = c.val}

/-- The distribution of one of the nine terms. -/
def law : Measure (State 11 256) := gaussState (fun r => hard r ^ 2) fun r => 1 / ((9 : ℕ) : ℝ) * width65 r ^ 2

instance : IsProbabilityMeasure law := by unfold law gaussState; infer_instance

/-- The calls of the eight pairs, and then party 16, say in turn whether they keep their terms. -/
def pairs (data : Measure D) (c : D → Fin 256 → ℤ) (keep : D → State 11 256 → ℝ) : Held 17 11 256 1 D ℝ Bool (Fin 8) ℝ where
  data := data
  chal d _ := negacyclic (c d)
  width := width65
  share j _ := if j = 16 then 1 / ((9 : ℕ) : ℝ) else 0
  spread j r := if j = 16 then hard r else 0
  coins _ := uniform
  tape _ := law.prod uniform
  next _ l := if l = yes 17 l.length then
    if h : l.length < 8 then some (.out ⟨_, h⟩ (pair ⟨_, h⟩) none) else if l.length = 8 then some (.say 16) else none
    else none
  send _ d _ h := decide (h.2 ≤ keep d h.1)
  answer _ _ d _ _ γ := decide (γ.2 ≤ keep d γ.1)
  verdict _ l := if l = yes 17 9 then some 0 else none
  callShare _ _ := 1 / ((9 : ℕ) : ℝ)
  callSpread _ := hard
  parties := pair

variable {data : Measure D} {c : D → Fin 256 → ℤ} {keep : D → State 11 256 → ℝ}

theorem pairs_next {d : D} {l : Log 17 Bool} {a : Turn 17 (Fin 8)} (h : (pairs data c keep).next d l = some a) :
    a = .say 16 ∨ ∃ b, a = .out b (pair b) none := by
  simp only [pairs] at h
  split_ifs at h <;> cases h
  exacts [.inr ⟨_, rfl⟩, .inl rfl]

theorem pairs_public {d : D} {x : Fin 17 → Hold 11 256 ℝ} {γ : Fin 8 → State 11 256 × ℝ} {l : Log 17 Bool}
    (h : (pairs data c keep).toCalls.Reach d x γ l) : ∀ e ∈ l, e.1 = none := by
  induction l with
  | nil => simp
  | cons e l ih =>
    obtain ⟨h1, a, h2, rfl⟩ := h
    refine List.forall_mem_cons.2 ⟨?_, ih h1⟩
    rcases pairs_next h2 with rfl | ⟨b, rfl⟩ <;> rfl

theorem reach_yes {d : D} {x : Fin 17 → Hold 11 256 ℝ} {γ : Fin 8 → State 11 256 × ℝ} {s : ℕ} (hs : s ≤ 8) :
    (pairs data c keep).toCalls.Reach d x γ (yes 17 s) ↔ ∀ b : Fin 8, b.val < s → (γ b).2 ≤ keep d (γ b).1 := by
  induction s with
  | zero => exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => trivial⟩
  | succ s ih =>
    have e : (pairs data c keep).next d (see ∅ (yes 17 s)) = some (.out ⟨s, hs⟩ (pair ⟨s, hs⟩) none) := by
      have hl : (yes 17 s).length = s := by simp [yes]
      rw [see_yes]
      simp only [pairs, hl, if_true]
      rw [dif_pos (show s < 8 from hs)]
    change _ ∧ (∃ a, (pairs data c keep).next d (see ∅ (yes 17 s)) = some a ∧ _ = (none, some true)) ↔ _
    rw [e]
    simp only [Option.some.injEq, exists_eq_left', Calls.entry, Prod.mk.injEq, true_and]
    change (pairs data c keep).toCalls.Reach d x γ (yes 17 s) ∧ decide ((γ ⟨s, hs⟩).2 ≤ keep d (γ ⟨s, hs⟩).1) = true ↔ _
    rw [ih (by omega), decide_eq_true_eq]
    refine ⟨fun ⟨h1, h2⟩ b hb => ?_, fun h => ⟨fun b hb => h b (by omega), h _ (Nat.lt_succ_self s)⟩⟩
    rcases (Nat.lt_succ_iff.1 hb).eq_or_lt with e | e
    · obtain rfl : b = ⟨s, hs⟩ := Fin.ext e
      exact h2
    · exact h1 b e

theorem pairs_passes {d : D} {x : Fin 17 → Hold 11 256 ℝ} {γ : Fin 8 → State 11 256 × ℝ} {l : Log 17 Bool} {k : Fin 1} :
    (pairs data c keep).Passes d x γ l k ↔
      l = yes 17 9 ∧ (x 16).2 ≤ keep d (x 16).1 ∧ ∀ b, (γ b).2 ≤ keep d (γ b).1 := by
  have e : (pairs data c keep).toCalls.Reach d x γ (yes 17 9) ↔
      (x 16).2 ≤ keep d (x 16).1 ∧ ∀ b, (γ b).2 ≤ keep d (γ b).1 := by
    have e : (pairs data c keep).next d (see ∅ (yes 17 8)) = some (.say 16) := by rw [see_yes]; simp [pairs, yes]
    change _ ∧ (∃ a, (pairs data c keep).next d (see ∅ (yes 17 8)) = some a ∧ _ = (none, some true)) ↔ _
    rw [e]
    simp only [Option.some.injEq, exists_eq_left', Calls.entry, Prod.mk.injEq, true_and]
    change (pairs data c keep).toCalls.Reach d x γ (yes 17 8) ∧ decide ((x 16).2 ≤ keep d (x 16).1) = true ↔ _
    rw [reach_yes le_rfl, decide_eq_true_eq]
    exact ⟨fun h => ⟨h.2, fun b => h.1 b b.2⟩, fun h => ⟨fun b _ => h.2 b, h.1⟩⟩
  rw [Calls.Passes, Calls.reach_iff]
  constructor
  · rintro ⟨h1, -, h2⟩
    rw [see_public _ (pairs_public h1)] at h2
    obtain rfl : l = yes 17 9 := by
      by_contra hl
      simp [pairs, hl] at h2
    exact ⟨rfl, e.1 h1⟩
  · rintro ⟨rfl, h⟩
    refine ⟨e.2 h, ?_, ?_⟩ <;> rw [see_yes] <;> simp [pairs, yes, Subsingleton.elim k 0]

theorem ok_pairs [IsProbabilityMeasure data] (hm : Measurable c) (hk : Measurable fun p : D × State 11 256 => keep p.1 p.2) :
    (pairs data c keep).Ok := by
  have h : ∀ m : Bool, MeasurableSet {p : D × State 11 256 × ℝ | decide (p.2.2 ≤ keep p.1 p.2.1) = m} := fun m => by
    have h : MeasurableSet {p : D × State 11 256 × ℝ | p.2.2 ≤ keep p.1 p.2.1} :=
      measurableSet_le measurable_snd.snd (hk.comp (measurable_fst.prodMk measurable_snd.fst))
    cases m
    · convert h.compl using 1
      ext p; simp
    · convert h using 1
      ext p; simp
  refine ⟨⟨ok_setting65 (T := 17) (data := data) (ρ₁ := 0) (ρ₂ := 0) hm,
    fun _ => inferInstanceAs (IsProbabilityMeasure (law.prod uniform)),
    fun _ _ => by simp only [pairs]; exact MeasurableSet.const _,
    fun l a => MeasurableSet.const ((if l = yes 17 9 then some 0 else none) = a), fun _ _ m => h m, fun _ _ _ m =>
      (measurable_fst.prodMk measurable_snd.snd) (h m)⟩, ⟨fun _ => uniform, fun _ => ⟨inferInstance, rfl⟩⟩, ?_⟩
  rintro b i ⟨d, x, γ, t, l', S, o, -, h1, h2⟩
  rcases pairs_next h1 with h3 | ⟨b', h3⟩ <;> cases h3
  exact h2.resolve_right (by simp)

theorem reach_top : (pairs data c keep).reach 16 = {none} := by
  ext e; cases e with
  | none => simp [reach]
  | some b => have := b.2; simp [reach, pairs, pair]; omega

theorem reach_pair {j : Fin 17} {b : Fin 8} (h : j ∈ pair b) : (pairs data c keep).reach j = {none, some b} := by
  have h' : j.val / 2 = b.val := by simpa [pair] using h
  ext e; cases e with
  | none => simp [reach]
  | some a =>
    simp only [reach, pairs, pair, h', mem_filter, mem_univ, true_and, Option.mem_def, Option.some.injEq, forall_eq',
      mem_insert, reduceCtorEq, mem_singleton, false_or]
    exact ⟨fun e => Fin.ext e.symm, fun e => e ▸ rfl⟩

theorem cases_party (j : Fin 17) : j = 16 ∨ j ≠ 16 ∧ ∃ b, j ∈ pair b := by revert j; decide

theorem hard_pos (r : Fin 11) : 0 < hard r := by unfold hard; split_ifs <;> norm_num

theorem width_pos (r : Fin 11) : 0 < width65 r := by unfold width65; split_ifs <;> norm_num

/-- Each pair of sums has the distribution of one of nine equal terms. -/
theorem sums_pairs : (pairs data c keep).sums =
    { (pairs data c keep).toSetting with share := fun _ _ => 1 / ((9 : ℕ) : ℝ), spread := fun _ => hard } := by
  have h1 : (pairs data c keep).sums.share = fun _ _ => 1 / ((9 : ℕ) : ℝ) := by
    funext j r; simp only [sums]
    rcases cases_party j with rfl | ⟨hj, b, hb⟩
    · rw [reach_top]; simp [pairs]
    · rw [reach_pair hb]; simp [pairs, hj]
  have h2 : (pairs data c keep).sums.spread = fun _ => hard := by
    funext j r; simp only [sums]
    rcases cases_party j with rfl | ⟨hj, b, hb⟩
    · rw [reach_top]; simp [pairs, keyVar, (hard_pos r).le]
    · rw [reach_pair hb]; simp [pairs, keyVar, hj, (hard_pos r).le]
  rw [← h1, ← h2]; rfl

theorem fit_top (s : State 11 256) (f : Option (Fin 8) → State 11 256) : (pairs data c keep).fit 16 s f none = s := by
  unfold fit
  rw [if_pos (by simp), reach_top]
  ext rk
  · have := (hard_pos rk.1).ne'
    simp [pairs, keyVar, this]
  · have := (width_pos rk.1).ne'
    simp [pairs, pieceVar, this]

theorem fit_pair {j : Fin 17} {b : Fin 8} (hj : j ≠ 16) (h : j ∈ pair b) (s : State 11 256)
    {f : Option (Fin 8) → State 11 256} (hf : f none = 0) : (pairs data c keep).fit j s f (some b) = s := by
  unfold fit
  rw [if_pos (by simpa [pairs] using h), reach_pair h]
  ext rk
  · have := (hard_pos rk.1).ne'
    simp [pairs, keyVar, hj, hf, this]
  · have := (width_pos rk.1).ne'
    simp [pairs, pieceVar, hj, hf, this]

end LowerBounds.Reject.Talk.Held
