import LowerBounds.Reject.Talk.Block.Witness.Bits
/-! # A block that uses all its attempts

In the first round each party sends its offers, one bit for each attempt. The first attempt that all parties offer is
the one to release. In the second round each party says whether it keeps that attempt, and the block passes if all do. -/
noncomputable section
namespace LowerBounds.Reject.Talk.Block
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State)
open scoped ENNReal NNReal

variable {T R n J : ℕ} {D Ω : Type} [MeasurableSpace D] [MeasurableSpace Ω]

/-- The first attempt that all parties offer. -/
def first (b : Fin T → Fin J → Bool) : Option (Fin J) :=
  if h : ({l | ∀ i, b i l = true} : Finset (Fin J)).Nonempty then some (Finset.min' _ h) else none

theorem first_eq {b : Fin T → Fin J → Bool} {k : Fin J} :
    first b = some k ↔ (∀ i, b i k = true) ∧ ∀ l, l < k → ¬∀ i, b i l = true := by
  unfold first
  split_ifs with h
  · rw [Option.some.injEq, Finset.min'_eq_iff]
    simp only [mem_filter, mem_univ, true_and]
    exact and_congr_right fun _ => forall_congr' fun l => by rw [← not_le, not_imp_not]
  · simp only [false_iff, not_and]
    exact fun hk => (h ⟨k, by simpa using hk⟩).elim

/-- The message at turn `t` of a transcript. -/
def entry (tr : List (Fin J → Bool)) (t : ℕ) : Fin J → Bool := tr.reverse.getD t fun _ => false

/-- The first `t` messages of the sequence `m`, the newest first. -/
def log (m : ℕ → Fin J → Bool) (t : ℕ) : List (Fin J → Bool) := ((List.range t).map m).reverse

theorem log_succ (m : ℕ → Fin J → Bool) (t : ℕ) : log m (t + 1) = m t :: log m t := by simp [log, List.range_succ]

theorem length_log (m : ℕ → Fin J → Bool) (t : ℕ) : (log m t).length = t := by simp [log]

theorem entry_log (m : ℕ → Fin J → Bool) {t i : ℕ} (h : i < t) : entry (log m t) i = m i := by
  simp [entry, log, List.getD_eq_getElem?_getD, h]

/-- The passing transcript with the offers `b`. -/
def full (b : Fin T → Fin J → Bool) : List (Fin J → Bool) :=
  log (fun t => if h : t < T then b ⟨t, h⟩ else fun _ => true) (2 * T)

theorem entry_full (b : Fin T → Fin J → Bool) : (fun i : Fin T => entry (full b) i) = b := by
  funext i; rw [full, entry_log _ (by omega), dif_pos i.2]

variable (S : Setting T R n J D Ω) (g : ℝ)

/-- Whether party `j` keeps the attempt to release. -/
def confirm (j : Fin T) (d : D) (h : Hold R n ((Fin J → Vec R n) × (Fin J → ℝ))) : Option (Fin J) → Bool
  | none => false
  | some k => decide (h.2.2 k ≤ cut S g j d k (h.1.1, h.2.1 k))

/-- The block with offers. -/
def offers : Plain T R n J D ((Fin J → Vec R n) × (Fin J → ℝ)) (Fin J → Bool) where
  data := S.data
  chal := S.chal
  width := S.width
  share := S.share
  spread := S.spread
  coins := bag S
  next _ tr := if h : tr.length < 2 * T then some ⟨tr.length % T, Nat.mod_lt _ (by omega)⟩ else none
  send j d tr h := if tr.length < T then bits S g j d h else fun _ => confirm S g j d h (first fun i : Fin T => entry tr i)
  verdict _ tr := if ∀ i : Fin T, entry tr (T + i) = fun _ => true then first fun i : Fin T => entry tr i else none

/-- The message at turn `t` of the run. -/
def said (d : D) (x : Fin T → Hold R n ((Fin J → Vec R n) × (Fin J → ℝ))) (t : ℕ) : Fin J → Bool :=
  if h : t < T then bits S g ⟨t, h⟩ d (x ⟨t, h⟩) else if h : t - T < T then
    fun _ => confirm S g ⟨t - T, h⟩ d (x ⟨t - T, h⟩) (first fun i => bits S g i d (x i)) else fun _ => false

variable {S g}

theorem entry_said (d : D) (x : Fin T → Hold R n ((Fin J → Vec R n) × (Fin J → ℝ))) {t : ℕ} (ht : T ≤ t) :
    (fun i : Fin T => entry (log (said S g d x) t) i) = fun i => bits S g i d (x i) := by
  funext i; rw [entry_log _ (by omega), said, dif_pos i.2]

theorem run_offers (d : D) (x : Fin T → Hold R n ((Fin J → Vec R n) × (Fin J → ℝ))) (t : ℕ) :
    (offers S g).run d x t = log (said S g d x) (min t (2 * T)) := by
  induction t with
  | zero => simp [Plain.run, log]
  | succ t ih =>
    by_cases ht : t < 2 * T
    · rw [min_eq_left ht.le] at ih
      have hT : 0 < T := by omega
      have e : (offers S g).next d ((offers S g).run d x t) = some ⟨t % T, Nat.mod_lt _ hT⟩ := by
        rw [ih]; simp only [offers, length_log]; rw [dif_pos ht]
      rw [Plain.run_some e, ih, min_eq_left (by omega), log_succ]
      congr 1
      simp only [offers, length_log, said]
      by_cases h1 : t < T
      · simp only [if_pos h1, dif_pos h1, Nat.mod_eq_of_lt h1]
      · have h2 : t - T < T := by omega
        have h3 : t % T = t - T := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h2]
        simp only [if_neg h1, dif_neg h1, dif_pos h2, h3, entry_said d x (not_lt.1 h1)]
    · rw [min_eq_right (by omega)] at ih ⊢
      have e : (offers S g).next d ((offers S g).run d x t) = none := by
        rw [ih]; simp only [offers, length_log]; rw [dif_neg (lt_irrefl _)]
      rw [Plain.run_none e, ih]

theorem passes_offers (d : D) (x : Fin T → Hold R n ((Fin J → Vec R n) × (Fin J → ℝ))) (tr : List (Fin J → Bool))
    (k : Fin J) : (offers S g).Passes d x tr k ↔ (tr = full (fun i : Fin T => entry tr i) ∧ first (fun i : Fin T => entry tr i) = some k) ∧
      ∀ i, x i ∈ side S g i d k (entry tr i) := by
  have hs : ∀ i : Fin T, said S g d x (T + i) = fun _ => confirm S g i d (x i) (first fun i => bits S g i d (x i)) :=
    fun i => by
      have h2 : T + i - T < T := by omega
      rw [said, dif_neg (by omega), dif_pos h2]; simp
  have key : (∀ i : Fin T, said S g d x (T + i) = fun _ => true) →
      log (said S g d x) (2 * T) = full fun i => bits S g i d (x i) := fun h => by
    unfold full log
    congr 1
    refine List.map_congr_left fun t ht => ?_
    have ht := List.mem_range.1 ht
    split_ifs with h1
    · rw [said, dif_pos h1]
    · have := h ⟨t - T, by omega⟩
      rwa [show T + (t - T) = t by omega] at this
  constructor
  · rintro ⟨⟨t, rfl⟩, h1, h2⟩
    rw [run_offers] at h1 h2 ⊢
    have ht : min t (2 * T) = 2 * T := by
      by_contra hne
      simp only [offers, length_log] at h1
      rw [dif_pos (by omega)] at h1; cases h1
    rw [ht] at h2 ⊢
    simp only [offers] at h2
    split_ifs at h2 with h3
    have h4 : ∀ i : Fin T, said S g d x (T + i) = fun _ => true := fun i => by rw [← h3 i, entry_log _ (by omega)]
    have h5 := entry_said (S := S) (g := g) d x (t := 2 * T) (by omega)
    rw [h5] at h2 ⊢
    refine ⟨⟨key h4, h2⟩, fun i => ⟨(congrFun h5 i).symm, ?_⟩⟩
    have := congrFun ((hs i).symm.trans (h4 i)) k
    rw [h2] at this
    exact of_decide_eq_true this
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h5 : (fun i : Fin T => entry tr i) = fun i => bits S g i d (x i) := funext fun i => (h3 i).1.symm
    have h4 : ∀ i : Fin T, said S g d x (T + i) = fun _ => true := fun i => by
      rw [hs i, ← h5, h2]; exact funext fun _ => decide_eq_true (h3 i).2
    have h6 : log (said S g d x) (2 * T) = tr := by rw [key h4, ← h5, ← h1]
    refine ⟨⟨2 * T, by rw [run_offers, min_self, h6]⟩, ?_, ?_⟩
    · simp only [offers, ← h6, length_log]; rw [dif_neg (lt_irrefl _)]
    · simp only [offers]
      rw [if_pos fun i => by rw [← h6, entry_log _ (by omega), h4 i], h2]

theorem ok_offers (hS : S.Ok) : (offers S g).Ok := by
  refine ⟨⟨hS.1, fun j => inferInstanceAs (IsProbabilityMeasure (bag S j)), hS.2.2⟩,
    fun tr a => by simp only [offers]; exact MeasurableSet.const _,
    fun tr a => by simp only [offers]; exact MeasurableSet.const _, fun j tr m => ?_⟩
  simp only [offers]
  split_ifs
  · exact measurableSet_bits j hS m
  · cases first fun i : Fin T => entry tr i with
    | none => exact MeasurableSet.const ((fun _ => false) = m)
    | some k =>
      have h := measurableSet_keep (g := g) j k hS
      have hm : Measurable fun p : D × Hold R n ((Fin J → Vec R n) × (Fin J → ℝ)) =>
          confirm S g j p.1 p.2 (some k) := measurable_to_bool (by convert h using 1; ext p; simp [confirm])
      exact hm (MeasurableSet.of_discrete (s := {a : Bool | (fun _ => a) = m}))

theorem pieces_offers : Pieces (offers S g) := ⟨fun _ => Measure.pi fun _ => uniform, fun _ => ⟨inferInstance, rfl⟩⟩

end LowerBounds.Reject.Talk.Block
