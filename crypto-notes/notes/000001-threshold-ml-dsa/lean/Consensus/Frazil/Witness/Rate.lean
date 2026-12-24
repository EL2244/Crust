import Consensus.Frazil.Proof.Rate
/-! # Logs at fixed values

The gain is 2.5 attempts, the cap 216, and lag and deadline are 0.5 s. Batches have 72, 72 and 18 attempts, and then a
last size. -/
noncomputable section
namespace Consensus.Frazil.Rate.Witness

def table (last : ℝ) : Sizes := ⟨2.5, 216, 0.5, 0.5, 1, fun r => if r < 2 then 72 else if r = 2 then 18 else last⟩
theorem table_ok {x : ℝ} (h : 0 ≤ x) : (table x).Ok :=
  ⟨by norm_num [table], by norm_num [table], by norm_num [table], fun r => by
    simp only [table]; split_ifs <;> first | exact h | norm_num⟩

def Each (z : Sizes) (μ : ℝ) : ℝ → Log → Prop
  | _, [] => True
  | c, (_, .gain h) :: l => Each z μ (step z c (.gain h)) l
  | c, (_, .batch r) :: l => z.size r ≤ c - μ ∧ Each z μ (step z c (.batch r)) l
theorem each_iff (z : Sizes) (μ c : ℝ) (l : Log) : Each z μ c l ↔ ∀ before t r after,
    l = before ++ (t, .batch r) :: after → z.size r ≤ before.foldl (fun c x => step z c x.2) c - μ := by
  induction l generalizing c with
  | nil => simp [Each]
  | cons x l ih =>
    obtain ⟨t, x⟩ := x
    have tail : (∀ before t' r after, (t, x) :: l = before ++ (t', .batch r) :: after →
        z.size r ≤ before.foldl (fun c x => step z c x.2) c - μ) ↔ (∀ r, x = .batch r → z.size r ≤ c - μ) ∧
        Each z μ (step z c x) l := by
      rw [ih]
      refine ⟨fun h => ⟨fun r e => h [] t r l (by simp [e]), fun b t' r a e => h ((t, x) :: b) t' r a (by simp [e])⟩,
        fun h b t' r a e => ?_⟩
      cases b with
      | nil => exact h.1 r (by simp at e; exact e.1.2)
      | cons y b =>
        obtain ⟨rfl, e'⟩ := List.cons.inj e
        exact h.2 b t' r a e'
    rw [tail]
    cases x <;> simp [Each]
theorem covers_iff (z : Sizes) (μ : ℝ) (l : Log) : Covers z μ l ↔ Each z μ z.g₀ l := (each_iff z μ _ l).symm

/-- The coordinator sends its first batch just before it sees height 25, and its last one just after it sees height 50. -/
def lead : Log := [(0, .batch 0), (0.1, .gain 25), (1, .batch 1), (2, .batch 2), (3.5, .gain 50), (3.6, .batch 3)]
/-- The place sees height 25 at the cap, and height 50 after the last request. -/
def place : Log := [(0.05, .gain 25), (0.2, .batch 0), (1.1, .batch 1), (2.1, .batch 2), (3.7, .batch 3), (3.9, .gain 50)]
theorem timely (x : ℝ) : Timely (table x) lead place where
  ordered := by norm_num [lead, place]
  once := by simp [lead, place]
  sent := by simp [lead, place, table]; rintro v r (h | h | h | h) <;> obtain ⟨rfl, rfl⟩ := h <;> norm_num
  seen := by simp [lead, place, table]; rintro t h (e | e) <;> obtain ⟨rfl, rfl⟩ := e <;> norm_num [abs_le]
theorem apart (x : ℝ) : ∀ t h t' h', (t, Act.gain h) ∈ lead → (t', Act.gain h') ∈ lead → h ≠ h' →
    (table x).τ + (table x).δ < |t - t'| := by
  simp [lead, table]
  rintro t h t' h' (e | e) (e' | e') <;> obtain ⟨rfl, rfl⟩ := e <;> obtain ⟨rfl, rfl⟩ := e' <;> norm_num [lt_abs]

/-- Witness: at these values two logs meet all premises of `One`, and the count of the place is exactly the size
of the last batch when its request comes. -/
theorem met : (table 54).Ok ∧ Timely (table 54) lead place ∧
    (∀ t h t' h', (t, Act.gain h) ∈ lead → (t', Act.gain h') ∈ lead → h ≠ h' → (table 54).τ + (table 54).δ < |t - t'|) ∧
    Covers (table 54) (2 * (table 54).g) lead ∧ count (table 54) (place.take 4) = 54 :=
  ⟨table_ok (by norm_num), timely _, apart _, by norm_num [covers_iff, Each, lead, step, table],
    by norm_num [count, place, step, table]⟩

/-- Control: on the same logs, with the margin 4 in place of 2g = 5, the coordinator starts a batch of 55 that the count of
the place does not cover. -/
theorem smallMargin : (table 55).Ok ∧ Timely (table 55) lead place ∧
    (∀ t h t' h', (t, Act.gain h) ∈ lead → (t', Act.gain h') ∈ lead → h ≠ h' → (table 55).τ + (table 55).δ < |t - t'|) ∧
    Covers (table 55) 4 lead ∧ ¬ Covers (table 55) 0 place :=
  ⟨table_ok (by norm_num), timely _, apart _, by norm_num [covers_iff, Each, lead, step, table],
    by norm_num [covers_iff, Each, place, step, table]⟩

def closeLead : Log :=
  [(0, .batch 0), (0, .gain 7), (0.9, .gain 14), (1, .batch 1), (1.2, .batch 2), (1.8, .gain 21), (1.8, .batch 3)]
def closePlace : Log :=
  [(0, .gain 7), (0.45, .gain 14), (0.5, .batch 0), (1.1, .batch 1), (1.3, .batch 2), (1.9, .batch 3), (2.3, .gain 21)]
/-- Control: if heights of the coordinator are seen 0.9 s apart, more than τ but less than τ + δ, the margin 2g fails. -/
theorem closeHeights : (table 56).Ok ∧ Timely (table 56) closeLead closePlace ∧
    Covers (table 56) (2 * (table 56).g) closeLead ∧ ¬ Covers (table 56) 0 closePlace := by
  refine ⟨table_ok (by norm_num), ⟨by norm_num [closeLead, closePlace], by simp [closeLead, closePlace], ?_, ?_⟩,
    by norm_num [covers_iff, Each, closeLead, step, table], by norm_num [covers_iff, Each, closePlace, step, table]⟩
  · simp [closeLead, closePlace, table]; rintro v r (h | h | h | h) <;> obtain ⟨rfl, rfl⟩ := h <;> norm_num
  · simp [closeLead, closePlace, table]; rintro t h (e | e | e) <;> obtain ⟨rfl, rfl⟩ := e <;> norm_num [abs_le]

/-- Witness: on the same logs, with m = 2 and a last batch of 51, all premises of the claim for m heights hold. -/
theorem metTwo : let z : Sizes := { table 51 with m := 2 }
    z.Ok ∧ Timely z closeLead closePlace ∧ (∀ a, window z closeLead a ≤ z.m) ∧ Covers z (2 * z.m * z.g) closeLead := by
  have t := closeHeights.2.1
  refine ⟨table_ok (x := 51) (by norm_num), ⟨t.ordered, t.once, t.sent, t.seen⟩, fun a => ?_,
    by norm_num [covers_iff, Each, closeLead, step, table]⟩
  by_cases h : a ≤ 0
  · refine (window_le t.once.1 {7, 14} fun s k m _ up => ?_).trans (by simp)
    simp only [table] at up
    simp [closeLead] at m
    rcases m with e | e | e <;> obtain ⟨rfl, rfl⟩ := e
    · simp
    · simp
    · exfalso; linarith
  · refine (window_le t.once.1 {14, 21} fun s k m down _ => ?_).trans (by simp)
    simp [closeLead] at m
    rcases m with e | e | e <;> obtain ⟨rfl, rfl⟩ := e
    · exact absurd down h
    · simp
    · simp

def slowLead : Log :=
  [(0, .batch 0), (0.1, .gain 25), (3.5, .gain 50), (4, .batch 1), (5, .batch 2), (6.9, .gain 75), (7, .batch 3)]
def slowPlace : Log :=
  [(0.05, .gain 25), (3.5, .gain 50), (3.6, .batch 0), (4.1, .batch 1), (5.1, .batch 2), (7.1, .batch 3), (7.3, .gain 75)]
/-- Control: if one request takes 3.6 s in place of δ, while logs are in order, headers are seen within τ and heights lie
over 3 s apart, the margin 2g fails. -/
theorem slowRequest : (slowLead.Pairwise (·.1 ≤ ·.1) ∧ slowPlace.Pairwise (·.1 ≤ ·.1)) ∧
    (∀ v r, (v, Act.batch r) ∈ slowPlace → ∃ u, (u, Act.batch r) ∈ slowLead ∧ u ≤ v ∧ v ≤ u + 3.6) ∧
    (∀ t h, (t, Act.gain h) ∈ slowLead → ∃ s, (s, Act.gain h) ∈ slowPlace ∧ |s - t| ≤ 0.5) ∧
    Covers (table 56) (2 * (table 56).g) slowLead ∧ ¬ Covers (table 56) 0 slowPlace := by
  refine ⟨by norm_num [slowLead, slowPlace], ?_, ?_, by norm_num [covers_iff, Each, slowLead, step, table],
    by norm_num [covers_iff, Each, slowPlace, step, table]⟩
  · simp [slowLead, slowPlace]; rintro v r (h | h | h | h) <;> obtain ⟨rfl, rfl⟩ := h <;> norm_num
  · simp [slowLead, slowPlace]; rintro t h (e | e | e) <;> obtain ⟨rfl, rfl⟩ := e <;> norm_num [abs_le]

/-- The premise of the claim on m, for line 0 of N. -/
def Steady (N : ℕ) (l : Log) : Prop := (l.map (·.2)).Nodup ∧
  ∀ t h, (t, Act.gain h) ∈ l → h % N = 0 ∧ h / 7.5 ≤ t ∧ t ≤ h / 7.5 + 0.5
/-- Witness: under the reading of the claim on m, two heights fall into one window among seven and among ten, and three
among four, so these values of m cannot be lowered. -/
theorem attained : (∃ l, Steady 7 l ∧ window (table 0) l 0.5 = 2) ∧ (∃ l, Steady 10 l ∧ window (table 0) l 0.5 = 2) ∧
    ∃ l, Steady 4 l ∧ window (table 0) l 0.5 = 3 := by
  refine ⟨⟨[(0.5, .gain 0), (1, .gain 7)], ⟨by simp, ?_⟩, by norm_num [window, table, List.countP_cons]⟩,
    ⟨[(0.5, .gain 0), (1.4, .gain 10)], ⟨by simp, ?_⟩, by norm_num [window, table, List.countP_cons]⟩,
    ⟨[(0.5, .gain 0), (0.6, .gain 4), (1.1, .gain 8)], ⟨by simp, ?_⟩, by norm_num [window, table, List.countP_cons]⟩⟩
  · simp; rintro t h (e | e) <;> obtain ⟨rfl, rfl⟩ := e <;> norm_num
  · simp; rintro t h (e | e) <;> obtain ⟨rfl, rfl⟩ := e <;> norm_num
  · simp; rintro t h (e | e | e) <;> obtain ⟨rfl, rfl⟩ := e <;> norm_num

end Consensus.Frazil.Rate.Witness
