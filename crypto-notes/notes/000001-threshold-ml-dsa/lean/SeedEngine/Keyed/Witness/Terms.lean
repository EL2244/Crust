import SeedEngine.Keyed.Witness.Reads
import SeedEngine.Keyed.Proof.Streams
/-! # From keys to streams: the terms are needed, and labels must name their keys -/
noncomputable section
namespace SeedEngine.Keyed.Witness
open Common Finset Function Classical Setting Keyed.Proof
open scoped ENNReal
variable {G : Setting} [G.Chosen] {K : G.Keying} (X : G.Profile) {S : Finset G.Sets}

section Means
variable {L : Type} {Y : L → Type} [Fintype L] [∀ l, Fintype (Y l)] [∀ l, Nonempty (Y l)]

theorem mean_at [i : Fintype ((l : L) → Y l)] (c : L) (φ : Y c → ℝ≥0∞) :
    mean (unif ((l : L) → Y l)) (fun g => φ (g c)) = mean (unif (Y c)) φ := by
  obtain rfl : i = Pi.instFintype := Subsingleton.elim _ _
  rw [mean_fill c]; simp only [update_self, mean_const]

theorem mean_two [i : Fintype ((l : L) → Y l)] {c c' : L} (h : c' ≠ c) (φ : Y c → Y c' → ℝ≥0∞) :
    mean (unif ((l : L) → Y l)) (fun g => φ (g c) (g c')) = mean (unif (Y c)) fun a => mean (unif (Y c')) (φ a) := by
  obtain rfl : i = Pi.instFintype := Subsingleton.elim _ _
  rw [mean_fill c]; simp only [update_self, update_of_ne h]
  exact mean_congr _ fun a _ => mean_at c' (φ a)

theorem mean_same {Z : Type} [Fintype Z] [Nonempty Z] :
    mean (unif Z) (fun a => mean (unif Z) fun b => ind (a = b)) = (Fintype.card Z : ℝ≥0∞)⁻¹ := by
  refine (mean_congr _ fun a _ => ?_).trans (mean_const _ _)
  simp only [eq_comm (a := a), mean_ind_eq, unif_apply]

/-- A value that is 1 on an event of chance `p`, and `c` off it. -/
theorem mean_split {Z : Type} (μ : PMF Z) (E : Z → Prop) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hE : mean μ (fun z => ind (E z)) = (n : ℝ≥0∞)⁻¹) :
    (mean μ fun z => if E z then 1 else (m : ℝ≥0∞)⁻¹).toReal - ((m : ℝ≥0∞)⁻¹).toReal = 1 / n * (1 - 1 / m) := by
  have one : (m : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 (by exact_mod_cast hm)
  have e : (fun z => if E z then 1 else (m : ℝ≥0∞)⁻¹) = fun z => ind (E z) * (1 - (m : ℝ≥0∞)⁻¹) + (m : ℝ≥0∞)⁻¹ := funext fun z => by
    unfold ind; split_ifs
    · rw [one_mul, tsub_add_cancel_of_le one]
    · simp
  have n0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have m0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm.ne'
  rw [e, mean_add_const, mean_mul_const, hE, ENNReal.toReal_add (ENNReal.mul_ne_top (by simpa using n0) (by simp)) (by simpa using m0),
    ENNReal.toReal_mul, ENNReal.toReal_sub_of_le one (by simp)]
  simp
end Means

/-- Reads one stream under a label of another step. -/
def readOne (a : G.KeyName) (x : K.Other) : K.Holder (Option (K.Out x)) := call (R := KCall.Ans K) (.read a x)

theorem runOn_reads {α : Type} {a a' : G.KeyName} (h : a ∈ hiddenKeys S) (h' : a' ∈ hiddenKeys S) (F : K.Fn) (g : K.Streams)
    (x : K.Other) (f : Option (K.Out x) → Option (K.Out x) → α) :
    runOn X S F g (do let u ← readOne a x; let v ← readOne a' x; pure (f u v)) =
      .pure (f (some (g (.inr (a, x)))) (some (g (.inr (a', x))))) := by
  simp only [runOn, exposed, readOne, serve_seq, serve_call, opened, if_pos h, if_pos h', bind_map_left, serve_pure, map_bind,
    map_pure, via_bind, via_call, via_pure, answering, pure_bind, Env.law_pure]

/-- **Control: the PRF terms are needed.** Let `F` give one fixed value at a label of another step. An environment that reads this stream
under a hidden key finds the value surely on keys, and in each world on tables with chance one over the number of values. The
terms make up the difference. -/
theorem constant_caught {a : G.KeyName} (h : a ∈ hiddenKeys S) (F : K.Fn) (x : K.Other) (c : K.Out x)
    (hF : ∀ κ, F κ (.inr (a, x)) = c) (W : Env G.Call (Call.Ans G)) :
    let A : K.Holder Prop := do let u ← readOne a x; let _ ← readOne a x; pure (u = some c)
    keyed X S F A True = 1 ∧ streamed S F W A True = (Fintype.card (K.Out x) : ℝ≥0∞)⁻¹ ∧
      terms X S F ∅ A = 1 - 1 / Fintype.card (K.Out x) := by
  intro A
  have k : keyed X S F A True = 1 := by
    simp only [keyed, A, runOn_reads X h h, hF, ← mean_ind_true, mean_bind, mean_pure, ind_true, mean_const]
  have u : mean (unif K.Streams) (fun g => ind (g (.inr (a, x)) = c)) = (Fintype.card (K.Out x) : ℝ≥0∞)⁻¹ :=
    (mean_at (Y := K.Ans) (.inr (a, x)) fun v => ind (v = c)).trans ((mean_ind_eq _ _).trans (unif_apply _))
  refine ⟨k, ?_, ?_⟩
  · simp only [streamed, A, readOne, via_bind, via_call, via_pure, dress, if_pos h, pure_bind, Env.law_pure, ← mean_ind_true,
      mean_bind, mean_pure, Option.some.injEq]
    exact u
  · rw [← (toStreams G X K F S A).1, k]
    simp only [unkeyed, A, runOn_reads X h h, ← mean_ind_true, mean_bind, mean_pure, Option.some.injEq]
    rw [u]; simp

/-- **The term for `F` as an oracle is reached.** One call of `F` on a guessed key, beside one read under a hidden key, tells keys from
uniform streams with advantage `(1 - 1/|streams|)/|keys|`. -/
theorem oracle_reached {a : G.KeyName} (h : a ∈ hiddenKeys S) (x : K.Other) (κ : K.Key) :
    let A : K.Caller Prop := do
      let c : K.Out x ← call (R := Two (KCall.Ans K) fun y : K.Key × K.Label => K.Ans y.2) (.inr (κ, .inr (a, x)))
      (do let u ← readOne a x; let _ ← readOne a x; pure (u = some c)).via fun y => call (Sum.inl y)
    A.Calls Sum.isRight 1 ∧ (atRandom (keyed X S) A True).toReal - (atRandom (unkeyed X S) A True).toReal =
      1 / Fintype.card K.Key * (1 - 1 / Fintype.card (K.Out x)) := by
  intro A
  refine ⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, ?_⟩
  have e (F : K.Fn) : A.via (answering fun y : K.Key × K.Label => F y.1 y.2) =
      (do let u ← readOne a x; let _ ← readOne a x; pure (u = some (F κ (.inr (a, x))))) := rfl
  simp only [atRandom, keyed, unkeyed, e, runOn_reads X h h, ← mean_ind_true, mean_bind, mean_pure, Option.some.injEq]
  have d : mean (unif K.Fn) (fun F => mean (unif K.Streams) fun g => ind (g (.inr (a, x)) = F κ (.inr (a, x)))) =
      (Fintype.card (K.Out x) : ℝ≥0∞)⁻¹ := by
    refine (mean_congr _ fun F _ => ?_).trans (mean_const _ _)
    exact (mean_at (Y := K.Ans) (.inr (a, x)) fun v => ind (v = F κ (.inr (a, x)))).trans ((mean_ind_eq _ _).trans (unif_apply _))
  rw [d, mean_comm, ← mean_split (unif K.Keys) (fun k => k a = κ) Fintype.card_pos Fintype.card_pos
    ((mean_at (Y := fun _ => K.Key) a fun v => ind (v = κ)).trans ((mean_ind_eq _ _).trans (unif_apply _)))]
  congr 2
  refine mean_congr _ fun k _ => ?_
  show mean (unif K.Fn) (fun F => ind (F (k a) (.inr (a, x)) = F κ (.inr (a, x)))) = _
  split_ifs with c
  · simp [c]
  · refine (mean_two (Y := fun _ => K.Streams) (Ne.symm c) fun g g' => ind (g (.inr (a, x)) = g' (.inr (a, x)))).trans ?_
    refine (mean_congr _ fun g _ => mean_at (Y := K.Ans) (.inr (a, x)) fun v => ind (g (.inr (a, x)) = v)).trans ?_
    exact (mean_at (Y := K.Ans) (.inr (a, x)) fun u => mean (unif (K.Out x)) fun v => ind (u = v)).trans mean_same

/-- The function that reads all labels of other steps under the name `a`, whatever key they name. -/
def nameless (a : G.KeyName) (F : K.Fn) : K.Fn
  | κ, .inr y => F κ (.inr (a, y.2))
  | κ, .inl u => F κ (.inl u)

/-- **Control: labels must name their keys.** If `F` ignores the name of the key in labels of other steps, two reads under two hidden keys
tell keys from uniform streams with no call of `F`, with advantage `(1 - 1/|streams|)/|keys|`. The bound of `ToStreamsOracle` is zero there. -/
theorem nameless_caught {a a' : G.KeyName} (h : a ∈ hiddenKeys S) (h' : a' ∈ hiddenKeys S) (ne : a' ≠ a) (x : K.Other) :
    let A : K.Caller Prop := (do let u ← readOne a x; let v ← readOne a' x; pure (u = v)).via fun y => call (Sum.inl y)
    A.Calls Sum.isRight 0 ∧
      (atRandom (fun F => keyed X S (nameless a F)) A True).toReal - (atRandom (fun F => unkeyed X S (nameless a F)) A True).toReal =
        1 / Fintype.card K.Key * (1 - 1 / Fintype.card (K.Out x)) := by
  intro A
  refine ⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ?_⟩
  have e (F : K.Fn) : A.via (answering fun y : K.Key × K.Label => F y.1 y.2) =
      (do let u ← readOne a x; let v ← readOne a' x; pure (u = v)) := rfl
  simp only [atRandom, keyed, unkeyed, e, runOn_reads X h h', ← mean_ind_true, mean_bind, mean_pure, Option.some.injEq, mean_const]
  have d : mean (unif K.Streams) (fun g => ind (g (.inr (a, x)) = g (.inr (a', x)))) = (Fintype.card (K.Out x) : ℝ≥0∞)⁻¹ :=
    (mean_two (Y := K.Ans) (c := .inr (a, x)) (c' := .inr (a', x)) (by simpa using ne) fun u v => ind (u = v)).trans mean_same
  rw [d, mean_comm, ← mean_split (unif K.Keys) (fun k => k a = k a') Fintype.card_pos Fintype.card_pos
    ((mean_two (Y := fun _ => K.Key) ne fun u v => ind (u = v)).trans mean_same)]
  congr 2
  refine mean_congr _ fun k _ => ?_
  show mean (unif K.Fn) (fun F => ind (F (k a) (.inr (a, x)) = F (k a') (.inr (a, x)))) = _
  split_ifs with c
  · simp [c]
  · refine (mean_two (Y := fun _ => K.Streams) (Ne.symm c) fun g g' => ind (g (.inr (a, x)) = g' (.inr (a, x)))).trans ?_
    refine (mean_congr _ fun g _ => mean_at (Y := K.Ans) (.inr (a, x)) fun v => ind (g (.inr (a, x)) = v)).trans ?_
    exact (mean_at (Y := K.Ans) (.inr (a, x)) fun u => mean (unif (K.Out x)) fun v => ind (u = v)).trans mean_same

end SeedEngine.Keyed.Witness
