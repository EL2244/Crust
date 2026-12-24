import Rime.Estimates.Repair.Proof.ToolLastCouple
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Last
open Classical Function Shared.Games Common Rime.Tool.Hyb Rime.Estimates.Repair.Lasting
open scoped ENNReal
variable {K : Kem} {L D : Type} {a b : ℕ}

theorem truth_le (p : Prog (Lasting K L D) Lasting.Reply Bool) :
    val (world K a b (fun _ _ => false) false) (fun r _ => indB r) p (init K) ≤
      val (world K a b (fun _ _ => false) true) (fun r t => indB (r && !t.2.2.1)) p (init K) +
      ∑ v ∈ Finset.range a, ∑ j ∈ Finset.range b,
        val (world K a b (fun _ _ => false) false) (fun _ t => indB (decide ((v, j) ∈ t.2.2.2))) p (init K) := by
  have keepG : ∀ {uf st} x (t : St K L D), Good a b t → ∀ r ∈ (world K a b uf st x t).support, Good a b r.2 :=
    fun x t ht r hr => keep_good ht hr
  calc _ ≤ val (world K a b (fun _ _ => false) false)
          (fun r t => indB r * indB (decide (t.2.2.2 = [])) + indB (decide (t.2.2.2 ≠ []))) p (init K) :=
        val_mono_inv (fun _ => True) (fun _ _ _ _ _ => trivial)
          (fun r t _ => by cases r <;> by_cases h : t.2.2.2 = [] <;> simp [h, indB]) p trivial
    _ = _ := val_add ..
    _ ≤ _ := by
      refine add_le_add ?_ ?_
      · rw [couple p good_init (fun _ => by simp [Cons, init])]
        refine val_mono_inv (Good a b) keepG (fun r t ht => ?_) p good_init
        obtain ⟨s, T, f, e⟩ := t
        have hf := ht.2.2.1; simp only at hf
        cases r <;> cases f <;> by_cases h : e = [] <;> simp_all [indB]
      · refine (val_mono_inv (Good a b) keepG (fun _ t ht => ?_) p good_init).trans_eq
          ((val_sum _ _ _ _).trans (Finset.sum_congr rfl fun v _ => val_sum _ _ _ _))
        by_cases h : t.2.2.2 = []
        · simp [h, indB]
        · obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ h
          obtain ⟨h1, h2⟩ := ht.2.1 q hq
          calc indB (decide (t.2.2.2 ≠ [])) = indB (decide ((q.1, q.2) ∈ t.2.2.2)) := by simp [h, hq, indB]
            _ ≤ ∑ j ∈ Finset.range b, indB (decide ((q.1, j) ∈ t.2.2.2)) :=
              Finset.single_le_sum (f := fun j => indB (decide ((q.1, j) ∈ t.2.2.2))) (fun _ _ => zero_le)
                (Finset.mem_range.mpr h2)
            _ ≤ _ := Finset.single_le_sum (f := fun v => ∑ j ∈ Finset.range b, indB (decide ((v, j) ∈ t.2.2.2)))
                (fun _ _ => zero_le) (Finset.mem_range.mpr h1)
def unifAt (v j : ℕ) (real : Bool) (i k : ℕ) : Bool := decide (i < v ∨ i = v ∧ (k < j ∨ k = j ∧ real = false))
theorem world_congr {uf uf' : ℕ → ℕ → Bool} {st : Bool} (h : ∀ i k, k < b → uf i k = uf' i k) :
    world (L := L) (D := D) K a b uf st = world K a b uf' st := by
  funext x t
  obtain ⟨s, T, f, e⟩ := t
  rcases x with l | ⟨l, d⟩ | ⟨l, ct⟩
  · rfl
  · simp only [world]
    rcases s.again l d with _ | y
    · by_cases g : l ∈ s.keys ∧ s.count l < b
      · rw [if_pos g, if_pos g, h _ _ g.2]
      · rw [if_neg g, if_neg g]
    · rfl
  · rfl
theorem world_first : world (L := L) (D := D) K a b (unifAt 0 0 true) true = world K a b (fun _ _ => false) true :=
  world_congr fun i k _ => by simp [unifAt]
theorem world_succ (v j : ℕ) : world (L := L) (D := D) K a b (unifAt v (j + 1) true) true = world K a b (unifAt v j false) true :=
  world_congr fun i k _ => by
    simp only [unifAt, decide_eq_decide, Bool.true_eq_false, and_false, or_false, and_true]; omega
theorem world_next (v : ℕ) : world (L := L) (D := D) K a b (unifAt v b true) true = world K a b (unifAt (v + 1) 0 true) true :=
  world_congr fun i k hk => by
    simp only [unifAt, decide_eq_decide, Bool.true_eq_false, and_false, or_false, Nat.not_lt_zero, false_or]; omega
theorem host_last {x : Lasting K L D} {t : St K L D} (ht : Good a b t) :
    world K a b (unifAt a 0 true) true x t = world K a b (fun _ _ => true) true x t := by
  obtain ⟨s, T, f, e⟩ := t
  rcases x with l | ⟨l, d⟩ | ⟨l, ct⟩
  · rfl
  · simp only [world]
    rcases s.again l d with _ | y
    · by_cases g : l ∈ s.keys ∧ s.count l < b
      · have : unifAt a 0 true (s.keys.idxOf l) (s.count l) = true := by
          simp only [unifAt, decide_eq_true_eq]; exact .inl (lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr g.1) ht.1)
        simp only [if_pos g, this]
      · rw [if_neg g, if_neg g]
    · rfl
  · rfl
theorem last_le (p : Prog (Lasting K L D) Lasting.Reply Bool) :
    val (world K a b (unifAt a 0 true) true) (fun r t => indB (r && !t.2.2.1)) p (init K) ≤
      val (world K a b (fun _ _ => true) true) (fun r _ => indB r) p (init K) := by
  rw [val_congr_inv (Good a b) (fun x t ht r hr => keep_good ht hr) (fun x t ht => host_last ht) (fun _ _ _ => rfl) p good_init]
  exact val_mono_inv (fun _ => True) (fun _ _ _ _ _ => trivial) (fun r t _ => by cases r <;> cases t.2.2.1 <;> simp [indB]) p trivial
end Rime.Estimates.Repair.Last
