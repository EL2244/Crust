import ExactSeeds.Prep.Proof.WiredRows
import ExactSeeds.Prep.Proof.GatesPick
/-! # The written place inside a block -/
noncomputable section
namespace ExactSeeds.Prep.Wiring
open Classical Finset Function Lines
open Gates (syms_one syms_two syms_three syms_four)
open Sorter (syms)
open scoped BigOperators

variable {V A ι : Type} {W : World V A} {τ u : ℕ}
namespace Pick
/-- A sum whose members have bounds of their own. -/
theorem sum (s : Finset ι) (m : ι → ℕ) {w : ι → Wire V A} {f : W.Ω → ι → Bit} (h : ∀ i ∈ s, Holds W τ (m i) (w i) (f · i)) :
    Holds W τ (∑ i ∈ s, m i) (.sum s w) fun ω => ∑ i ∈ s, f ω i :=
  let all := Holds.sum s (m := ∑ i ∈ s, m i) fun i hi => (h i hi).le ⟨le_rfl, single_le_sum (fun _ _ => Nat.zero_le _) hi⟩
  ⟨all.ready, fun v => by
    simp only [Wire.sum, Finset.sum_apply, Multiset.card_sum]
    exact sum_le_sum fun i hi => (h i hi).few v, all.value⟩
theorem hot (d : ℕ) (m : ℕ → ℕ) {a : Row V A} {e : W.Ω → ℕ → Bit} (h : ∀ r ≤ d, Holds W τ (m r) (a r) (e · r)) :
    Flat W τ (∑ r ∈ range (d + 1), m r) (Wiring.hot d a) fun ω => Sorter.hot d (e ω) := fun _ =>
  (sum _ m fun r hr => h r (Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 hr).1))).le
    ⟨le_rfl, sum_le_sum_of_subset (filter_subset ..)⟩
end Pick

variable {f : Row V A} {x : W.Ω → ℕ → Bit}
/-- The row of the count of the first four flags. -/
theorem four_ok (hf : ∀ t < 8, Holds W τ 1 (f t) (x · t)) (le : 2 ≤ W.cap) : Builds W (four f)
    (Flat W (τ + 2) 9 · fun ω => Sorter.hot 4 (Sorter.conv 4 (syms (x ω) 2) (syms (fun t => x ω (2 + t)) 2))) := by
  have a' := (hf 0 (by omega)).add (hf 1 (by omega))
  have b' := (hf 2 (by omega)).add (hf 3 (by omega))
  refine ((hf 0 (by omega)).mul (hf 1 (by omega)) (τ + 1)).bind fun a ha => ((hf 2 (by omega)).mul (hf 3 (by omega)) (τ + 1)).bind
    fun b hb => (a'.mul b' (τ + 2)).bind fun p hp => (a'.two hb ha b' (τ + 2)).bind fun q hq => (ha.mul hb (τ + 2)).bind fun w hw =>
    .pure (Pick.hot 4 ([0, 4, 3, 1, 1].getD · 0) fun r hr => ?_)
  refine .congr (f := fun ω => _) ?_ fun ω => syms_four ..
  interval_cases r
  exacts [.one, (a'.add b').le (τ' := τ + 2) (m' := 4), ((ha.add hb).add hp).le (τ' := τ + 2) (m' := 3), hq, hw]
theorem four_cost : Costs (four f) (5, 6) :=
  (Costs.mul.bind fun _ => Costs.mul.bind fun _ => Costs.mul.bind fun _ => Costs.bind (c := (1, 2)) .gate fun _ => Costs.mul.last).mono (by decide)
/-- The rows of the counts of the first 0 to 3 flags. -/
theorem three_ok (hf : ∀ t < 3, Holds W τ 1 (f t) (x · t)) (le : 2 ≤ W.cap) :
    Builds W (three f) fun e => ∀ t ≤ 3, Flat W (τ + 2) 6 (e t) fun ω => Sorter.hot t (syms (x ω) t) := by
  have a' := (hf 0 (by omega)).add (hf 1 (by omega))
  refine ((hf 0 (by omega)).mul (hf 1 (by omega)) (τ + 1)).bind fun a ha => (a'.mul (hf 2 (by omega)) (τ + 2)).bind fun p hp =>
    (ha.mul (hf 2 (by omega)) (τ + 2)).bind fun q hq => .pure fun t ht =>
    (Pick.hot t ([0, 3, 2, 1].getD · 0) fun r hr => ?_).le ⟨le_rfl, by interval_cases t <;> decide⟩
  interval_cases t
  · interval_cases r
    exact .one
  · refine .congr (f := fun ω => _) ?_ fun ω => syms_one ..
    interval_cases r
    exacts [.one, (hf 0 (by omega)).le (τ' := τ + 2) (m' := 3)]
  · refine .congr (f := fun ω => _) ?_ fun ω => syms_two ..
    interval_cases r
    exacts [.one, a'.le (τ' := τ + 2) (m' := 3), ha.le (τ' := τ + 2) (m' := 2)]
  · refine .congr (f := fun ω => _) ?_ fun ω => syms_three ..
    interval_cases r
    exacts [.one, (a'.add (hf 2 (by omega))).le (τ' := τ + 2) (m' := 3), (ha.add hp).le (τ' := τ + 2) (m' := 2), hq]
theorem three_cost : Costs (three f) (3, 3) := Costs.mul.bind fun _ => Costs.mul.bind fun _ => Costs.mul.last

theorem pick_ok (m : ℕ) {ρ : Row V A} {ν : Wire V A} {y : W.Ω → ℕ → Bit} {n : W.Ω → Bit} {u' : ℕ}
    (hf : ∀ t < 8, Holds W τ 1 (f t) (x · t)) (hρ : Flat W τ u' ρ y) (hν : Holds W τ u ν n)
    (le : 72 ≤ W.cap ∧ u' ≤ W.cap ∧ u + 4 ≤ W.cap) : Builds W (pick m f ρ ν) fun r =>
      ∀ t < 8, Holds W (τ + 8) (3 * u + 13) (r t) fun ω => Sorter.pick m (x ω) (y ω) (n ω) t := by
  refine (four_ok hf (by omega)).bind fun pre hpre => (dot_ok (m' := 72) 8 (fun r _ => hρ r)
    (fun r _ => (hpre.upto r).one_add.le ⟨le_rfl, by omega⟩) (τ + 3)).bind fun s₀ h₀ => ?_
  have h₁ := (hν.add h₀).le (τ' := τ + 3) (m' := u + 1)
  refine (Builds.upTo 4 fun s _ => h₁.mul (hpre (s + 1)) (τ + 4)).bind fun a ha => ?_
  have hstar := Flat.fill (a := fun s => a (s - 1)) (n := min m 5) (hν.le (τ' := τ + 4) (m' := u)) fun s b c =>
    (ha (s - 1) (by omega)).congr (g := fun ω => _ * _) fun ω => by rw [Nat.sub_add_cancel b]
  refine (Builds.upTo 3 fun r _ => dot_ok 5 (fun s _ => hstar s) (fun s _ => hρ (s + (r + 1))) (τ + 5)).bind fun b hb => ?_
  have hres := Flat.fill (a := fun r => b (r - 1)) (n := 4) (hν.le (τ' := τ + 5) (m' := u)) fun r c d =>
    (hb (r - 1) (by omega)).congr (g := fun ω => ∑ s ∈ range 5, _ * y ω (s + r)) fun ω => by rw [Nat.sub_add_cancel c]
  refine (Builds.upTo 3 fun t ht => h₀.two (hf t (by omega)) h₁ (hf (4 + t) (by omega)) (τ + 4)).bind fun g hg =>
    (three_ok hg (by omega)).bind fun e he => (Builds.upTo 3 fun t ht => dot_ok (τ' := τ + 6) (m' := 48) 4 (fun r _ => hres r)
      (fun r _ => (((he t ht.le).upto r).add ((he (t + 1) ht).upto r)).le) (τ + 7)).bind fun z hz => ?_
  have hlast (t) := Holds.cond (τ := τ + 7) (m := u + 3) (p := t < 3) (fun c => (hz t c).le) fun _ =>
    (((hν.add (hz 0 (by omega))).add (hz 1 (by omega))).add (hz 2 (by omega))).le
  refine (Builds.upTo 3 fun i _ => h₁.mul (hlast (i + 1)) (τ + 8)).bind fun w hw => .pure fun t _ => ?_
  have hw' (i) (b : 1 ≤ i) (c : i < 4) := (hw (i - 1) (by omega))
  refine .cond (fun _ => (Flat.fill (τ := τ + 8) (m := u + 4) (m' := 1) (n := 4) h₀.le (fun i b c => ?_) t).le) fun _ =>
    (Flat.fill (τ := τ + 8) (m := 1) (m' := u + 1) (n := 4) h₁.le (fun i b c => ?_) (t - 4)).le
  · exact ((hlast i).add (hw' i b c)).le.congr fun ω => by rw [Nat.sub_add_cancel b]
  · exact (hw' i b c).congr fun ω => by rw [Nat.sub_add_cancel b]
theorem pick_cost (m : ℕ) (ρ : Row V A) (ν : Wire V A) : Costs (pick m f ρ ν) (25, 57) :=
  (four_cost.bind fun _ => Costs.dot.bind fun _ => (Costs.upTo 4 fun _ => .mul).bind fun _ => (Costs.upTo 3 fun _ => .dot).bind fun _ =>
    (Costs.upTo 3 (c := (1, 2)) fun _ => .gate).bind fun _ => three_cost.bind fun _ => (Costs.upTo 3 fun _ => .dot).bind fun _ =>
    (Costs.upTo 3 fun _ => .mul).last).mono (by decide)
end ExactSeeds.Prep.Wiring
