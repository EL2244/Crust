import Gyre.Engine.Witness.Begin
import Gyre.Engine.Proof.After
import Gyre.Engine.Proof.GyreGood
import Gyre.Engine.Proof.Points
import Gyre.Online.Witness.Play
/-! # Tapes that are not void, and coins that give any tape -/
noncomputable section
namespace Gyre.Engine.Witness
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup} {α : Type}

theorem places_all {n m : ℕ} {P : ℕ → Prop} (h : ∀ i < n, P i) (hm : m ≤ n) : ∃ f, places n m P = some f := by
  unfold places
  rw [List.filter_eq_self.2 fun i hi => decide_eq_true (h i (List.mem_range.1 hi))]
  exact ⟨_, if_pos (by simpa using hm)⟩
/-- The root of 1 whose bit is 0. -/
def low : Fq := withBit 1 0
theorem low_sq : low * low = 1 := (withBit_sq 1 (.inl rfl)).trans (one_mul 1)
theorem low_cube : low * (low * low) ≠ 0 := fun h => by
  rw [low_sq, mul_one] at h
  simpa [h] using low_sq
theorem key_fits : ∃ o k, (keyPrepare fun _ => low).run = (o, some k) ∧ (o.map List.length).sum ≤ 16 ^ 6 := by
  obtain ⟨f, hf⟩ := places_all (n := 264) (m := 256) (P := fun i => kA (fun _ => low) i * kA (fun _ => low) i ≠ 0)
    (fun i hi => by rw [kA, nth_lt _ (by omega), low_sq]; exact one_ne_zero) (by omega)
  obtain ⟨g, hg⟩ := places_all (n := 5640) (m := 5632)
    (P := fun i => kT (fun _ => low) i * (kT (fun _ => low) i * kT (fun _ => low) i) ≠ 0)
    (fun i hi => by rw [kT, nth_lt _ (by omega)]; exact low_cube) (by omega)
  exact ⟨_, _, (congrArg Circ.run (keyPrepare_on _)).trans (keyOn_run ⟨hf, hg⟩), by simp [keyOpen]⟩
theorem tape_fits (A : Mat) : ∃ o r, (prepare A fun _ => low).run = (o, some r) ∧ o.length = 10 ∧
    (o.map List.length).sum ≤ 16 ^ 6 := by
  have ha {i} (hi : i < 80453) : (seg fun _ => low).a i = low := nth_lt (n := 137077) (fun _ => low) (show i < _ by omega)
  obtain ⟨f, hf⟩ := places_all (n := 80453) (m := 80450) (P := fun i => (seg fun _ => low).a i * (seg fun _ => low).a i ≠ 0)
    (fun i hi => by rw [ha hi, low_sq]; exact one_ne_zero) (by omega)
  obtain ⟨g, hg⟩ := places_all (n := 5635) (m := 5632)
    (P := fun i => (seg fun _ => low).t i * ((seg fun _ => low).t i * (seg fun _ => low).t i) ≠ 0)
    (fun i hi => by rw [show (seg fun _ => low).t i = low from nth_lt (n := 137077) (fun _ => low) (show 80453 + i < _ by omega)]; exact low_cube) (by omega)
  obtain ⟨k, hk⟩ := places_all (n := 2830) (m := 2816)
    (P := fun k => ¬ IsSquare ((seg fun _ => low).sc k ^ 2 * slotX ((seg fun _ => low).bit f) k)) (fun i hi => by
      rw [show (seg fun _ => low).sc i = low from nth_lt (n := 137077) (fun _ => low) (show 91723 + i < _ by omega), sq, low_sq, one_mul]
      refine (slotX_iff (V := 0) (by norm_num) fun j _ => ?_).2 (by norm_num)
      rw [Seg.bit, ha (places_lt hf (by omega) _), low, bitVal_withBit (by simp) (.inl rfl)]
      simp [bitAt]) (by omega)
  exact ⟨_, _, prepare_run A (h := ⟨f, g, k⟩) ⟨hf, hg, hk⟩, rfl, by simp [openL, lateOpenings, block]⟩
theorem together_one (c : Circ Fq α) {n : ℕ} (h : c.run.1.length ≤ n) :
    (together true n [c]).run = (c.run.1, [.ret c.run.2]) := by
  induction c generalizing n with
  | ret a => rw [together_ended _ _ (by simp [Ended])]; rfl
  | ask r k ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp [Circ.run] at h; omega⟩
    have hv : (jointRound true [Circ.ask r k]).value = r.value := by
      rw [← value_eq r]; simp [jointRound, nextGates, Round.value]
    have hf : feed [Circ.ask r k] r.value = [k r.value] := by
      have : (gatesOf r).length = r.value.length := by rw [← value_eq, List.length_map]
      simp [feed, this]
    rw [together_succ _ _ (by simp [Ended])]
    simp only [Circ.run, hv, hf]
    rw [ih _ (by simpa [Circ.run] using h)]
/-- The honest dealers have coins for any values of the tape. -/
theorem realize (hN : p.N ≤ 128) (τ : ℕ → Fq) : ∃ c : Party p → Rows p (Poly p), ∀ (ω : Coins p) (task : Task p) (M : Members p),
    (∀ i ∈ honest p, ω.of ((M i).getD 0) = c i) → ∀ x < size (task, M) (honest p),
      tapeClear ω M (honest p) (whole ω task M).h x = τ x := by
  obtain ⟨A, hA, hc⟩ := exists_subset_card_eq (s := honest p) (Nat.sub_le _ p.f)
  obtain ⟨sol, hs⟩ := exists_solve hN A _ hc
  refine ⟨fun i t _ => if i ∈ A then sol (fun g => τ (g + (#(honest p) - p.f) * t)) i else 0, fun ω task M h x hx => ?_⟩
  have hd : 0 < #(honest p) - p.f := Nat.pos_of_ne_zero fun e => by simp [size, e] at hx
  have ht : x / (#(honest p) - p.f) < rowsOf (task, M) := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hr : rowsOf (task, M) ≤ p.rows := min_le_left _ _
  rw [← Nat.mod_add_div x (#(honest p) - p.f), ← hs (fun g => τ (g + _)) _ (Nat.mod_lt _ hd), Nat.mod_add_div]
  simp only [tapeClear, tapePoly, eval_finsetSum, eval_mul, eval_C]
  rw [← sum_subset hA fun i hi hi' => ?_]
  · refine sum_congr rfl fun i hi => ?_
    rw [nth_lt _ (by omega)]
    simp only [rowPoly, whole, if_pos (hA hi), header, Poly.eval_zero_poly, h i (hA hi), trim, if_pos hi]
    rw [if_neg (by omega)]
  · rw [nth_lt _ (by omega)]
    simp only [rowPoly, whole, if_pos hi, header, Poly.eval_zero_poly, h i hi, trim, if_neg hi']
    split <;> simp
end Gyre.Engine.Witness
