import Refine.GlazeLasting.Proof.Model.Keys
import Refine.GlazeLasting.Proof.Model.Lane
import Glaze.Lasting.Main
noncomputable section
namespace Refine.GlazeLasting.Model
open Classical Finset Polynomial
open Trees
open _root_.Glaze.Lasting (passing State Test step)

theorem passes (V : Verifier) (Δ : Fin 31 → Fin (2 ^ 11)) (R U tag y : Cols) (h : ∀ c, V.digit c = digit (Δ c)) :
    V.expected R (V.digit * U - tag) = y ↔ ∀ c, Δ c ∈ passing digit (R c) (U c) (tag c) (y c) := by
  simp only [funext_iff, Verifier.expected, passing, mem_filter, mem_univ, true_and, Pi.sub_apply, Pi.mul_apply, h, eq_comm]

theorem dot_at (w : List ZQ) (U : List Cols) (c : Fin 31) : Code.dot (Code.encode w) U 0 c =
    ∑ r : Fin ((w.length + 11) / 12), (Code.through 1 12 (w.drop (12 * r))).eval ((13 + c.val : ℕ) : ZQ) * U[r.val]! c := by
  rw [Code.dot, Finset.sum_apply, Fin.sum_univ_eq_sum_range (fun r => (Code.through 1 12 (w.drop (12 * r))).eval ((13 + c.val : ℕ) : ZQ) * U[r]! c)]
  simp only [Code.encode, List.length_map, List.length_range]
  refine sum_congr rfl fun r hr => ?_
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_range (mem_range.1 hr), Code.atCols]

theorem fixes : Fixes := by
  refine ⟨passes, fun J hJ => ?_⟩
  obtain ⟨val, cov, h1, h2, h3⟩ := Glaze.Lasting.Main.sums ZQ (Fin (2 ^ 11)) digit 12 8 (fun p => ((1 + p.val : ℕ) : ZQ))
    (fun c : Fin 31 => ((13 + c.val : ℕ) : ZQ))
    (fun a b e => Fin.ext (cast_inj (by have := a.isLt; omega) (by have := b.isLt; omega) e))
    (fun a b e => Fin.ext (by have := cast_inj (by have := a.isLt; omega) (by have := b.isLt; omega) e; omega))
    (fun a b e => Fin.ext (by have := cast_inj (by have := a.isLt; omega) (by have := b.isLt; omega) e; omega)) J hJ
  refine ⟨fun U p => if h : p < 12 then val U ⟨p, h⟩ else 0, cov, fun U v hU p hp => ?_, fun U v hU => ?_, ?_⟩
  · simp only [dif_pos hp]
    rw [h1 U _ (through_degree (by norm_num) v) hU, through_eval (by norm_num) hp]
  · rw [h2 U _ (through_degree (by norm_num) v) hU, Code.total, Code.summed, Fin.sum_univ_eq_sum_range (fun p => (Code.through 13 23 v).eval ((1 + p : ℕ) : ZQ))]
  · intro V Δ G w R U tag U₀ tag₀ y sum tags hΔ pass known
    have e := h3 (Fin ((w.length + 11) / 12)) (fun r => U[r.val]!) (fun r => tag[r.val]!) U₀ tag₀ y (fun r => Code.through 1 12 (w.drop (12 * r)))
      (Code.through 13 23 R) Δ G (fun r => through_degree (by norm_num) _) (through_degree (by norm_num) _)
    have s (c : Fin 31) : sum c = U₀ c + ∑ r : Fin ((w.length + 11) / 12), (Code.through 1 12 (w.drop (12 * r))).eval ((13 + c.val : ℕ) : ZQ) * U[r.val]! c := by
      simp only [sum, Pi.add_apply, dot_at]; ring
    have t (c : Fin 31) : tags c = tag₀ c + ∑ r : Fin ((w.length + 11) / 12), (Code.through 1 12 (w.drop (12 * r))).eval ((13 + c.val : ℕ) : ZQ) * tag[r.val]! c := by
      simp only [tags, Pi.add_apply, dot_at]; ring
    have pass := (passes V Δ _ _ _ _ fun c => (hΔ c).1).1 pass
    simp only [s, t, Code.extend, Code.atCols] at pass known
    have e := e (fun c => by simpa only [mem_inter] using ⟨(hΔ c).2, pass c⟩) (fun c h => known c (by convert h))
    rw [Code.total, Code.summed, ← Fin.sum_univ_eq_sum_range (fun p => (Code.through 13 23 R).eval ((1 + p : ℕ) : ZQ)), e,
      ← Fin.sum_univ_eq_sum_range (fun r => ∑ p ∈ range 12, w.getD (12 * r + p) 0 * if h : p < 12 then val U[r]! ⟨p, h⟩ else 0)]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun p => w.getD (12 * r + p) 0 * if h : p < 12 then val U[r.val]! ⟨p, h⟩ else 0)]
    refine sum_congr rfl fun p _ => ?_
    rw [through_eval (by norm_num) p.isLt, dif_pos p.isLt]
    simp [List.getD_eq_getElem?_getD]

theorem marking : Marking := by
  intro σ Δ s l t owed inside marks
  refine ⟨?_, fun h i => ?_⟩
  · by_cases h : t.pair ∈ s.marked
    · simp [Loaded.admits, need, owed, inside, h, (marks _).1 h, bind, Except.bind]
    · have : ¬ l.marks.testBit t.pair := fun x => h ((marks _).2 x)
      simp [Loaded.admits, need, owed, inside, h, this, bind, Except.bind]
  · simp only [step, Loaded.mark, List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil]
    rw [if_neg h]
    by_cases p : ∀ c, Δ t.pair c ∈ t.pass c
    · rw [if_pos p]; simp [p, marks]
    · rw [if_neg p]; simp only [p, not_false_eq_true, decide_true, if_true, Set.mem_insert_iff, marks, Nat.testBit_or, Nat.testBit_two_pow]
      rw [Bool.or_eq_true, decide_eq_true_iff, or_comm]
      exact or_congr_right eq_comm

theorem claim : Claim := ⟨keys, fixes, marking, equation⟩
end Refine.GlazeLasting.Model
