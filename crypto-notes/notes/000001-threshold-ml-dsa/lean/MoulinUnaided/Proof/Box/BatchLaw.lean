import MoulinUnaided.Proof.Box.GadgetBatch
import MoulinUnaided.Proof.Box.NatBatch
open Common Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games
open scoped ENNReal
variable {ι : Type}

def Row.merge (r s : Row ι Moulin.Fp) : Row ι Moulin.Fp := ⟨r.tie, r.mask + s.mask, r.key + s.key, r.prod + s.prod⟩
def Attempt.merge (y z : Attempt Moulin.Fp) : Attempt Moulin.Fp :=
  ⟨y.test.merge z.test, y.cell.merge z.cell, fun i => (y.digit i).merge (z.digit i), fun i => (y.cover i).merge (z.cover i)⟩
def Batch.merge (y z : Batch Moulin.Fp) : Batch Moulin.Fp :=
  ⟨⟨y.entry.k + z.entry.k, fun b => (y.entry.key b).merge (z.entry.key b)⟩,
    fun i => (y.attempts i).map fun a => a.merge ((z.attempts i).getD a)⟩
theorem Batch.merge_map {S : Type} (o : Batch S) (f g : S → Moulin.Fp) : (o.map f).merge (o.map g) = o.map (f + g) := by
  refine congrArg (Batch.mk _) (funext fun i => ?_)
  simp only [Batch.map]
  cases o.attempts i <;> rfl
theorem Row.merge_plus (r : Row ι Moulin.Fp) (v : ι → Moulin.Fp) (α : Moulin.F) : r.merge ((r.map fun _ => 0).plus v α) = r.plus v α :=
  congrArg r.merge (Row.blank_plus r.tie v α)
theorem Attempt.merge_plus (y : Attempt Moulin.Fp) (r : Moulin.Proof.Row) (m : KeyVec Moulin.Fp) (x : Pair) (gn : ℕ) (gr : Moulin.Fp) (mw : Fin 256 → Fin 3 → Moulin.Fp)
    (n : Keys) : y.merge ((y.map fun _ => 0).plus r m x gn gr mw n) = y.plus r m x gn gr mw n :=
  congr (congr (congrArg₂ mk (Row.merge_plus ..) (Row.merge_plus ..)) (funext fun _ => Row.merge_plus ..))
    (funext fun _ => Row.merge_plus ..)
theorem Batch.merge_plus (z : Batch Moulin.Fp) (r : Moulin.Proof.Row) (d : Free) : z.merge ((z.map fun _ => 0).plus r d) = z.plus r d := by
  refine congrArg₂ Batch.mk (congrArg₂ Loading.mk (congrArg (z.entry.k + ·) (zero_add d.1))
    (funext fun b => Row.merge_plus ..)) (funext fun i => ?_)
  simp only [Batch.plus, Batch.map]
  cases z.attempts i
  · rfl
  · exact congrArg some (Attempt.merge_plus ..)
theorem Row.plus_zero (r : Row ι Moulin.Fp) (v : ι → Moulin.Fp) (α : Moulin.F) : (r.plus v α).map (fun _ => (0 : Moulin.Fp)) = r.map fun _ => 0 :=
  have blank (s : Row ι Moulin.Fp) : s.map (fun _ => (0 : Moulin.Fp)) = Row.blank s.tie := rfl
  (blank _).trans (blank r).symm
theorem Batch.plus_zero (z : Batch Moulin.Fp) (r : Moulin.Proof.Row) (d : Free) :
    (z.plus r d).map (fun _ => (0 : Moulin.Fp)) = z.map fun _ => 0 := by
  have zero (k : Auth Moulin.Fp) : (fun _ => (0 : Moulin.Fp)) ∘ k = 0 := rfl
  refine congrArg₂ Batch.mk (congrArg₂ Loading.mk ((zero _).trans (zero _).symm) (funext fun b => Row.plus_zero ..))
    (funext fun i => ?_)
  simp only [Batch.plus]
  cases z.attempts i
  · rfl
  · refine congrArg some ?_
    rw [Attempt.map, Attempt.map]
    exact congr (congr (congrArg₂ Attempt.mk (Row.plus_zero ..) (Row.plus_zero ..)) (funext fun _ => Row.plus_zero ..))
      (funext fun _ => Row.plus_zero ..)

theorem batchGives : BatchGives := by
  intro G r nb P h x o hP ho hx
  obtain ⟨t, N, w, ht⟩ := total_batching r nb x.view 0
  have blind_map {o' : Batch (Sh G)} (e : o'.map (blind h) = o.map (blind h)) {φ : Sh G → Moulin.Fp}
      (hφ : ∀ v, φ (blind h v) = φ v) : o'.map φ = o.map φ := by
    rw [← (funext hφ : φ ∘ blind h = φ), ← Batch.map_map, e, Batch.map_map]
  refine batch_law hP ho hx _ (fun a j => if j = h then (o.map (stand P h)).merge a else o.map (share P j))
    (fun o' e => funext fun j => ?_) _
    (if (t.map fun _ => (0 : Moulin.Fp)) = o.map fun _ => 0 then N * Fintype.card Free else 0) fun F => ?_
  · split_ifs with hj
    · rw [hj, ← blind_map e (stand_blind hP), Batch.merge_map]
      exact congrArg o'.map (funext (share_eq P h))
    · exact blind_map e (share_blind P hj)
  · have twice : (t.map fun _ => (0 : Moulin.Fp)).map (fun _ => (0 : Moulin.Fp)) = t.map fun _ => 0 := Batch.map_map ..
    simp only [ht, Batch.plus_zero, twice]
    split_ifs with e
    · have e' : (t.map fun _ => (0 : Moulin.Fp)) = (o.map (stand P h)).map fun _ => 0 :=
        e.trans (Batch.map_map (stand P h) (fun _ => 0) o).symm
      simp only [e', Batch.merge_plus]
      rw [tsum_eq_avg, mean_map, mul_assoc]
      rfl
    · rw [tsum_zero, mul_zero, zero_mul]
end MoulinUnaided.Box
