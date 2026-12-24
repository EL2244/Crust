import Refine.MoulinMajorityFull.Proof.AuditDraw
import Refine.MoulinMajorityFull.Proof.OnlinePure
import Rust.MoulinMajorityFull.Funs.Batch
open Common
open moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof ControlFlow
open Moulin.Engine (nth)
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ IsZ)
variable [X : MoulinMajority.Rust.Ext]

omit X in
theorem truncate_id {α : Type} (v : alloc.vec.Vec α) (n : Usize) (h : v.val.length ≤ n.val) :
    alloc.vec.Vec.truncate Global v n ⦃ r => r.val = v.val ⦄ := by
  unfold alloc.vec.Vec.truncate
  simp [List.take_of_length_le h]

omit X in
theorem pad_spec (v : alloc.vec.Vec (Option Attempt)) (n : Usize) (h : v.val.length ≤ n.val) :
    batch.load_loop0_loop0 v n ⦃ r => r.val = v.val ++ List.replicate (n.val - v.val.length) none ⦄ := by
  unfold batch.load_loop0_loop0
  refine loop.spec_decr_nat (fun x : alloc.vec.Vec (Option Attempt) => n.val - x.val.length)
    (fun x => x.val.length ≤ n.val ∧ ∃ k, x.val = v.val ++ List.replicate k none) _ _ _ ?_ ⟨h, 0, by simp⟩
  rintro x ⟨hx, k, hk⟩
  unfold batch.load_loop0_loop0.body
  simp only [alloc.vec.Vec.len]
  split
  · rename_i hlt
    have hlen : x.val.length < Usize.max := by scalar_tac
    step as ⟨y, hy⟩
    refine ⟨by rw [hy]; simp; scalar_tac, ⟨k + 1, by rw [hy, hk, List.replicate_succ', List.append_assoc]⟩, by rw [hy]; simp; scalar_tac⟩
  · rename_i hge
    simp only [spec_ok]
    have hl : x.val.length = n.val := by scalar_tac
    rw [hk] at hl ⊢
    simp at hl ⊢
    omega

def LoadedIs (A : Mat) (r : Row) (xs : ℕ → ℕ → Moulin.Fp) (wd : ℕ → ℕ → Fq) (dz : ℕ → ℕ → Fq) (zn : ℕ) (j : ℕ)
    (tr tr' : Attempt) :
    Prop :=
  tr' = { tr with image := tr'.image, z := tr'.z } ∧
  Audit.Tab IsQ tr'.image.val 1536 (fun m => wd j m + nth (MoulinMajority.imageOf A fun g => Audit.roundedAt r (xs j) (fun _ => 0) g) m) ∧
  Audit.Tab IsQ tr'.z.val zn (fun m => dz j m + Audit.roundedAt r (xs j) (fun _ => 0) m)

end Refine.MoulinMajorityFull.Batch
