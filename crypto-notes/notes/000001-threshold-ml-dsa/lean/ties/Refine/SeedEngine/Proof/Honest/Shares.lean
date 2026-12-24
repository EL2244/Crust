import Refine.SeedEngine.Proof.Honest.Fills
/-! # Sums and products of shared vectors -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit

namespace Shares
variable {P : Plan} {ring : Ring} {c s S S' d d' : ℕ} {y y' : ℕ → Vec} {v v' : Vec}
theorem mono (h : Shares P ring c s S d y v) (hd : d ≤ d') : Shares P ring c s S d' y v :=
  ⟨h.1, h.2.1, fun i => ⟨(h.2.2 i).1.mono hd, (h.2.2 i).2.1.mono hd, (h.2.2 i).2.2.mono hd⟩⟩
theorem subset (h : Shares P ring c s S d y v) (hS : members S' ⊆ members S) : Shares P ring c s S' d y v :=
  ⟨h.1, fun j hj => h.2.1 j (hS hj), fun i => ⟨(h.2.2 i).1.subset hS, (h.2.2 i).2.1.subset hS, (h.2.2 i).2.2.subset hS⟩⟩
theorem congr (h : Shares P ring c s S d y v) (hy : ∀ j ∈ members S, y j = y' j) (hv : v = v') : Shares P ring c s S d y' v' :=
  hv ▸ ⟨h.1, fun j hj => hy j hj ▸ h.2.1 j hj, fun i => ⟨(h.2.2 i).1.congr (fun j hj => by rw [hy j hj]) rfl,
    (h.2.2 i).2.1.congr (fun j hj => by rw [hy j hj]) rfl, (h.2.2 i).2.2.congr (fun j hj => by rw [hy j hj]) rfl⟩⟩
/-- A public vector is shared by constant points. -/
theorem const (hm : Degree (deg P)) (h : v.Fills (deg P) 1 ring c) (s S d : ℕ) : Shares P ring c s S d (fun _ => v) v :=
  ⟨h, fun _ _ => h.up hm, fun _ => ⟨.const .., .const .., .const ..⟩⟩
theorem add (hm : Degree (deg P)) (h : Shares P ring c s S d y v) (h' : Shares P ring c s S d y' v') :
    Shares P ring c s S d (fun j => (y j).add (y' j)) (v.add v') :=
  ⟨h.1.add hm (.inl rfl) h'.1, fun j hj => (h.2.1 j hj).add hm (.inr rfl) (h'.2.1 j hj), fun i =>
    ⟨((h.2.2 i).1.add (h'.2.2 i).1).congr (fun j hj => ((h.2.1 j hj).add_at (h'.2.1 j hj) i).1.symm) (h.1.add_at h'.1 i).1.symm,
      ((h.2.2 i).2.1.add (h'.2.2 i).2.1).congr (fun j hj => ((h.2.1 j hj).add_at (h'.2.1 j hj) i).2.1.symm) (h.1.add_at h'.1 i).2.1.symm,
      ((h.2.2 i).2.2.add (h'.2.2 i).2.2).congr (fun j hj => ((h.2.1 j hj).add_at (h'.2.1 j hj) i).2.2.symm) (h.1.add_at h'.1 i).2.2.symm⟩⟩
theorem neg (h : Shares P ring c s S d y v) : Shares P ring c s S d (fun j => (y j).neg) v.neg :=
  ⟨h.1.neg, fun j hj => (h.2.1 j hj).neg, fun i =>
    ⟨(h.2.2 i).1.neg.congr (fun j _ => ((y j).neg_at i).1.symm) (v.neg_at i).1.symm,
      (h.2.2 i).2.1.neg.congr (fun j _ => ((y j).neg_at i).2.1.symm) (v.neg_at i).2.1.symm,
      (h.2.2 i).2.2.neg.congr (fun j _ => ((y j).neg_at i).2.2.symm) (v.neg_at i).2.2.symm⟩⟩
theorem sub (hm : Degree (deg P)) (h : Shares P ring c s S d y v) (h' : Shares P ring c s S d y' v') :
    Shares P ring c s S d (fun j => (y j).sub (y' j)) (v.sub v') := h.add hm h'.neg
theorem mul (hm : Degree (deg P)) (h : Shares P ring c s S d y v) (h' : Shares P ring c s S d' y' v') :
    Shares P ring c s S (d + d') (fun j => (y j).mul (y' j)) (v.mul v') :=
  ⟨h.1.mul hm (.inl rfl) h'.1, fun j hj => (h.2.1 j hj).mul hm (.inr rfl) (h'.2.1 j hj), fun i =>
    ⟨((h.2.2 i).1.mul (h'.2.2 i).1).congr (fun j hj => ((h.2.1 j hj).mul_at (h'.2.1 j hj) i).1.symm) (h.1.mul_at h'.1 i).1.symm,
      ((h.2.2 i).2.1.mul (h'.2.2 i).2.1).congr (fun j hj => ((h.2.1 j hj).mul_at (h'.2.1 j hj) i).2.1.symm) (h.1.mul_at h'.1 i).2.1.symm,
      ((h.2.2 i).2.2.mul (h'.2.2 i).2.2).congr (fun j hj => ((h.2.1 j hj).mul_at (h'.2.1 j hj) i).2.2.symm) (h.1.mul_at h'.1 i).2.2.symm⟩⟩
theorem zero (hm : Degree (deg P)) (hr : PlainRing ring) (c s S d : ℕ) : Shares P ring c s S d (fun _ => .zero ring c) (.zero ring c) :=
  const hm (.zero _ _ hr c) s S d
/-- A sum over a list, from a shared start. -/
theorem foldl (hm : Degree (deg P)) {ι : Type} (l : List ι) {g : ι → ℕ → Vec} {e : ι → Vec} (hl : ∀ a ∈ l, Shares P ring c s S d (g a) (e a))
    (h : Shares P ring c s S d y v) :
    Shares P ring c s S d (fun j => l.foldl (fun sum a => sum.add (g a j)) (y j)) (l.foldl (fun sum a => sum.add (e a)) v) := by
  induction l generalizing y v with
  | nil => exact h
  | cons a l ih => exact ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) (h.add hm (hl a List.mem_cons_self))
end Shares

/-- The lanes of a sum of vectors over a list. -/
theorem Vec.Fills.foldl {m planes c : ℕ} {ring : Ring} (hm : Degree m) (hp : planes = 1 ∨ planes = m) {ι : Type} (l : List ι) {g : ι → Vec}
    (hl : ∀ a ∈ l, (g a).Fills m planes ring c) {v : Vec} (h : v.Fills m planes ring c) :
    (l.foldl (fun sum a => sum.add (g a)) v).Fills m planes ring c ∧ ∀ i,
      (l.foldl (fun sum a => sum.add (g a)) v).ks.getD i 0 = v.ks.getD i 0 + (l.map fun a => (g a).ks.getD i 0).sum ∧
      (l.foldl (fun sum a => sum.add (g a)) v).fs.getD i 0 = v.fs.getD i 0 + (l.map fun a => (g a).fs.getD i 0).sum ∧
      (l.foldl (fun sum a => sum.add (g a)) v).qs.getD i 0 = v.qs.getD i 0 + (l.map fun a => (g a).qs.getD i 0).sum := by
  induction l generalizing v with
  | nil => exact ⟨h, fun i => by simp⟩
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    obtain ⟨f, e⟩ := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) (h.add hm hp ha)
    refine ⟨f, fun i => ?_⟩
    obtain ⟨e1, e2, e3⟩ := e i
    obtain ⟨a1, a2, a3⟩ := h.add_at ha i
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, e1, e2, e3, a1, a2, a3, add_assoc, and_self]

end Refine.SeedEngine.Batch
