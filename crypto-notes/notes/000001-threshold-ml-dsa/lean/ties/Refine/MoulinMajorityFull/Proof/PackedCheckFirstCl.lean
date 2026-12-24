import Refine.MoulinMajorityFull.Proof.PackedCheckFirstIs
open Moulin MoulinMajority.Check moulin_majority_full.field
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Moulin.Proof Finset

variable {V : View} {α : Type}

theorem range_flatMap_succ {β : Type} (g : ℕ → List β) (j : ℕ) :
    (List.range (j + 1)).flatMap g = (List.range j).flatMap g ++ g j := by
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]

theorem cl_masked {sh : ℕ} (h : V.kind sh = .masked) (k i : ℕ) :
    V.cl k sh i = [⟨.masked, V.prods sh i, V.v sh i - V.out sh i, 0, V.out sh i⟩] := by
  unfold View.cl; rw [h]

theorem prods_getD (V : View) (sh i : ℕ) (g : Moulin.Fp × Moulin.Fp → α) (d : α) {p : ℕ} (hp : p < V.pairs sh) (L : List α) :
    (L ++ (V.prods sh i).map g).getD (L.length + p) d = g (V.pair sh p 0 i, V.pair sh p 1 i) := by
  rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_map]
  simp [View.prods, hp]

theorem cl_other {sh : ℕ} (h1 : V.kind sh ≠ .square) (h2 : V.kind sh ≠ .masked) (k i : ℕ) :
    V.cl k sh i = [⟨V.kind sh, V.prods sh i, V.v sh i, V.zOf k sh i, V.out sh i⟩] := by
  unfold View.cl; split <;> simp_all

theorem mixed_value {c k : ℕ} {ρ : MoulinMajority.Check.Kp} {f : ℕ → MoulinMajority.Check.Kp} {q : Run} {y : Cl} (hk : y.kind = .mixed)
    {x : secret.Secret (alloc.vec.Vec field.Kp)} {yv : secret.Secret (alloc.vec.Vec field.Fp)} {rest weight unit : field.Kp}
    {claims : U64} {mixes : secret.Secret (alloc.vec.Vec field.Kp)} {mixed : Usize}
    (h : RunIs c ρ q x yv rest weight unit claims mixes mixed)
    {x1 : secret.Secret (alloc.vec.Vec field.Kp)} {y1 : secret.Secret (alloc.vec.Vec field.Fp)}
    (hx1 : Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from x1).val (q.x.length + y.pairs.length)
      fun e => (Run.step k c ρ f q y).x.getD e 0)
    (hy1 : Check.Tab Check.IsP (show alloc.vec.Vec field.Fp from y1).val (q.y.length + y.pairs.length)
      fun e => (Run.step k c ρ f q y).y.getD e 0)
    {rest1 weight1 unit1 : field.Kp} (hr1 : Check.Is4 rest1 (q.rest + y.add • ρ ^ (q.claims + 1)))
    (hw1 : Check.Is4 weight1 (ρ * ρ ^ (q.claims + 1))) {claims1 : U64} (hc1 : claims1.val = claims.val + 1)
    (hu1 : Check.Is4 unit1 (if q.mixed % c = 0 then ρ ^ (q.claims + 1) else q.unit))
    {mixes1 : secret.Secret (alloc.vec.Vec field.Kp)}
    (hm1 : Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from mixes1).val c
      (Function.update q.mixes (q.mixed % c) (q.mixes (q.mixed % c) - y.out • (if q.mixed % c = 0 then ρ ^ (q.claims + 1) else q.unit))))
    {mixed1 : Usize} (hn1 : mixed1.val = mixed.val + 1) :
    RunIs c ρ (Run.step k c ρ f q y) x1 y1 rest1 weight1 unit1 claims1 mixes1 mixed1 := by
  refine ⟨?_, ?_, by rw [step_rest]; exact hr1, ?_, by rw [hc1, h.claims, step_claims], ?_, ?_, ?_⟩
  · rw [step_x, List.length_append, List.length_map]; exact hx1
  · rw [step_y, List.length_append, List.length_map]; exact hy1
  · rw [step_claims]; refine ⟨hw1.1, ?_⟩; rw [hw1.2, ← pow_succ']
  · simpa [Run.step, hk] using hm1
  · simp [Run.step, hk, hn1, h.mixed]
  · simpa [Run.step, hk] using hu1

def ValuesAt (c : ℕ) (ρ σ : MoulinMajority.Check.Kp) (V : View) (k sh : ℕ) (q0 : Run) (j : ℕ) : Run :=
  ((List.range j).flatMap (V.cl k sh)).foldl (Run.step k c ρ fun s => σ ^ (s + 1)) q0

theorem valuesAt_succ (c : ℕ) (ρ σ : MoulinMajority.Check.Kp) (k sh : ℕ) (q0 : Run) (j : ℕ) :
    ValuesAt c ρ σ V k sh q0 (j + 1) = (V.cl k sh j).foldl (Run.step k c ρ fun s => σ ^ (s + 1)) (ValuesAt c ρ σ V k sh q0 j) := by
  unfold ValuesAt; rw [range_flatMap_succ, List.foldl_append]
end Refine.MoulinMajorityFull.Packed
