import Refine.MoulinMajorityFull.Proof.CheckField
import Refine.MoulinMajorityFull.Proof.ProgramModel
open Moulin MoulinMajority moulin_majority_full.field
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Check
open Aeneas Aeneas.Std Moulin.Proof
variable {m : Prog} {ys : ℕ → Moulin.Fp} {a : Affine → Moulin.Fp} {seen : List OpenedRelation}

def Seen (m : Prog) (ys : ℕ → Moulin.Fp) (a : Affine → Moulin.Fp) (seen : List OpenedRelation) : Prop :=
  m.seen ys = seen.map fun y => ((y.1.1.map fun p => (a p.1, a p.2), a y.1.2), y.2)
theorem zipIdx_pairs {α β : Type} (g : α → List β) (l : List α) :
    l.zipIdx.flatMap (fun y => (g y.1).map (y.2, ·)) = (l.map g).zipIdx.flatMap fun y => y.1.map (y.2, ·) := by
  rw [List.zipIdx_map, List.flatMap_map]; rfl
theorem pairs_eq (h : Seen m ys a seen) (e : m.Closed) :
    (m.claims.zipIdx.flatMap fun z => z.1.pairs.map (z.2, ·)).map (fun z => (z.1, m.val ys z.2.1, m.val ys z.2.2)) =
      (seen.zipIdx.flatMap fun y => y.1.1.1.map (y.2, ·)).map fun z => (z.1, a z.2.1, a z.2.2) := by
  have h1 := congrArg (List.map (·.1.1)) h
  have h2 : (m.claims.zip m.values).map (·.1) = m.claims := List.map_fst_zip (e.1.symm ▸ le_rfl)
  simp only [Prog.seen, List.map_map, Function.comp_def] at h1
  replace h1 : m.claims.map (fun c => c.pairs.map fun p => (m.val ys p.1, m.val ys p.2)) =
      seen.map fun y => y.1.1.map fun p => (a p.1, a p.2) := by
    rw [← h1]; conv_lhs => rw [← h2, List.map_map]
    rfl
  simp only [List.map_flatMap, List.map_map, Function.comp_def]
  have l := zipIdx_pairs (fun c : CW => c.pairs.map fun p => (m.val ys p.1, m.val ys p.2)) m.claims
  have r := zipIdx_pairs (fun y : OpenedRelation => y.1.1.map fun p => (a p.1, a p.2)) seen
  simp only [List.map_map, Function.comp_def] at l r
  rw [l, r, h1]
theorem weighed_eq (h : Seen m ys a seen) (e : m.Closed) (r : E4) : (combined a r seen).x = (m.weigh ys r).1 ∧
    (∀ n, (combined a r seen).y n = algebraMap Moulin.Fp E4 ((m.weigh ys r).2.1 n)) ∧ (combined a r seen).z = (m.weigh ys r).2.2 := by
  have p (n : ℕ) := congrArg (·[n]?) (pairs_eq h e)
  simp only [List.getElem?_map] at p
  refine ⟨funext fun n => ?_, fun n => ?_, ?_⟩
  · have := p n
    simp only [combined, Prog.weigh]
    revert this
    cases (m.claims.zipIdx.flatMap fun z => z.1.pairs.map (z.2, ·))[n]? <;>
      cases (seen.zipIdx.flatMap fun y => y.1.1.1.map (y.2, ·))[n]? <;> simp +contextual [eq_comm]
  · have := p n
    simp only [combined, Prog.weigh]
    revert this
    cases (m.claims.zipIdx.flatMap fun z => z.1.pairs.map (z.2, ·))[n]? <;>
      cases (seen.zipIdx.flatMap fun y => y.1.1.1.map (y.2, ·))[n]? <;> simp +contextual [eq_comm]
  · simp only [combined, Prog.weigh]
    rw [h, List.zipIdx_map, List.map_map]
    rfl

theorem tabs_of_weigh {x z : List Kp} {y : List U64} {n : ℕ} {w : (ℕ → E4) × (ℕ → Moulin.Fp) × E4}
    (h : x.length = n ∧ y.length = n ∧ z.length = 1 ∧
      (∀ k < n, ∃ a b, x[k]? = some a ∧ KpOk a ∧ kpOf a = w.1 k ∧ y[k]? = some b ∧ FpOk b ∧ fpOf b = w.2.1 k) ∧
      ∃ a, z[0]? = some a ∧ KpOk a ∧ kpOf a = w.2.2) :
    Tab Is4 x n w.1 ∧ Tab IsP y n w.2.1 ∧ Tab Is4 z 1 fun _ => w.2.2 := by
  obtain ⟨hx, hy, hz, h, c, hc, h1, h2⟩ := h
  refine ⟨⟨hx, fun k hk => ?_⟩, ⟨hy, fun k hk => ?_⟩, ⟨hz, fun k hk => ?_⟩⟩
  · obtain ⟨a, _, e, h1, h2, _⟩ := h k (hx ▸ hk)
    rw [List.getElem?_eq_getElem hk, Option.some.injEq] at e; exact e ▸ ⟨h1, h2⟩
  · obtain ⟨_, b, _, _, _, e, h1, h2⟩ := h k (hy ▸ hk)
    rw [List.getElem?_eq_getElem hk, Option.some.injEq] at e; exact e ▸ ⟨h1, h2⟩
  · obtain rfl : k = 0 := by omega
    rw [List.getElem?_eq_getElem hk, Option.some.injEq] at hc; exact hc ▸ ⟨h1, h2⟩
theorem tabs_weighed (hs : Seen m ys a seen) (e : m.Closed) {r : E4} {x z : List Kp} {y : List U64} {n : ℕ}
    (h : Tab Is4 x n (m.weigh ys r).1 ∧ Tab IsP y n (m.weigh ys r).2.1 ∧ Tab Is4 z 1 fun _ => (m.weigh ys r).2.2) :
    Tab Is4 x n (combined a r seen).x ∧ Tab IsP y n (m.weigh ys r).2.1 ∧ Tab Is4 z 1 fun _ => (combined a r seen).z := by
  obtain ⟨e1, -, e3⟩ := weighed_eq hs e r
  rwa [e1, e3]
theorem tab_of_map {l : List U64} {n : ℕ} {f : ℕ → Moulin.Fp} (ok : ∀ x ∈ l, FpOk x) (h : l.map fpOf = (List.range n).map f) :
    Tab IsP l n f := by
  have hl : l.length = n := by simpa using congrArg List.length h
  refine ⟨hl, fun i hi => ⟨ok _ (List.getElem_mem hi), ?_⟩⟩
  have := congrArg (·[i]?) h
  simpa [hi, hl ▸ hi] using this
end Refine.MoulinMajorityFull.Check
