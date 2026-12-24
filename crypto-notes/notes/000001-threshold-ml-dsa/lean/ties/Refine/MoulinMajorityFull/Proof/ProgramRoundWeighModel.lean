import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighXY2
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Prog.Round
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
open moulin_majority_full.program (Program Wire)

def pOf (lists : List ℕ) : ℕ → List program.Claims → List (ℕ × ℕ × ℕ)
  | _, [] => []
  | g, r :: l => ((List.range r.len.val).flatMap fun k => (List.range r.per.val).map fun t =>
      (g + k, (wv r.x).get lists (r.per.val * k + t), (wv r.y).get lists (r.per.val * k + t))) ++ pOf lists (g + r.len.val) l

theorem xsOf_eq (P : List field.Fp) (lists : List ℕ) (ρ : Check.Kp) :
    ∀ (g : ℕ) (l : List program.Claims), xsOf P lists ρ g l = (pOf lists g l).map fun z => ptv P z.2.1 • ρ ^ (z.1 + 1)
  | _, [] => rfl
  | g, r :: l => by
    rw [xsOf, pOf, List.map_append, xsOf_eq P lists ρ _ l, segX, List.map_flatMap]
    congr 1
    refine List.flatMap_congr fun k _ => ?_
    rw [List.map_map]
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp]
    congr 1
    ring
theorem ysOf_eq (P : List field.Fp) (lists : List ℕ) :
    ∀ (g : ℕ) (l : List program.Claims), ysOf P lists l = (pOf lists g l).map fun z => ptv P z.2.2
  | _, [] => rfl
  | g, r :: l => by
    rw [ysOf, pOf, List.map_append, ysOf_eq P lists _ l, segY, List.map_flatMap]
    congr 1
    refine List.flatMap_congr fun k _ => ?_
    rw [List.map_map]
    rfl

theorem zipIdx_range_flatMap {α : Type} (h : ℕ → List α) : ∀ (n g : ℕ),
    (((List.range n).map h).zipIdx g).flatMap (fun z => z.1.map (z.2, ·)) = (List.range n).flatMap fun k => (h k).map (g + k, ·)
  | 0, _ => rfl
  | n + 1, g => by
    rw [List.range_succ, List.map_append, List.zipIdx_append, List.flatMap_append, zipIdx_range_flatMap h n g,
      List.flatMap_append]
    simp

theorem pOf_pairs (lists : List ℕ) : ∀ (l : List program.Claims) (g : ℕ),
    (((l.flatMap (cw lists)).map (·.1)).zipIdx g).flatMap (fun z => z.1.map (z.2, ·)) = pOf lists g l
  | [], _ => rfl
  | r :: l, g => by
    rw [List.flatMap_cons, List.map_append, List.zipIdx_append, List.flatMap_append, pOf, ← pOf_pairs lists l]
    have e : (cw lists r).map (·.1) = (List.range r.len.val).map fun k => (List.range r.per.val).map fun t =>
        ((wv r.x).get lists (r.per.val * k + t), (wv r.y).get lists (r.per.val * k + t)) := by
      simp [cw, List.map_map, Function.comp]
    rw [e, zipIdx_range_flatMap]
    simp only [List.length_map, List.length_range, List.map_map]
    rfl

theorem pOf_eq {c : program.Program} {m : Prog} (h : Is c m) :
    m.claims.zipIdx.flatMap (fun z => z.1.pairs.map (z.2, ·)) = pOf m.lists 0 c.claims.val := by
  have e1 : m.claims.map (·.pairs) = (c.claims.val.flatMap (cw m.lists)).map (·.1) := by
    rw [h.claims, List.map_map]; rfl
  rw [← pOf_pairs m.lists c.claims.val 0, ← e1]
  have z : ∀ (l : List CW) (g : ℕ), (l.zipIdx g).flatMap (fun z => z.1.pairs.map (z.2, ·)) =
      ((l.map (·.pairs)).zipIdx g).flatMap (fun z => z.1.map (z.2, ·)) := by
    intro l
    induction l with
    | nil => intro g; rfl
    | cons x l ih => intro g; simp [List.zipIdx_cons, ih]
  exact z _ 0
end Refine.MoulinMajorityFull.Prog.Round
