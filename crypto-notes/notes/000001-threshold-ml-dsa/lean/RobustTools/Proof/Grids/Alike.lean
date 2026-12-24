import RobustTools.Proof.Grids.Affine
import RobustTools.Proof.Grids.Base

/-! # Accounts on grids: a summary fixes `Δ` up to its constant term -/
noncomputable section
namespace RobustTools
open Finset Function Classical Common
open RobustTools.Checks (said coin depth)
open RobustTools.Proof.Form (constant mem_mul mem_neg Inside less next_less alike_wires getD_sub sum_sub with_mem zipIdx_rel)
open SeedEngine (Triple)
namespace Grids.Shape
variable {η K : Type} [CommRing K] {A : Submodule K (η → K)} {x x' : Sheet η K}

/-- The two first claims differ by constants. -/
theorem start_near (s : (∀ φ ∈ x.right, Affine A φ) ∧ ∀ q ∈ x.rows, (∀ k < x.right.length, Affine A (q.left k)) ∧ Affine A q.rest)
    (hn : x.shape.inner.length = x'.shape.inner.length) (hs : List.Forall₂ Alike x.right x'.right)
    (h : List.Forall₂ (fun q q' => (∀ k < x.right.length, Alike (q.left k) (q'.left k)) ∧ Alike q.rest q'.rest) x.rows x'.rows) (ω e e' : ℕ → K) :
    Inside (constant _ K) fun u : η × (Mask → K) =>
      less (x.start ω (x.shape.wires u e) (u.2 .last)) (x'.start ω (x'.shape.wires u e') (u.2 .last)) := by
  have n := hs.length_eq
  have l := zipIdx_rel (n := 0) (l := x.rows) (l' := x'.rows) (r := fun y y' : Row _ K × ℕ => (∀ k < x.right.length, Alike (y.1.left k) (y'.1.left k)) ∧ Alike y.1.rest y'.1.rest)
    (List.forall₂_iff_get.2 ⟨by simpa using h.length_eq, fun i a b => by simpa using h.get (i := i) (by simpa using a) (by simpa using b)⟩)
  have m {q : Row _ _ × ℕ} (hq : q ∈ x.rows.zipIdx) := s.2 q.1 (List.fst_mem_of_mem_zipIdx hq)
  refine ⟨fun k => ?_, fun k => ?_, ?_⟩ <;> simp only [less, Sheet.start, Pi.sub_apply, ← n]
  · split_ifs with hk
    · exact sum_sub (φ := fun y u => ω y.2 * y.1.left k (x.shape.wires u e)) (φ' := fun y u => ω y.2 * y.1.left k (x'.shape.wires u e'))
        (l.imp fun q q' w => by simpa only [← w.2.1, mul_sub] using mem_mul (ω q.2) (alike_wires _ hn ((m w.2.2).1 k hk) (w.1.1 k hk) e e'))
    · exact ⟨0, fun _ => sub_self _⟩
    · exact ⟨0, fun _ => sub_self _⟩
  · simpa only [List.map_nil, List.append_nil] using getD_sub (M := constant (η × (Mask → K)) K)
      (l := x.right) (l' := x'.right) (φ := fun (φ : _ → K) u => φ (x.shape.wires u e)) (φ' := fun φ u => φ (x'.shape.wires u e'))
      ((with_mem hs).imp fun φ φ' w => alike_wires _ hn (s.1 φ w.2) w.1 e e') [] k
  · have := mem_neg (sum_sub (φ := fun y u => ω y.2 * y.1.rest (x.shape.wires u e)) (φ' := fun y u => ω y.2 * y.1.rest (x'.shape.wires u e'))
      (l.imp fun q q' w => by simpa only [← w.2.1, mul_sub] using mem_mul (ω q.2) (alike_wires _ hn (m w.2.2).2 w.1.2 e e')))
    convert this using 2
    ring
theorem cut_less (d d' : Triple Unit K) (n : ℕ) : less (cut d n) (cut d' n) = cut (less d d') n := by
  simp only [less, cut, Triple.mk.injEq, and_true]
  constructor <;> funext u k <;> simp only [Pi.sub_apply] <;> split_ifs <;> simp
theorem size_eq (n : x.right.length = x'.right.length) (b : x.blocks = x'.blocks) (l : ℕ) : x.size l = x'.size l := by
  induction l <;> simp only [Sheet.size, *]
end Grids.Shape
open Grids Grids.Shape

theorem Grids.gridDelta : GridDelta := fun G S S' t t' c ok s => by
  refine ⟨deltaAffine G S t c ok s, fun hb hn hs ha hc hx => ?_⟩
  have at' (n : ℕ) : t[n]?.map (·.2 c) = t'[n]?.map (·.2 c) := by rw [← List.getElem?_map, hc, List.getElem?_map]
  have co (n : ℕ) : coin t' c n = coin t c n := by
    have := congrArg (fun o => (o.map (·.2)).getD 0) (at' n)
    simp only [Option.map_map] at this; exact this.symm
  have we : weight t' c = weight t c := funext fun p => by
    have := congrArg (fun o => (o.map fun y => y.1.1 (G.pair c p).1).getD 0) (at' 0)
    simp only [Option.map_map] at this; exact this.symm
  have hb' (c) : (shape S c).blocks = (shape S' c).blocks := hb c
  have de : depth (shape S') = depth (shape S) := by simp only [depth, hb']
  have main (n : ℕ) : Inside (constant _ _) fun h => less (folded S t c h n) (folded S' t' c h n) := by
    induction n with
    | zero =>
      simp only [folded, we]
      exact start_near (s c) (by simpa only [Sheet.shape, List.length_map] using hn) hs ha _ _ _
    | succ n ih =>
      simp only [folded, ← hb', ← size_eq hs.length_eq (hb c), co, cut_less, next_less]
      exact inside_cut (ih.next (fun m => ⟨said t c (n + 1) m - said t' c (n + 1) m, fun u => by simp⟩) ..) _
  obtain ⟨⟨x, hX⟩, ⟨y, hY⟩, z, hZ⟩ : _ ∧ _ ∧ _ := ⟨(main (shape S c).blocks.length).1 0, (main (shape S c).blocks.length).2.1 0,
    (main (shape S c).blocks.length).2.2⟩
  have pl : (shape S' c).Plain ↔ (shape S c).Plain := by
    simp only [shape, Form.plain_iff, ← List.length_eq_zero_iff, hs.length_eq, ha.length_eq]
  simp only [less, Pi.sub_apply, sub_eq_iff_eq_add] at hX hY hZ
  by_cases p : (shape S c).Plain
  · exact ⟨-z, fun u => by simp only [delta, pl, if_pos p, ← hb', hZ]; ring⟩
  · exact ⟨said t c (depth (shape S) + 1) 0 * y - z + coin t c (depth (shape S) + 1) * x, fun u => by
      simp only [delta, pl, if_neg p, ← hb', de, ← hx, co, hX, hY, hZ]; ring⟩

end RobustTools
