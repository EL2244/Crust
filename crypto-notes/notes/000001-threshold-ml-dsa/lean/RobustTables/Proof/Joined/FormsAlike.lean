import RobustTables.Proof.Joined.FormsAffine

/-! # Joined accounts: a summary fixes `Δ` up to its constant term -/
noncomputable section
namespace RobustTables
open Finset Function Classical Common RobustTools
open RobustTools.Checks (said coin omega depth Straight)
open RobustTools.Proof.Form (constant mem_mul Inside less next_less alike_wires getD_sub sum_sub with_mem start_less)
open SeedEngine (Triple)
namespace Groups.Shape
variable {η K : Type} [CommRing K] {A : Submodule K (η → K)} {x x' : Grouped η K}

/-- Rows that agree up to constants, factor by factor. -/
def Near (y y' : Quad (η × (ℕ → K)) K × ℕ) : Prop :=
  List.Forall₂ (fun z z' => RobustTools.Alike z.1 z'.1 ∧ RobustTools.Alike z.2 z'.2) y.1.prods y'.1.prods ∧ RobustTools.Alike y.1.rest y'.1.rest
theorem zipIdx_snd {ι ι' : Type} {l : List ι} {l' : List ι'} {n : ℕ} {r : ι × ℕ → ι' × ℕ → Prop} (h : List.Forall₂ r (l.zipIdx n) (l'.zipIdx n)) :
    List.Forall₂ (fun y y' => r y y' ∧ y.2 = y'.2 ∧ y ∈ l.zipIdx n) (l.zipIdx n) (l'.zipIdx n) :=
  List.forall₂_iff_get.2 ⟨h.length_eq, fun i a b => ⟨h.get a b, by simp, List.get_mem ..⟩⟩
/-- The relation passes to the rows without shared factors, and to the other factors. -/
theorem near_lines (n : x.shared.length = x'.shared.length) (h : List.Forall₂ Near x.spread.all x'.spread.all) :
    List.Forall₂ (fun q q' => (Near (q.1.toQuad, q.2) (q'.1.toQuad, q'.2) ∧ ∀ g < x.shared.length, RobustTools.Alike (q.1.other g) (q'.1.other g)) ∧
      q.2 = q'.2 ∧ q ∈ (lines x).zipIdx) (lines x).zipIdx (lines x').zipIdx := by
  rw [spread_all, spread_all, List.forall₂_map_left_iff, List.forall₂_map_right_iff] at h
  refine zipIdx_snd (h.imp fun q q' k => ⟨⟨?_, k.2⟩, fun g hg => ?_⟩)
  · have := List.forall₂_drop x.shared.length k.1
    simp only [Prod.map_fst, Row.spread] at this
    rwa [List.drop_left' (by simp), List.drop_left' (by simp [n])] at this
  · have := (k.1.get (i := g) (by simp [Row.spread]; omega) (by simp [Row.spread]; omega)).1
    simp only [Prod.map_fst, Row.spread, List.get_eq_getElem] at this
    rwa [List.getElem_append_left (by simpa using hg), List.getElem_append_left (by simpa using n ▸ hg), List.getElem_mapIdx, List.getElem_mapIdx] at this
/-- The two first claims differ by constants. -/
theorem start_near (s : ∀ z ∈ x.spread.all, z.1.All (Affine A)) (hn : x.spread.inner.length = x'.spread.inner.length)
    (hs : List.Forall₂ RobustTools.Alike x.shared x'.shared) (h : List.Forall₂ Near x.spread.all x'.spread.all) (ω e e' : ℕ → K) :
    Inside (constant _ K) fun u : η × (Mask → K) =>
      less (x.start ω (x.spread.wires u e) (u.2 .last)) (x'.start ω (x'.spread.wires u e') (u.2 .last)) := by
  have n := hs.length_eq
  have l := near_lines n h
  have ha : List.Forall₂ (fun y y' => Near y y' ∧ y.2 = y'.2 ∧ y.1.All (Affine A)) x.own.all x'.own.all := by
    rw [own_all, own_all, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact l.imp fun q q' k => ⟨k.1.1, k.2.1, (all_lines s k.2.2).1⟩
  have pr : List.Forall₂ (fun z z' => z.1 = z'.1 ∧ (RobustTools.Alike z.2.1 z'.2.1 ∧ RobustTools.Alike z.2.2 z'.2.2) ∧ Affine A z.2.1 ∧ Affine A z.2.2)
      x.own.products x'.own.products :=
    List.rel_flatMap ha fun y y' k => List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
      ((with_mem k.1.1).imp fun _ _ w => ⟨k.2.1, w.1, k.2.2.1 _ w.2⟩))
  have own := start_less (M := constant _ K) ω (v := fun u => x.spread.wires u e) (v' := fun u => x'.spread.wires u e') (fun u => u.2 .last)
    (pr.imp fun z z' w => ⟨w.1, alike_wires _ hn w.2.2.1 w.2.1.1 _ _, alike_wires _ hn w.2.2.2 w.2.1.2 _ _⟩)
    (ha.imp fun y y' w => ⟨w.2.1, alike_wires _ hn w.2.2.2 w.1.2 _ _⟩)
  refine ⟨fun k => ?_, fun k => ?_, own.2.2⟩ <;> simp only [less, Grouped.start, Pi.sub_apply, ← n] <;> split_ifs with hk
  · simp only [others_sum]
    exact sum_sub (φ := fun y u => ω y.2 * y.1.other k (x.spread.wires u e)) (φ' := fun y u => ω y.2 * y.1.other k (x'.spread.wires u e'))
      (l.imp fun q q' w => by simpa only [← w.2.1, mul_sub] using mem_mul (ω q.2) (alike_wires _ hn ((all_lines s w.2.2).2 k hk).1 (w.1.2 k hk) e e'))
  · exact own.1 _
  · simpa only [List.map_nil, List.append_nil, Claim.wires] using getD_sub (M := constant (η × (Mask → K)) K) (φ := fun φ u => φ u.1) (φ' := fun φ u => φ u.1)
      (hs.imp fun φ φ' ⟨a, w⟩ => ⟨a, fun u => by simp [w]⟩) [] k
  · exact own.2.1 _
end Groups.Shape
open Groups Groups.Shape

theorem joinedDelta : JoinedDelta := fun G S S' t t' c ok s => by
  refine ⟨deltaAffine G S t c ok s, fun hb hn hs ha hc hx => ?_⟩
  have at' (n : ℕ) : t[n]?.map (·.2 c) = t'[n]?.map (·.2 c) := by rw [← List.getElem?_map, hc, List.getElem?_map]
  have co (n : ℕ) : coin t' c n = coin t c n := by
    have := congrArg (fun o => (o.map (·.2)).getD 0) (at' n)
    simp only [Option.map_map] at this; exact this.symm
  have we : omega t' c = omega t c := funext fun p => by
    have := congrArg (fun o => (o.map fun y => y.1.1 (G.pair c p).1 * y.1.2 (G.pair c p).2).getD 0) (at' 0)
    simp only [Option.map_map] at this; exact this.symm
  have hb' (c) : (spread S c).blocks = (spread S' c).blocks := hb c
  have de : depth (spread S') = depth (spread S) := by simp only [depth, hb']
  have main (n : ℕ) : Inside (constant _ _) fun h => less (folded S t c h n) (folded S' t' c h n) := by
    induction n with
    | zero =>
      simp only [folded, we]
      exact start_near (s c) (by simpa only [Grouped.spread, List.length_map] using hn) hs ha _ _ _
    | succ n ih =>
      simp only [folded, ← hb', co, next_less]
      exact ih.next (fun m => ⟨said t c (n + 1) m - said t' c (n + 1) m, fun u => by simp⟩) ..
  obtain ⟨⟨x, hX⟩, ⟨y, hY⟩, z, hZ⟩ : _ ∧ _ ∧ _ := ⟨(main (spread S c).blocks.length).1 0, (main (spread S c).blocks.length).2.1 0,
    (main (spread S c).blocks.length).2.2⟩
  have pr : List.Forall₂ (fun _ _ => True) (spread S c).products (spread S' c).products :=
    List.rel_flatMap ha fun y y' k => List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (k.1.imp fun _ _ _ => trivial))
  have pl : (spread S' c).Plain ↔ (spread S c).Plain := by
    simp only [Claim.Plain, ← List.length_eq_zero_iff, pr.length_eq]
  simp only [less, Pi.sub_apply, sub_eq_iff_eq_add] at hX hY hZ
  by_cases p : (spread S c).Plain
  · exact ⟨-z, fun u => by simp only [delta, pl, if_pos p, ← hb', hZ]; ring⟩
  · exact ⟨said t c (depth (spread S) + 1) 0 * y - z + coin t c (depth (spread S) + 1) * x, fun u => by
      simp only [delta, pl, if_neg p, ← hb', de, ← hx, co, hX, hY, hZ]; ring⟩

end RobustTables
