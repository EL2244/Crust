import Refine.SeedEngine.Statement.LinkJoined
import Refine.SeedEngine.Proof.Link.Honest
import Refine.SeedEngine.Proof.Link.Tally
import Refine.SeedEngine.Proof.Tree
import Refine.SeedEngine.Proof.Honest.Curve
/-! # The rows of the link state that the tree accepts -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Joined
open Aeneas Aeneas.Std Rust seed_engine Finset Classical Function
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof hiding cell
open Refine.SeedEngine.Batch.Proof.Link
open _root_.SeedEngine (slack leaf claimed gammaWeight Stage parts indexOf hat AcceptsAt extend extendIndex)
open Common (Bytes)
variable {P : Plan} {x v : Mem} {d : Dealer} {y : Linked} {χ : ℕ → Expo} {g : Bytes}

theorem foldl_keep {α : Type} {f : (ℕ → Vec) → α → ℕ → Vec} {w : ℕ} : ∀ {l : List α}, (∀ a ∈ l, ∀ u, f u a w = u w) → ∀ u, l.foldl f u w = u w
  | [], _, _ => rfl
  | a :: l, h, u => by rw [List.foldl_cons, foldl_keep fun b hb => h b (by simp [hb]), h a (by simp)]
theorem foldl_set {α : Type} {f : (ℕ → Vec) → α → ℕ → Vec} {w : ℕ} {a : α} {e : Vec} (ha : ∀ u, f u a w = e) :
    ∀ {l : List α}, (∀ b ∈ l, b ≠ a → ∀ u, f u b w = u w) → ∀ u, (a ∈ l ∨ u w = e) → l.foldl f u w = e
  | [], _, u, h => by simpa using h
  | b :: l, h, u, h' => by
    rw [List.foldl_cons]
    refine foldl_set ha (fun c hc => h c (by simp [hc])) _ ?_
    by_cases c : b = a
    · exact .inr (by rw [c]; exact ha u)
    · rcases h' with h' | h'
      · exact .inl ((List.mem_cons.1 h').resolve_left (Ne.symm c))
      · exact .inr ((h b (by simp) c u).trans h')
/-- The four wires of a dealer. -/
def four (d : Dealer) : List ℕ := [d.left.val, d.right.val, d.claims.val, d.last.val]
theorem four_nodup (h : RowsApart P) (hd : d ∈ dealers P) : (four d).Nodup := (List.nodup_flatMap.1 h).1 d hd
theorem four_apart (h : RowsApart P) (hd : d ∈ dealers P) {d'} (hd' : d' ∈ dealers P) (ne : d' ≠ d) {w} (hw : w ∈ four d) : w ∉ four d' :=
  fun c => @List.Pairwise.forall _ (fun a b => List.Disjoint (four a) (four b)) _ ⟨fun _ _ h => h.symm⟩ (List.nodup_flatMap.1 h).2 _ hd _ hd'
    ne.symm _ hw c
/-- A row of the first line. -/
def rowOf (d : Dealer) (f : ℕ → K) : Vec := .k ((List.range d.depth.val).map fun k => f (ending k))
theorem rows_at (h : RowsApart P) (hd : d ∈ dealers P) (x : Mem) :
    (rowsOf P y g χ x).points d.left.val = rowOf d (fun i => (partOf P x d i).1) ∧
    (rowsOf P y g χ x).points d.right.val = rowOf d (fun i => (partOf P x d i).2) ∧
    (rowsOf P y g χ x).points d.claims.val = rowOf d (fun i => (stage P g χ x d i).c) ∧
    (rowsOf P y g χ x).points d.last.val = .k ((List.range P.terms.slots.val).map (lastPart P y g χ x d)) := by
  have n := four_nodup h hd
  simp only [four, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at n
  have key : ∀ w ∈ four d, w ≠ d.last.val → ∀ e, (∀ u, firstLine P g χ x u d w = e) → (rowsOf P y g χ x).points w = e := fun w hw ne e he => by
    refine (foldl_keep (fun b hb u => update_of_ne ?_ _ _) _).trans (foldl_set he (fun b hb c u => ?_) _ (.inl hd))
    · rintro rfl
      by_cases c : b = d
      · exact ne (c ▸ rfl)
      · exact four_apart h hd hb c hw (by simp [four])
    · have := four_apart h hd hb c hw
      simp only [four, List.mem_cons, List.not_mem_nil, or_false, not_or] at this
      simp only [firstLine, update_of_ne this.1, update_of_ne this.2.1, update_of_ne this.2.2.1]
  refine ⟨key _ (by simp [four]) n.1.2.2 _ fun u => ?_, key _ (by simp [four]) n.2.1.2 _ fun u => ?_,
    key _ (by simp [four]) n.2.2.1 _ fun u => ?_, foldl_set (a := d) (fun u => update_self ..) (fun b hb c u => update_of_ne ?_ _ _) _ (.inl hd)⟩
  · simp only [firstLine, update_of_ne n.1.1, update_of_ne n.1.2.1, update_self, rowOf]
  · simp only [firstLine, update_of_ne n.2.1.1, update_self, rowOf]
  · simp only [firstLine, update_self, rowOf]
  · intro e
    exact four_apart h hd hb c (w := d.last.val) (by simp [four]) (by simp [four, e])

theorem exists_layer : ∀ {d i : ℕ}, i < parts d → ∃ k < d, ∃ m ≤ k, i = parts k + m
  | 0, i, h => by simp [SeedEngine.parts] at h
  | d + 1, i, h => by
    rw [SeedEngine.Proof.LinkTree.parts_succ] at h
    by_cases c : i < parts d
    · obtain ⟨k, h1, m, h2, e⟩ := exists_layer c
      exact ⟨k, by omega, m, h2, e⟩
    · exact ⟨d, by omega, i - parts d, by omega, by omega⟩
theorem ending_lt : ∀ {d k : ℕ}, k < d → ending k < parts d
  | d + 1, k, h => by
    rw [SeedEngine.Proof.LinkTree.parts_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with c | rfl
    · have := ending_lt c; omega
    · unfold ending; omega
theorem ends_iff (c : K) (p : ℕ → K × K) (z : ℕ → K) (d : ℕ) (Q : ℕ → Prop) :
    (∀ i < parts d, (Stage.afterAt first c p z i).Ends → Q i) ↔ ∀ k < d, Q (ending k) := by
  refine ⟨fun h k hk => h _ (ending_lt hk) ?_, fun h i hi e => ?_⟩
  · obtain ⟨a, b⟩ := SeedEngine.Proof.TreeAt.after_lengths first c p z (le_refl k)
    rw [Stage.Ends, ending, a, b]
  · obtain ⟨k, h1, m, h2, rfl⟩ := exists_layer hi
    obtain ⟨a, b⟩ := SeedEngine.Proof.TreeAt.after_lengths first c p z h2
    rw [Stage.Ends, a, b] at e
    obtain rfl : m = k := by omega
    exact h m h1

/-- The term of leaf n in the last row. -/
def termAt (P : Plan) (y : Linked) (χ : ℕ → Expo) (pt : ℕ → Vec) (d : Dealer) (n : ℕ) : K :=
  ((leafCells P y χ d)[n]?.map fun c => (gen ^ c.2.2.val + 1) * (pt c.1).ks.getD c.2.1 0).getD 0
theorem last_total (hp : Framed P) (h : LinkOk P) (hd : d ∈ dealers P) :
    ∑ s ∈ range P.terms.slots.val, lastPart P y g χ x d s = (stage P g χ x d (parts d.depth.val)).c + 1 +
      ∑ n ∈ range (leafCells P y χ d).length, eqAt (stage P g χ x d (parts d.depth.val)).u n * termAt P y χ x.points d n := by
  simp only [lastPart, sum_add_distrib, sum_mapIdx]
  rw [sum_ite_eq', if_pos (mem_range.2 hp.slots_bounds.1), sum_comm]
  congr 1
  refine sum_congr rfl fun n hn => ?_
  have hn := mem_range.1 hn
  obtain ⟨c, hw⟩ := leaf_is h (h.dealers d hd) (cell_wire (List.getElem_mem hn))
  simp only [termAt, List.getElem?_eq_getElem hn, Option.map_some, Option.getD_some]
  rw [sum_ite_eq, if_pos (mem_range.2 (hp.nodes _ hw.1).2.2.2.1), mul_assoc]
theorem extend_leaves (h : LinkOk P) (hd : d ∈ dealers P) (e : ∀ w ∈ leafWires P d, v.points w = v.values w) {u : List K}
    (hu : u.length = d.depth.val) : extend u (leaves P y χ v d) =
      1 + ∑ n ∈ range (leafCells P y χ d).length, eqAt u n * termAt P y χ v.points d n := by
  have D := h.dealers d hd
  have le : (leafCells P y χ d).length ≤ 2 ^ u.length := by rw [cells_length h D, hu]; exact (depth_facts h D).2.2.2.1
  have a : leaves P y χ v d = fun b => (fun n => 1 + termAt P y χ v.points d n) (indexOf b) := by
    funext b
    simp only [leaves, termAt, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases c : (leafCells P y χ d)[indexOf b]? with
    | none => simp
    | some c' => simp [leaf, e _ (cell_wire (List.mem_of_getElem? c)), mul_comm]
  rw [a, SeedEngine.Proof.TreeAt.extend_indexOf u fun n => 1 + termAt P y χ v.points d n, ext_add, ext_one]
  congr 1
  refine (sum_subset (range_subset_range.2 le) fun n _ hn => ?_).symm
  rw [termAt, List.getElem?_eq_none (by simpa using hn)]
  simp

theorem rowsAccept : RowsAccept := by
  intro P y g χ v hp h ha d hd e
  obtain ⟨e1, e2, e3, e4⟩ := rows_at (y := y) (g := g) (χ := χ) ha hd v
  rw [RowsHold, e1, e2, e3, e4, AcceptsAt, ends_iff]
  refine and_congr ?_ ?_
  · simp only [rowOf, Vec.mul, Vec.k.injEq, List.zipWith_map, List.zipWith_self, List.map_inj_left, List.mem_range]
    rfl
  · rw [Vec.ks, list_range, last_total hp h hd]
    have hu := (SeedEngine.Proof.TreeAt.after_lengths first (claimOf χ d (noteAt P v)) (partOf P v d)
      (linkCoin g d.owner.val (pair (replyAt P v d.list.val).ks)) (Nat.zero_le d.depth.val)).1
    rw [Nat.add_zero] at hu
    rw [extend_leaves h hd e hu, add_assoc]
    exact CharTwo.add_eq_zero

/-! ## On points -/
section Points
variable {R : Type} [CommRing R] {z : ℕ → R} {a : R} {S f : ℕ}
theorem stage_shares {z : ℕ → K} {a c : K} {p : ℕ → ℕ → K × K} {p' : ℕ → K × K} {coin : ℕ → K}
    (h : ∀ i, OnCurve z a S f (fun j => (p j i).1) (p' i).1 ∧ OnCurve z a S f (fun j => (p j i).2) (p' i).2) (i : ℕ) :
    OnCurve z a S f (fun j => (Stage.afterAt first c (p j) coin i).c) (Stage.afterAt first c p' coin i).c := by
  induction i with
  | zero => exact .const ..
  | succ i ih =>
    have e (j) := SeedEngine.Proof.TreeAt.after_points first c (p j) coin c p' i
    simp only [Stage.afterAt, step_first, Stage.Ends, (e _).1, (e _).2]
    by_cases c' : (Stage.afterAt first c p' coin i).u.length ≤ (Stage.afterAt first c p' coin i).s.length <;> simp only [c', ↓reduceIte]
    · exact (h i).1.add (((h i).1.add (h i).2).mul_left _)
    · exact (ih.add ((h i).1.mul_left _)).add ((h i).2.mul_left _)
theorem row_shares {s : ℕ} {r : ℕ → ℕ → K} {r' : ℕ → K} (h : ∀ i, OnCurve (pointE (deg P)) (slotE P.terms s) S f (r · i) (r' i)) :
    Shares P .K d.depth.val s S f (fun j => rowOf d (r j)) (rowOf d r') := by
  refine ⟨by simp [rowOf, Vec.Fills], fun j _ => by simp [rowOf, Vec.Fills], fun i => ⟨?_, .zero .., .zero ..⟩⟩
  by_cases c : i < d.depth.val
  · simpa [rowOf, Vec.ks, List.getD_eq_getElem?_getD, c] using h (ending i)
  · simpa [rowOf, Vec.ks, List.getD_eq_getElem?_getD, c] using OnCurve.zero ..
end Points

theorem rowShares {x : ℕ → Mem} {S f : ℕ} (ha : RowsApart P) (hu : ∀ j ∈ members S, (x j).publics = v.publics) (hd : d ∈ dealers P)
    (hl : ∀ i, OnCurve (pointE (deg P)) (slotE P.terms 0) S f (fun j => ((x j).points (listWire P d)).ks.getD i 0)
      ((v.points (listWire P d)).ks.getD i 0))
    (hw : ∀ w ∈ leafWires P d, ∀ i, OnCurve (pointE (deg P)) (slotE P.terms (node P w).slot.val) S f (fun j => ((x j).points w).ks.getD i 0)
      ((v.points w).ks.getD i 0)) :
    (∀ w ∈ [d.left.val, d.right.val, d.claims.val], Shares P .K d.depth.val 0 S f (fun j => (rowsOf P y g χ (x j)).points w)
      ((rowsOf P y g χ v).points w)) ∧
    ∀ s, OnCurve (pointE (deg P)) (slotE P.terms s) S f (fun j => ((rowsOf P y g χ (x j)).points d.last.val).ks.getD s 0)
      (((rowsOf P y g χ v).points d.last.val).ks.getD s 0) := by
  have r (m : Mem) := rows_at (y := y) (g := g) (χ := χ) ha hd m
  have hp (i) : OnCurve (pointE (deg P)) (slotE P.terms 0) S f (fun j => (partOf P (x j) d i).1) (partOf P v d i).1 ∧
      OnCurve (pointE (deg P)) (slotE P.terms 0) S f (fun j => (partOf P (x j) d i).2) (partOf P v d i).2 := ⟨hl _, hl _⟩
  have hc (i) : OnCurve (pointE (deg P)) (slotE P.terms 0) S f (fun j => (stage P g χ (x j) d i).c) (stage P g χ v d i).c :=
    (stage_shares hp i).congr (fun j hj => by unfold stage noteAt replyAt; rw [hu j hj]) rfl
  have hs (i) : ∀ j ∈ members S, (stage P g χ (x j) d i).u = (stage P g χ v d i).u := fun j hj => by
    simp only [stage, replyAt, hu j hj]
    exact (SeedEngine.Proof.TreeAt.after_points ..).1
  refine ⟨fun w hw => ?_, fun s => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · simp only [(r _).1]; exact row_shares fun i => (hp i).1
    · simp only [(r _).2.1]; exact row_shares fun i => (hp i).2
    · simp only [(r _).2.2.1]; exact row_shares hc
  · simp only [(r _).2.2.2, Vec.ks]
    by_cases c : s < P.terms.slots.val
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range c, Option.map_some, Option.getD_some, lastPart, sum_mapIdx]
      refine OnCurve.add ?_ (.sum _ fun n hn => ?_)
      · split
        · rename_i e; subst e; exact (hc _).add (.const ..)
        · exact .zero ..
      · have hn := mem_range.1 hn
        simp only [List.getElem?_eq_getElem hn, Option.map_some, Option.getD_some]
        split
        · rename_i e
          have := (hw _ (cell_wire (List.getElem_mem hn)) (leafCells P y χ d)[n].2.1).mul_left
            (eqAt (stage P g χ v d (parts d.depth.val)).u n * (gen ^ (leafCells P y χ d)[n].2.2.val + 1))
          rw [e] at this
          exact this.congr (fun j hj => by rw [hs _ j hj, List.getD_eq_getElem?_getD]) (by rw [List.getD_eq_getElem?_getD])
        · exact .zero ..
    · simpa [List.getD_eq_getElem?_getD, c] using OnCurve.zero ..

end Refine.SeedEngine.Batch.Proof.Joined
