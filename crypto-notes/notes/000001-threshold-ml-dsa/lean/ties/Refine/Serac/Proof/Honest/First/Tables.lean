import Refine.Serac.Proof.Honest.Points
import Refine.Serac.Proof.Terms.Both
import Refine.Serac.Proof.Lengths
/-! # Lists of values as tables: shifts, bytes and sums -/
noncomputable section
namespace Refine.Serac.Proof.Honest.One
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical
open Refine.Serac.Terms.Proof (tab tab_self tab_congr zeros_eq shift_eq shift_tab range_get zip_range rep rep_run)
open Refine.NunatakCores (Pads Ident deg)
open Refine.NunatakCores.Proof.Honest (cancel sum_listed mem_listed mapM_map sum_upTo sign_K fold_residues many_len)
open Refine.SeedEngine.Batch (listed)
open Common (Bytes)
open Refine.Mldsa (read)

variable {n : ℕ × ℕ} {P : ℕ → Six} {Q : ℕ → K}
/-- The values that two streams give. -/
def pads (n : ℕ × ℕ) (s t : Tape) : Both := ((Both.zeros n).shift s t 1).getD default

theorem tab_p {i : ℕ} (h : i < n.1) : (tab n P Q).p[i]! = P i := range_get P h
theorem tab_k {i : ℕ} (h : i < n.2) : (tab n P Q).k[i]! = Q i := range_get Q h
theorem shift_some {s t σ y} (e : (tab n P Q).shift s t σ = some y) :
    y = tab n (fun i => P i + σ • (pads n s t).p[i]!) fun i => Q i + (pads n s t).k[i]! := by
  have : ∃ w, (Both.zeros n).shift s t 1 = some w := by
    rw [shift_eq] at e
    rw [zeros_eq, shift_eq]
    simp only [tab, List.length_map, List.length_range, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e ⊢
    obtain ⟨p, hp, k, hk, -⟩ := e
    exact ⟨_, p, hp, k, hk, rfl⟩
  obtain ⟨w, hw⟩ := this
  rw [(shift_tab hw).2.2, Option.some.injEq] at e
  rw [← e, pads, hw, Option.getD_some]
theorem fold_some (s t : ℕ → Tape) (σ : ℕ → ℤ) : ∀ (L : List ℕ) {P Q y}, L.foldlM (fun x l => x.shift (s l) (t l) (σ l)) (tab n P Q) = some y →
    y = tab n (fun i => P i + (L.map fun l => σ l • (pads n (s l) (t l)).p[i]!).sum) fun i => Q i + (L.map fun l => (pads n (s l) (t l)).k[i]!).sum
  | [], _, _, _, e => by cases e; simp
  | a :: L, _, _, _, e => by
    rw [List.foldlM_cons] at e
    obtain ⟨w, ew, e⟩ := Option.bind_eq_some_iff.1 e
    rw [shift_some ew] at e
    rw [fold_some s t σ L e]
    simp only [List.map_cons, List.sum_cons, add_assoc]

theorem six_block : ∀ (l : List Six) (i : ℕ), i < l.length → sixFrom ((l.flatMap sixCoeffs).drop (6 * i)) = l[i]!
  | a :: l, 0, _ => by
    obtain ⟨l6, -, e⟩ := SeedEngine.Proof.sixCoeffs_spec a
    rw [List.getElem!_cons_zero]
    refine Eq.trans ?_ e
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc := Finset.mem_range.1 hc
    simp [List.flatMap_cons, List.getElem?_append_left (show c < (sixCoeffs a).length by omega)]
  | a :: l, i + 1, h => by
    rw [List.flatMap_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (SeedEngine.Proof.sixCoeffs_spec a).1,
      six_block l i (by simpa using h), List.getElem!_cons_succ]
theorem coeffs_length (l : List Six) : (l.flatMap sixCoeffs).length = 6 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, (SeedEngine.Proof.sixCoeffs_spec a).1, ih, List.length_cons]; ring
theorem unpack_sixes (l : List Six) : unpackP (6 * l.length) (sixesBytes l) = some (l.flatMap sixCoeffs) := by
  have lt : ∀ x ∈ l.flatMap sixCoeffs, x < wideP := fun x hx => let ⟨a, _, h⟩ := List.mem_flatMap.1 hx; (SeedEngine.Proof.sixCoeffs_spec a).2.1 x h
  have := Batch.Proof.Codes.unpack_pack (w := 49) (l := l.flatMap sixCoeffs) fun x hx => (lt x hx).trans (by decide)
  rw [coeffs_length] at this
  rw [unpackP, sixesBytes, this, Option.filter_some, if_pos (decide_eq_true lt)]
theorem write_length : (tab n P Q).write.length = bothBytes n := by
  rw [Both.write, List.length_append, Lengths.sixes_length, Rel.flat_length]; simp [tab, bothBytes]
theorem parse_tab : Both.parse n (tab n P Q).write = some (tab n P Q) := by
  have ls : (sixesBytes (tab n P Q).p).length = bothBytes (n.1, 0) := by rw [Lengths.sixes_length]; simp [tab, bothBytes]
  have u := unpack_sixes (tab n P Q).p
  rw [show (tab n P Q).p.length = n.1 by simp [tab]] at u
  rw [Both.parse, if_pos write_length, Both.write, List.take_left' ls, u, Option.map_some]
  refine congrArg some (tab_congr (fun i hi => ?_) fun i hi => ?_)
  · rw [six_block _ i (by simpa [tab] using hi), tab_p hi]
  · have := Rel.flat_block kBytes 32 Rel.kBytes_len (tab n P Q).k i [] (by simpa [tab] using hi)
    rw [List.append_nil] at this
    rw [← List.drop_drop, List.drop_left' ls, this, Batch.Proof.Terms.kOf_kBytes, tab_k hi]
theorem add_tab (P' : ℕ → Six) (Q' : ℕ → K) : (tab n P Q).add (tab n P' Q') = tab n (fun i => P i + P' i) fun i => Q i + Q' i := by
  simp [Both.add, tab, List.zipWith_map, List.zipWith_self]
theorem foldl_tab {ι : Type} (A : ι → ℕ → Six) (B : ι → ℕ → K) : ∀ (L : List ι) (P Q), (L.map fun j => tab n (A j) (B j)).foldl Both.add (tab n P Q) =
    tab n (fun i => P i + (L.map (A · i)).sum) fun i => Q i + (L.map (B · i)).sum
  | [], _, _ => by simp
  | a :: L, P, Q => by
    rw [List.map_cons, List.foldl_cons, add_tab, foldl_tab A B L]
    simp only [List.map_cons, List.sum_cons, add_assoc]
theorem sum_tab {ι : Type} (L : List ι) (m : ι → Bytes) (A : ι → ℕ → Six) (B : ι → ℕ → K) (h : ∀ j ∈ L, m j = (tab n (A j) (B j)).write) :
    (tab n P Q).sum n (L.map m) = some (tab n (fun i => P i + (L.map (A · i)).sum) fun i => Q i + (L.map (B · i)).sum) := by
  rw [Both.sum, List.mapM_map, mapM_map _ (fun j => tab n (A j) (B j)) fun j hj => by rw [Function.comp_apply, h j hj, parse_tab],
    Option.map_some, foldl_tab]

/-- Piece number k of a string of pieces with the stated lengths. -/
theorem piece {α : Type} (w : α → ℕ) : ∀ (l : List α) (r : List Bytes), r.map List.length = l.map w → ∀ k (h : k < l.length),
    (r.flatten.drop ((l.take k).map w).sum).take (w l[k]) = r[k]!
  | a :: l, b :: r, e, 0, _ => by
    simp only [List.map_cons, List.cons.injEq] at e
    simp [List.take_left' e.1]
  | a :: l, b :: r, e, k + 1, h => by
    simp only [List.map_cons, List.cons.injEq] at e
    rw [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons, ← List.drop_drop, List.drop_left' e.1, List.getElem_cons_succ,
      piece w l r e.2 k (by simpa using h), List.getElem!_cons_succ]
/-- The coordinator's sums of messages that list tables of the stated sizes. -/
theorem summed_tabs (sizes : List (ℕ × ℕ)) (H : List ℕ) (msg : ℕ → Bytes) (A : ℕ → ℕ → ℕ → Six) (B : ℕ → ℕ → ℕ → K)
    (h : ∀ j ∈ H, msg j = (sizes.zipIdx.map fun x => (tab x.1 (A j x.2) (B j x.2)).write).flatten) :
    ∃ X, summed sizes (H.map msg) = some X ∧ ∀ k (hk : k < sizes.length),
      X.getD k none' = tab sizes[k] (fun i => (H.map (A · k i)).sum) fun i => (H.map (B · k i)).sum := by
  have len (j) : (sizes.zipIdx.map fun x => (tab x.1 (A j x.2) (B j x.2)).write).map List.length = sizes.map bothBytes := by
    refine List.ext_getElem (by simp) fun k _ _ => by simp [write_length]
  refine ⟨sizes.zipIdx.map fun x => tab x.1 (fun i => (H.map (A · x.2 i)).sum) fun i => (H.map (B · x.2 i)).sum, ?_, fun k hk => by simp [hk]⟩
  rw [summed, if_pos fun m hm => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hm
    rw [h j hj, List.length_flatten, len]]
  refine mapM_map _ _ fun x hx => ?_
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  have hk' : k < sizes.length := by simpa using hk
  simp only [List.getElem_zipIdx, zero_add]
  rw [List.map_map, zeros_eq, sum_tab H _ (A · k) (B · k) fun j hj => by
    rw [Function.comp_apply, h j hj, piece bothBytes sizes _ (len j) k hk']; simp [hk']]
  simp

end Refine.Serac.Proof.Honest.One
