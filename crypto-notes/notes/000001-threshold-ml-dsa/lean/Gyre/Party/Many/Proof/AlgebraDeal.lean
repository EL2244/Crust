import Gyre.Records.Proof.TypedSeats
import Gyre.Party.Proof.AlgebraTyped
import Gyre.Reshare.Proof.Other
/-! # Numbers, readers of streams and sums of a header, for a committee with its own points -/
noncomputable section
namespace Gyre.Party.Many.Deal
open Common Classical Finset Polynomial
open Gyre.Circuit (nth)
open Gyre.Engine (Setup Ext Rows Poly Members trim header)
export Gyre.Records.Typed (num readers values mem_setOf)
open Gyre.Records.Typed (roll numbers ordered coefficients num_same roll_mem roll_nodup roll_same mem_numbers
  readers_mem readers_nodup readers_length)
variable {p : Setup} {c : Reshare.Committee p} {M : Members p} {i l : Engine.Party p} {G : Finset (Engine.Party p)}

theorem cast_num (c : Reshare.Committee p) (j) : ((num c j : ℕ) : Fq) = c.point j := ZMod.natCast_zmod_val _
theorem num_inj (ok : c.Ok) (hi : i ∈ c.members) (hl : l ∈ c.members) : num c i = num c l ↔ i = l := ⟨num_same ok hi hl, fun e => e ▸ rfl⟩
/-- The numbers of listed members rise. -/
theorem roll_rises (ok : c.Ok) (hM : ∀ i, (M i).isSome → i ∈ c.members) : ((roll c M).map (num c)).Pairwise (· < ·) := by
  have le : (roll c M).Pairwise fun a b => decide ((c.point a).val ≤ (c.point b).val) = true :=
    List.pairwise_mergeSort (fun a b c h k => by simp only [decide_eq_true_eq] at *; omega) (fun a b => by simp; omega) _
  refine List.pairwise_map.2 ((le.and (roll_nodup c M)).imp_of_mem fun ha hb h => lt_of_le_of_ne (of_decide_eq_true h.1) fun e => h.2 ?_)
  exact num_same ok (hM _ (roll_mem.1 ha)) (hM _ (roll_mem.1 hb)) e
theorem numbers_rises (ok : c.Ok) (hG : G ⊆ c.members) : (numbers c G).Pairwise (· < ·) :=
  roll_rises ok fun i hi => hG (by simpa using hi)
theorem roll_num (c : Reshare.Committee p) (M : Members p) : (roll c M).map (num c) = numbers c {i | (M i).isSome} :=
  congrArg _ (roll_same fun i => by by_cases h : (M i).isSome <;> simp [h])
/-- A rising list of numbers of members is the list of its set. -/
theorem numbers_setOf (ok : c.Ok) {L : List ℕ} (rise : L.Pairwise (· < ·)) (mem : ∀ a ∈ L, ∃ j ∈ c.members, num c j = a) :
    numbers c (Records.Typed.setOf c L) = L :=
  eq_of_rises (numbers_rises ok (Records.Typed.setOf_subset c L)) rise fun a => by
    rw [mem_numbers]
    exact ⟨fun ⟨j, hj, e⟩ => e ▸ (mem_setOf.1 hj).2, fun ha => let ⟨j, hj, e⟩ := mem a ha; ⟨j, mem_setOf.2 ⟨hj, e ▸ ha⟩, e⟩⟩
theorem num_mem_numbers (ok : c.Ok) (hG : G ⊆ c.members) (hl : l ∈ c.members) : num c l ∈ numbers c G ↔ l ∈ G :=
  mem_numbers.trans ⟨fun ⟨j, hj, e⟩ => num_same ok (hG hj) hl e ▸ hj, fun h => ⟨l, h, rfl⟩⟩
theorem idx_num (ok : c.Ok) {L : List (Engine.Party p)} (hL : ∀ j ∈ L, j ∈ c.members) (hl : l ∈ c.members) :
    (L.map (num c)).idxOf (num c l) = L.idxOf l := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp [List.idxOf_cons, ih fun j hj => hL j (List.mem_cons_of_mem _ hj), num_inj ok (hL a List.mem_cons_self) hl, Bool.cond_eq_ite]

section Seeded
variable {B : Batch} (ok : c.Ok) (hM : ∀ i, (M i).isSome → i ∈ c.members)
include ok hM
theorem seeded_iff (hB : B.listed = (roll c M).map (num c)) (hf : B.f = c.f) (hi : (M i).isSome) (many : c.f + 2 ≤ #{i | (M i).isSome})
    (hl : l ∈ c.members) : num c l ∈ B.seeded (num c i) ↔ l ∈ Records.seeded c M i := by
  have all : ∀ j ∈ roll c M, j ∈ c.members := fun j hj => hM j (roll_mem.1 hj)
  rw [show Records.seeded c M i = ((roll c M).rotate ((roll c M).idxOf i + 1)).take (c.f + 1) from rfl,
    mem_take_rotate (roll_nodup c M) (List.idxOf_lt_length_iff.2 (roll_mem.2 hi)) (by rwa [Records.Typed.roll_length]), Batch.seeded, hB, hf]
  simp only [List.mem_filter, List.mem_map, idx_num ok all hl, idx_num ok all (hM i hi), List.length_map, decide_eq_true_eq]
  exact and_congr_left' ⟨fun ⟨j, hj, e⟩ => num_same ok (all j hj) hl e ▸ hj, fun h => ⟨l, h, rfl⟩⟩
/-- The seeded parties on bytes are the readers of streams, by number. -/
theorem seeded_readers (hB : B.listed = (roll c M).map (num c)) (hf : B.f = c.f) (hi : (M i).isSome) (many : c.f + 2 ≤ #{i | (M i).isSome}) :
    B.seeded (num c i) = (readers c M i).map (num c) := by
  have e : B.seeded (num c i) = B.listed.filter (· ∈ B.seeded (num c i)) :=
    List.filter_congr fun a ha => by simp [Batch.seeded, ha]
  rw [e, readers]
  conv_lhs => enter [2]; rw [hB]
  rw [List.filter_map]
  exact congrArg _ (List.filter_congr fun j hj => by simpa using seeded_iff ok hM hB hf hi many (hM j (roll_mem.1 hj)))
theorem readers_member (h : l ∈ readers c M i) : l ∈ c.members := hM l (Records.seeded_listed (readers_mem.1 h))
theorem points_readers : Points ((readers c M i).map (num c)) :=
  ⟨(readers_nodup c M i).map_on fun _ a _ b => num_same ok (readers_member ok hM a) (readers_member ok hM b), fun a ha => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha; exact ZMod.val_lt _⟩
/-- Interpolation on bytes through the vectors of the readers reads the polynomials within the bound that take these values. -/
theorem through_polys (many : c.f + 1 ≤ #{i | (M i).isSome}) {v : List (List Fq)} (len : v.length = c.f + 1) {n : ℕ} (P : ℕ → Poly p)
    (cut : ∀ k < n, c.cut (P k) = P k) (fit : ∀ k < n, ∀ j ∈ readers c M i, c.at (P k) j = (v.getD ((readers c M i).idxOf j) []).getD k 0) (l) :
    through ((readers c M i).map (num c)) v (num c l) n = (List.range n).map fun k => c.at (P k) l := by
  have pts := points_readers (i := i) ok hM
  have full : ((readers c M i).map (num c)).length = c.f + 1 := by rw [List.length_map, readers_length many]
  rw [through_interp pts.1 (len.trans full.symm)]
  refine List.map_congr_left fun k hk => ?_
  have hk := List.mem_range.1 hk
  rw [interp, ← Lagrange.eq_interpolate_of_eval_eq (f := (P k).poly) _ pts.injOn (degree_le_natDegree.trans_lt (by
    rw [List.toFinset_card_of_nodup pts.1, full]; exact_mod_cast Nat.lt_succ_of_le (c.natDegree_of_cut (cut k hk)))) fun a ha => ?_,
    cast_num, c.eval_poly]
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
  rw [cast_num, c.eval_poly, fit k hk j hj, entry, idx_num ok (fun _ => readers_member ok hM) (readers_member ok hM hj)]
/-- The points that a dealer computes on bytes from the streams u are those of its polynomials. -/
theorem through_flat (many : c.f + 1 ≤ #{i | (M i).isSome}) {r : ℕ} (hr : r ≤ p.rows) (u : ℕ → List Fq) (l : Engine.Party p) :
    through ((readers c M i).map (num c)) (((readers c M i).map (num c)).map u) (num c l) (r + 16) =
      extract (p := p) r fun t => c.at (Records.through c M i fun j => embed r (u (num c j)) t) l := by
  rw [through_polys ok hM many (by rw [List.length_map, List.length_map, readers_length many])
    (fun k => Records.through c M i fun j => (u (num c j)).getD k 0) (fun _ _ => Records.cut_through ..) fun k _ j hj => by
      have := List.idxOf_lt_length_iff.2 hj
      rw [Records.through_at ok hM (readers_mem.1 hj), List.getD_eq_getElem (List.map _ _) _ (by simpa), List.getElem_map, List.getElem_map,
        List.getElem_idxOf], extract, List.range_add, List.map_append, List.map_map]
  congr 1 <;> refine List.map_congr_left fun k hk => ?_ <;> have := List.mem_range.1 hk
  · rw [nth, dif_pos (by omega)]; simp only [embed, if_pos this]
  · rw [nth, dif_pos (by omega), Function.comp]
    simp [embed, show ¬ p.rows + k < r by omega]
omit hM in
/-- The sums of a header as it is written: the values at the readers. -/
theorem typed_values (many : c.f + 1 ≤ #{i | (M i).isSome}) (σ : Fin (p.f + 1) → Ext Fq) :
    ((List.ofFn (values c M i σ)).take (c.f + 1)).map List.ofFn =
      (readers c M i).map fun l => List.ofFn (∑ e, c.point l ^ e.val • σ e) := by
  have := ok.2.2.2.1
  refine List.ext_getElem (by simp only [List.length_map, List.length_take, List.length_ofFn, readers_length many]; omega) fun k h h' => ?_
  have hk : k < c.f + 1 := by rwa [List.length_map, readers_length many] at h'
  rw [List.getElem_map, List.getElem_map, List.getElem_take, List.getElem_ofFn, values, if_pos (by exact Nat.le_of_lt_succ hk),
    List.getD_eq_getElem]
/-- A member interpolates the sums of a header at its own point. -/
theorem through_coefficients (many : c.f + 1 ≤ #{i | (M i).isSome}) {v : Fin (p.f + 1) → Ext Fq} (hv : ∀ e, c.f < e.val → v e = 0) (l) :
    through ((readers c M i).map (num c)) (((List.ofFn v).take (c.f + 1)).map List.ofFn) (num c l) 16 =
      List.ofFn (∑ e, c.point l ^ e.val • coefficients c M i v e) := by
  obtain ⟨cut, val⟩ := Records.Typed.coefficients_spec (i := i) ok hM many hv
  have le := ok.2.2.2.1
  rw [through_polys ok hM many (by simp only [List.length_map, List.length_take, List.length_ofFn]; omega)
    (fun k m => nth (coefficients c M i v m) k) (fun k hk => by
      simp only [nth, dif_pos hk]; exact Records.Typed.cut_at cut _) fun k hk j hj => by
      have lt := List.idxOf_lt_length_iff.2 hj
      conv_rhs => rw [← val, typed_values ok many]
      rw [List.getD_eq_getElem (List.map _ _) _ (by simpa), List.getElem_map, List.getElem_idxOf, List.getD_eq_getElem _ _ (by simpa),
        List.getElem_ofFn]
      simp only [Reshare.Committee.at, nth, dif_pos hk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact sum_congr rfl fun _ _ => mul_comm ..]
  exact List.ext_getElem (by simp) fun k h _ => by
    have hk : k < 16 := by simpa using h
    rw [List.getElem_ofFn]; simp [Reshare.Committee.at, nth, hk, Finset.sum_apply, mul_comm]
/-- The sums that an honest dealer writes are the values of the engine's header at the readers. -/
theorem header_values {r : ℕ} (hr : r ≤ p.rows) {u : ℕ → List Fq} (len : ∀ a, (u a).length = r + 16) (γ : Ext Fq) :
    ((readers c M i).map fun l => List.ofFn (∑ e, c.point l ^ e.val •
      (header r (fun t => Records.through c M i fun j => embed r (u (num c j)) t) γ).sigma e)) =
      (((readers c M i).map (num c)).map u).map fun s => List.ofFn (total γ s) := by
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun l hl => ?_
  rw [Reshare.header_passes', Function.comp, Function.comp, total_eq hr γ (len _), ← trim_embed]
  congr 2
  funext t
  unfold trim
  split_ifs
  · exact c.at_zero l
  · exact Records.through_at ok hM (readers_mem.1 hl) _
end Seeded
end Gyre.Party.Many.Deal
