import Gyre.Party.Proof.AlgebraEnter
import Gyre.Keyed.Statement.Typed
import Gyre.Engine.Proof.Other
/-! # The forms on bytes against those of the typed party -/
noncomputable section
namespace Gyre.Party
open Common Classical Finset Polynomial
open Gyre.Circuit (nth)
open Gyre.Engine (Setup point Ext Rows Poly Members Plan View trim header)
open Gyre.Keyed
variable {p : Setup}

theorem typed_embed (r : ℕ) (v : List Fq) : Typed.embed (p := p) r v = embed r v := by
  funext t; unfold Typed.embed embed; split_ifs <;> first | rfl | omega
theorem typed_flat (r : ℕ) (w : Rows p Fq) : Typed.flat r w = extract r w := rfl
theorem typed_opens (c : Plan Fq) (V : View p) : Typed.opens c V = (marks c V).2.2 := by
  have : ∀ (y : Plan Fq × Bool × ℕ), (V.foldl (fun (x : (Plan Fq × Bool) × ℕ) e =>
      let y := x.1.1.after e; let l := x.1.2 || y.2
      ((y.1, l), match y.1 with | .show _ note _ => if l then (if note = [] then x.2 + 1 else 1) else 0 | _ => x.2))
      ((y.1, y.2.1), y.2.2)).2 = (V.foldl advance y).2.2 := by
    induction V with
    | nil => exact fun _ => rfl
    | cons e V ih =>
      intro y
      rw [List.foldl_cons, List.foldl_cons, ← ih]
      simp only [advance, arrive, Plan.after_eq, shownAt]
      congr 3
      cases (y.1.pre e).settle.1 <;> simp [Plan.front]
      cases y.2.1 <;> cases (y.1.pre e).settle.2 <;> simp <;> congr
  exact this (c, false, 0)

/-! ## Readers of streams and the polynomials through them -/
variable {M : Members p} {i : Engine.Party p}
/-- The points of the members whose values from dealer i are their streams alone. -/
abbrev readers (M : Members p) (i : Engine.Party p) : List ℕ := rising (seeded M i).toFinset
theorem map_readers (M : Members p) (i) : (Typed.readers M i).map num = readers M i :=
  eq_of_rises (List.pairwise_map.2 ((((List.pairwise_lt_finRange _).filter _).filter _).imp num_lt_num.2)) (rising_rises _) fun x => by
    simp only [readers, mem_rising, List.mem_map, Typed.readers, Typed.roll, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, List.mem_toFinset]
    exact exists_congr fun l => and_congr_left' (and_iff_right_of_imp fun h => (List.mem_filter.1 (List.mem_of_mem_take h)).2)
theorem length_readers (many : p.f + 1 ≤ #(listed M)) : (readers M i).length = p.f + 1 := by
  rw [readers, length_rising]
  exact (List.toFinset_card_of_nodup (links_seeded_nodup M i)).trans (links_seeded_length many)
theorem seeded_readers {B : Batch} (hB : B.listed = rising (listed M)) (hf : B.f = p.f) (hi : (M i).isSome)
    (many : p.f + 2 ≤ #(listed M)) : B.seeded (num i) = readers M i := (seeded_eq hB hf hi many).1
theorem through_at (hN : p.N ≤ 128) (many : p.f + 1 ≤ #(listed M)) (s : Engine.Party p → Fq) {l} (hl : l ∈ seeded M i) :
    (Keyed.through M i s).at l = s l := by
  have inj : Set.InjOn (point (p := p)) (seeded M i).toFinset := (Engine.point_injective hN).injOn
  have e : Keyed.through M i s = fun k : Fin (p.f + 1) => (Lagrange.interpolate (seeded M i).toFinset point s).coeff k := rfl
  have deg : (Lagrange.interpolate (seeded M i).toFinset point s).natDegree < p.f + 1 := by
    by_cases h0 : Lagrange.interpolate (seeded M i).toFinset point s = 0
    · simp [h0]
    · refine (natDegree_lt_iff_degree_lt h0).2 ((Lagrange.degree_interpolate_lt _ inj).trans_le ?_)
      exact_mod_cast ((length_rising _).symm.trans (length_readers many)).le
  rw [← Lagrange.eval_interpolate_at_node s inj (List.mem_toFinset.2 hl), eval_eq_sum_range' deg, e, Engine.Poly.at,
    Fin.sum_univ_eq_sum_range fun k => (Lagrange.interpolate (seeded M i).toFinset point s).coeff k * point l ^ k]
theorem keyed_through (hN : p.N ≤ 128) (many : p.f + 1 ≤ #(listed M)) {v : List (List Fq)} {c : ℕ} {s : Engine.Party p → Fq}
    (hs : ∀ l ∈ seeded M i, s l = (entry (readers M i) v (num l)).getD c 0) : Keyed.through M i s = poly p (readers M i) v c := by
  refine poly_unique (points_rising hN _) (length_readers many) fun a ha => ?_
  obtain ⟨l, hl, rfl⟩ := mem_rising.1 ha
  rw [← hs l (by simpa using hl), ← through_at hN many s (by simpa using hl), cast_num]; rfl
/-- The points that a dealer computes on bytes from the streams u are those of its polynomials. -/
theorem through_flat (hN : p.N ≤ 128) (many : p.f + 1 ≤ #(listed M)) {r : ℕ} (hr : r ≤ p.rows) (u : ℕ → List Fq) (l : Engine.Party p) :
    through (readers M i) ((readers M i).map u) (num l) (r + 16) =
      extract (p := p) r fun t => (Keyed.through M i fun j => embed r (u (num j)) t).at l := by
  have row (c : ℕ) (t : Fin (p.rows + 16)) (h : ∀ w, embed r w t = w.getD c 0) :
      poly p (readers M i) ((readers M i).map u) c = Keyed.through M i fun j => embed r (u (num j)) t :=
    (keyed_through hN many fun j hj => by rw [h, entry_map _ (by simpa [readers] using hj)]).symm
  rw [through_num (points_rising hN _) (List.length_map _) (length_readers many).le, extract, List.range_add, List.map_append,
    List.map_map]
  congr 1 <;> refine List.map_congr_left fun c hc => ?_ <;> have := List.mem_range.1 hc
  · rw [nth, dif_pos (by omega), row c ⟨c, by omega⟩ fun w => if_pos this]
  · rw [nth, dif_pos (by omega), Function.comp, row (r + c) ⟨p.rows + c, by omega⟩ fun w => by
      simp [embed, show ¬ p.rows + c < r by omega]]

/-! ## The sums of a header -/
theorem typed_values (many : p.f + 1 ≤ #(listed M)) (σ : Fin (p.f + 1) → Ext Fq) :
    (List.ofFn fun k => List.ofFn (Typed.values M i σ k)) = values (readers M i) σ := by
  have len : (Typed.readers M i).length = p.f + 1 := by rw [← List.length_map num, map_readers, length_readers many]
  rw [values, ← map_readers, List.map_map]
  refine List.ext_getElem (by simp only [List.length_ofFn, List.length_map, len]) fun k h h' => ?_
  rw [List.getElem_ofFn, List.getElem_map, Function.comp, cast_num, Typed.values, List.getD_eq_getElem]
theorem values_inj (hN : p.N ≤ 128) (many : p.f + 1 ≤ #(listed M)) : Function.Injective (Typed.values M i) := fun σ σ' e => by
  rw [← coefs_values (points_rising hN _) (length_readers (i := i) many) σ, ← coefs_values (points_rising hN _) (length_readers (i := i) many) σ']
  exact congrArg _ (by rw [← readers, ← typed_values many, ← typed_values many, e])
theorem values_coefficients (hN : p.N ≤ 128) (many : p.f + 1 ≤ #(listed M)) (v : Fin (p.f + 1) → Ext Fq) :
    Typed.values M i (Typed.coefficients M i v) = v ∧
      Typed.coefficients M i v = coefs p (readers M i) (List.ofFn fun k => List.ofFn (v k)) := by
  have e : Typed.values M i (coefs p (readers M i) (List.ofFn fun k => List.ofFn (v k))) = v := by
    have := (typed_values (i := i) many _).trans (values_coefs (v := List.ofFn fun k => List.ofFn (v k)) (points_rising hN _)
      (List.length_ofFn.trans (length_readers many).symm) (length_readers many).le
      (by simp only [List.forall_mem_ofFn_iff, List.length_ofFn, implies_true]))
    exact funext fun k => List.ofFn_injective (congrFun (List.ofFn_injective this) k)
  have spec := epsilon_spec (p := fun σ => Typed.values M i σ = v) ⟨_, e⟩
  exact ⟨spec, values_inj hN many (spec.trans e.symm)⟩
/-- The sums that an honest dealer writes are the values of the engine's header at the readers. -/
theorem header_values (hN : p.N ≤ 128) (many : p.f + 1 ≤ #(listed M)) {r : ℕ} (hr : r ≤ p.rows) {u : ℕ → List Fq}
    (len : ∀ a, (u a).length = r + 16) (γ : Ext Fq) :
    values (readers M i) (header r (fun t => Keyed.through M i fun j => embed r (u (num j)) t) γ).sigma =
      ((readers M i).map u).map fun s => List.ofFn (total γ s) := by
  rw [values, List.map_map]
  refine List.map_congr_left fun a ha => ?_
  obtain ⟨l, hl, rfl⟩ := mem_rising.1 ha
  rw [cast_num, Engine.header_passes, Function.comp, total_eq hr γ (len _), ← trim_embed]
  congr 2
  funext t
  unfold trim
  split_ifs
  · simp [Engine.Poly.at]
  · exact through_at hN many _ (by simpa using hl)

/-! ## Parts -/
/-- Pads added one member after another give the weighted value and the sum of the signed pads. -/
theorem foldl_pads {ι : Type} (up : ι → Prop) [DecidablePred up] (y : ι → ℕ → Fq) (l : List ι) (a : List Fq) :
    l.foldl (fun a i => a.mapIdx fun c v => if up i then v + y i c else v - y i c) a =
      a.mapIdx fun c v => v + (l.map fun i => if up i then y i c else -y i c).sum := by
  induction l generalizing a with
  | nil => exact List.ext_getElem (by simp) fun _ _ _ => by simp
  | cons i l ih =>
    rw [List.foldl_cons, ih]
    refine List.ext_getElem (by simp) fun c _ _ => ?_
    simp only [List.getElem_mapIdx, List.map_cons, List.sum_cons]
    split_ifs <;> ring
theorem part_eq (G : Finset (Engine.Party p)) (j : Engine.Party p) (pad : ℕ → ℕ → Fq) (a : List Fq) :
    (G.erase j).toList.foldl (fun a i => a.mapIdx fun c v => if j < i then v + pad (num i) c else v - pad (num i) c)
        (a.map (Engine.weight G j * ·)) =
      (List.range a.length).map fun c => weight (rising G) 0 (num j) * a.getD c 0 +
        (((rising G).erase (num j)).map fun l => if num j < l then pad l c else -pad l c).sum := by
  rw [foldl_pads (j < ·) fun i => pad (num i)]
  refine List.ext_getElem (by simp) fun c h _ => ?_
  simp only [List.getElem_mapIdx, List.getElem_map, List.getElem_range, weight_eq, ← rising_erase, sum_rising, num_lt_num,
    sum_map_toList]
  rw [List.getD_eq_getElem]
/-- The values of block k + 1 on bytes are the slice of block k of the typed party. -/
theorem block_slice {m k : ℕ} (hk : k < m) (v : List Fq) :
    (v.take (start v.length m (k + 1))).drop (start v.length m k) =
      (List.range ((k + 1) * v.length / m - k * v.length / m)).map fun c => v.getD (k * v.length / m + c) 0 := by
  have top : (k + 1) * v.length / m ≤ v.length := Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hk)
  refine List.ext_getElem (by simp [start, top]) fun c h _ => ?_
  simp only [List.getElem_drop, List.getElem_take, List.getElem_map, List.getElem_range, start]
  rw [List.getD_eq_getElem]
/-- The group of each block, numbered from 0, if the request wants it. -/
def blockGroups (p : Setup) (r : Request) (k : ℕ) : Option (Finset (Engine.Party p)) :=
  if k + 1 ∈ r.blocks then some (setOf p (r.group p.f (k + 1))) else none
theorem blockGroups_spec {b : Bytes} {k : ℕ} {D : Finset (Engine.Party p)} {req : Request}
    (h : request b k (rising D) p.f = some req) (c : ℕ) : ∀ G ∈ blockGroups p req c, G ⊆ D ∧ #G = 2 * p.f + 1 := by
  intro G hG
  unfold blockGroups at hG
  split_ifs at hG
  · cases hG; exact (group_spec h _).2
  · cases hG
/-- The wanted blocks, in order, are those with a group. -/
theorem blocks_range {b : Bytes} {k : ℕ} {D : Finset (Engine.Party p)} {req : Request} (h : request b k (rising D) p.f = some req) :
    req.blocks = ((List.range #D).filter fun c => (blockGroups p req c).isSome).map (· + 1) := by
  obtain ⟨-, -, -, rise, mem⟩ := parties_some (request_some h).2.1
  refine eq_of_rises rise (List.pairwise_map.2 ((List.pairwise_lt_range.filter _).imp Nat.succ_lt_succ)) fun c => ?_
  simp only [List.mem_map, List.mem_filter, List.mem_range, blockGroups, Option.isSome_ite]
  refine ⟨fun hc => ?_, fun ⟨a, ha, e⟩ => e ▸ by simpa using ha.2⟩
  have := mem_upTo.1 (mem c hc).2.2
  rw [length_rising] at this
  exact ⟨c - 1, ⟨by omega, by simpa [show c - 1 + 1 = c by omega] using hc⟩, by omega⟩
end Gyre.Party
