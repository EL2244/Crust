import Gyre.Party.Many.Proof.Numbers
import Gyre.Reshare.Proof.KeyIs
import Gyre.Reshare.Proof.Pick
import Gyre.Records.Statement.Givers
/-! # The shares of a resharing: their layout by number and by party, and the decoder against the choice of givers -/
noncomputable section
namespace Gyre.Party.Many
open Common Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly)
open Gyre.Reshare (pick slice)
open Gyre.Records.Typed (everyone num_same)
variable {p : Setup} {c : Reshare.Committee p}

/-! ## The vector of a giver -/
theorem num_gift (c : Reshare.Committee p) (s1 : Vec 5 Fq) (τ : ℕ → Fq) (j : Party p) : gift c.f s1 τ (num c j) = Reshare.gift c s1 τ j := by
  simp only [gift, Reshare.gift, cast_num, smul_eq_mul]
theorem length_gift (f : ℕ) (s1 : Vec 5 Fq) (τ : ℕ → Fq) (j : ℕ) : (gift f s1 τ j).length = 1280 := List.length_ofFn
theorem slice_num (c : Reshare.Committee p) (s1 : Vec 5 Fq) (τ : ℕ → Fq) (j : Party p) :
    slice (Reshare.gifts c s1 τ) j = gift c.f s1 τ (num c j) := (Reshare.slice_gifts ..).trans (num_gift ..).symm
/-- The vector of the code holds the slices of the members in the order of their numbers. -/
theorem gifts_relaid {all : List ℕ} (h : (everyone c).map (num c) = all) (s1 : Vec 5 Fq) (τ : ℕ → Fq) :
    (everyone c).flatMap (slice (Reshare.gifts c s1 τ)) = all.flatMap (gift c.f s1 τ) := by
  rw [← h, List.flatMap_map]; exact congrArg (List.flatMap · _) (funext (slice_num c s1 τ))
theorem getD_blocks {f : ℕ → List Fq} (hf : ∀ j, (f j).length = 1280) {n j i : ℕ} (hj : j ∈ upTo n) (hi : i < 1280) :
    ((upTo n).flatMap f).getD (1280 * (j - 1) + i) 0 = (f j).getD i 0 := by
  obtain ⟨a, b⟩ := mem_upTo.1 hj
  rw [← Reshare.flatMap_slice f hf (upTo n) (j - 1) j (by rw [upTo, List.getElem?_range' (by omega)]; congr 1; omega)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, List.getElem?_drop]
/-- The value that the code sends to a member is the one in its slice. -/
theorem getD_gifts {n : ℕ} {j : Party p} (hj : num c j ∈ upTo n) (s1 : Vec 5 Fq) (τ : ℕ → Fq) {i : ℕ} (hi : i < 1280) :
    ((upTo n).flatMap (gift c.f s1 τ)).getD (1280 * (num c j - 1) + i) 0 = (slice (Reshare.gifts c s1 τ) j).getD i 0 := by
  rw [getD_blocks (length_gift _ _ _) hj hi, slice_num]
theorem gifts_congr {τ τ' : ℕ → Fq} (h : ∀ x < 1280 * c.f, τ x = τ' x) (s1 : Vec 5 Fq) : Reshare.gifts c s1 τ = Reshare.gifts c s1 τ' := by
  have e (j) : Reshare.gift c s1 τ j = Reshare.gift c s1 τ' j := by
    have (i : Fin (5 * 256)) : ∑ k ∈ range c.f, c.point j ^ (k + 1) • τ (1280 * k + i) = ∑ k ∈ range c.f, c.point j ^ (k + 1) • τ' (1280 * k + i) :=
      sum_congr rfl fun k hk => by have := mem_range.1 hk; rw [h _ (by omega)]
    simp only [Reshare.gift, this]
  unfold Reshare.gifts
  exact List.flatMap_congr fun j _ => e j

/-! ## The decoder -/
theorem card_setOf (ok : c.Ok) {L : List ℕ} (nd : L.Nodup) (mem : ∀ x ∈ L, ∃ j ∈ c.members, num c j = x) : #(setOf c L) = L.length := by
  rw [← List.toFinset_card_of_nodup nd, ← card_image_of_injOn (f := num c) fun i hi j hj =>
    num_same ok (mem_setOf.1 hi).1 (mem_setOf.1 hj).1]
  congr 1; ext x
  simp only [mem_image, mem_setOf, List.mem_toFinset]
  exact ⟨fun ⟨_, h, e⟩ => e ▸ h.2, fun h => let ⟨j, hj, e⟩ := mem x h; ⟨j, ⟨hj, e ▸ h⟩, e⟩⟩
/-- Interpolation at 0 through the first f + 1 vectors reads the polynomials through all of them. -/
theorem through_first {f : ℕ} {g : List (ℕ × List Fq)} (pts : Points (g.map (·.1))) (many : f + 1 ≤ g.length) {P : ℕ → Fq[X]} {k : ℕ}
    (hk : k < 1280) (deg : (P k).natDegree ≤ f) (on : ∀ a ∈ g, a.2.getD k 0 = (P k).eval (a.1 : Fq)) :
    (through ((g.take (f + 1)).map (·.1)) (g.map (·.2)) 0 1280).getD k 0 = (P k).coeff 0 := by
  have sub := (List.take_sublist (f + 1) g).map (·.1)
  have pt : Points ((g.take (f + 1)).map (·.1)) := ⟨pts.1.sublist sub, fun a h => pts.2 a (sub.subset h)⟩
  have cut : through ((g.take (f + 1)).map (·.1)) (g.map (·.2)) 0 1280 =
      through ((g.take (f + 1)).map (·.1)) ((g.take (f + 1)).map (·.2)) 0 1280 := by
    have : ((g.take (f + 1)).map (·.1)).zip (g.map (·.2)) = ((g.take (f + 1)).map (·.1)).zip ((g.take (f + 1)).map (·.2)) :=
      List.ext_getElem (by simp) fun i _ _ => by simp
    simp only [through, this]
  rw [cut, through_interp pt.1 (by simp), List.getD_eq_getElem _ _ (by simpa), List.getElem_map, List.getElem_range, coeff_zero_eq_eval_zero,
    Nat.cast_zero]
  refine congrArg _ (Lagrange.eq_interpolate_of_eval_eq _ pt.injOn (degree_le_natDegree.trans_lt ?_) fun x hx => ?_).symm
  · rw [List.toFinset_card_of_nodup pt.1, List.length_map, List.length_take, min_eq_left many]; exact_mod_cast Nat.lt_succ_of_le deg
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 hx)
    have lt : i < (g.take (f + 1)).length := by simpa using hi
    rw [entry, pt.1.idxOf_getElem, List.getD_eq_getElem (List.map _ _) _ (by simpa using lt), List.getElem_map, List.getElem_map]
    exact (on _ (List.mem_of_mem_take (List.getElem_mem lt))).symm
/-- All but `f` of the vectors lie on polynomials of degree `f`. -/
def Agree (f : ℕ) (l : List (ℕ × List Fq)) : Prop := ∃ g : List (ℕ × List Fq), g.Sublist l ∧ l.length ≤ g.length + f ∧ OnCurves f 1280 g
/-- The list on bytes holds the vectors of the givers, each beside its number. -/
structure Lists (c : Reshare.Committee p) (got : Party p → Option (List Fq)) (l : List (ℕ × List Fq)) : Prop where
  nodup : (l.map (·.1)).Nodup
  mem : ∀ a, a ∈ l ↔ ∃ i ∈ c.members, num c i = a.1 ∧ got i = some a.2
  members : ∀ i, (got i).isSome → i ∈ c.members
section Lists
variable {got : Party p → Option (List Fq)} {l g : List (ℕ × List Fq)} (ok : c.Ok) (L : Lists c got l)
include ok L
theorem Lists.at {i} (hg : g.Sublist l) (hi : i ∈ setOf c (g.map (·.1))) : ∃ v, got i = some v ∧ (num c i, v) ∈ g := by
  obtain ⟨hi, hn⟩ := mem_setOf.1 hi
  obtain ⟨a, ha, e⟩ := List.mem_map.1 hn
  obtain ⟨j, hj, e', k⟩ := (L.mem a).1 (hg.subset ha)
  obtain rfl := num_same ok hj hi (e'.trans e)
  exact ⟨_, k, e ▸ ha⟩
theorem Lists.card (hg : g.Sublist l) : #(setOf c (g.map (·.1))) = g.length :=
  (card_setOf ok (L.nodup.sublist (hg.map _)) fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    obtain ⟨j, hj, e, -⟩ := (L.mem a).1 (hg.subset ha)
    exact ⟨j, hj, e⟩).trans (List.length_map _)
theorem Lists.sub (hg : g.Sublist l) : setOf c (g.map (·.1)) ⊆ ({i | (got i).isSome} : Finset (Party p)) := fun i hi => by
  obtain ⟨v, e, -⟩ := L.at ok hg hi
  simp [e]
theorem Lists.all : #({i | (got i).isSome} : Finset (Party p)) = l.length := by
  rw [← L.card ok (.refl _)]
  refine congrArg _ (Subset.antisymm (fun i hi => ?_) (L.sub ok (.refl _)))
  have hi := (mem_filter.1 hi).2
  obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 hi
  exact mem_setOf.2 ⟨L.members i hi, List.mem_map.2 ⟨(num c i, v), (L.mem _).2 ⟨i, L.members i hi, rfl, e⟩, rfl⟩⟩
theorem Lists.fits (hg : g.Sublist l) {P : ℕ → Fq[X]}
    (h : ∀ k < 1280, (P k).natDegree ≤ c.f ∧ ∀ a ∈ g, a.2.getD k 0 = (P k).eval (a.1 : Fq)) :
    c.Through (fun i => (got i).getD []) (setOf c (g.map (·.1))) fun k e => (P k).coeff e := fun k => by
  obtain ⟨a, b⟩ := Reshare.coeff_spec ok (h k k.isLt).1
  refine ⟨a, fun i hi => ?_⟩
  obtain ⟨v, e, hv⟩ := L.at ok hg hi
  rw [b, ← cast_num, ← (h k k.isLt).2 _ hv]
  simp only [e, Option.getD_some]
/-- A set of givers that fits gives a sublist that fits and holds all vectors that fit with it. -/
theorem Lists.curve {G : Finset (Party p)} {P} (hG : G ⊆ ({i | (got i).isSome} : Finset (Party p))) (h : c.Through (fun i => (got i).getD []) G P) :
    ∃ g : List (ℕ × List Fq), g.Sublist l ∧ #G ≤ g.length ∧ OnCurves c.f 1280 g ∧ (c.f < #G → ∀ a ∈ l, OnCurves c.f 1280 (a :: g) → a ∈ g) := by
  let Q (k : ℕ) : Fq[X] := if hk : k < 5 * 256 then (P ⟨k, hk⟩).poly else 0
  let g := l.filter fun a => @decide (∀ k < 1280, a.2.getD k 0 = (Q k).eval (a.1 : Fq)) (propDecidable _)
  have eq (k) (hk : k < 5 * 256) : Q k = (P ⟨k, hk⟩).poly := dif_pos hk
  have deg (k) (hk : k < 1280) : (Q k).natDegree ≤ c.f := by rw [eq k hk]; exact c.natDegree_of_cut (h _).1
  have on (i) (hi : i ∈ G) : ∃ v, (num c i, v) ∈ g := by
    have hi' := (mem_filter.1 (hG hi)).2
    obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 hi'
    refine ⟨v, List.mem_filter.2 ⟨(L.mem _).2 ⟨i, L.members i hi', rfl, e⟩, @decide_eq_true _ (propDecidable _) fun k hk => ?_⟩⟩
    have := (h ⟨k, hk⟩).2 i hi
    simp only [e, Option.getD_some] at this
    rw [eq k hk, cast_num, c.eval_poly, this]
  have mem : G ⊆ c.members := fun i hi => L.members i (mem_filter.1 (hG hi)).2
  refine ⟨g, List.filter_sublist, (card_le_card fun i hi => ?_).trans (L.card ok List.filter_sublist).le,
    ⟨Q, fun k hk => ⟨deg k hk, fun a ha => @of_decide_eq_true _ (propDecidable _) (List.mem_filter.1 ha).2 k hk⟩⟩, fun many a ha ⟨R, hR⟩ => ?_⟩
  · obtain ⟨v, hv⟩ := on i hi
    exact mem_setOf.2 ⟨mem hi, List.mem_map.2 ⟨_, hv, rfl⟩⟩
  · refine List.mem_filter.2 ⟨ha, @decide_eq_true _ (propDecidable _) fun k hk => ?_⟩
    rw [(hR k hk).2 a List.mem_cons_self, Reshare.Committee.poly_eq ok mem many (hR k hk).1 (deg k hk) fun i hi => ?_]
    obtain ⟨v, hv⟩ := on i hi
    rw [← cast_num, ← (hR k hk).2 _ (List.mem_cons_of_mem _ hv)]
    exact @of_decide_eq_true _ (propDecidable _) (List.mem_filter.1 hv).2 k hk
/-- If the vectors of honest givers of a fit committee agree, then at most f vectors must be left out. -/
theorem Lists.agree (fit : c.Fit) (h : Records.Givers.OnDegree c got) : Agree c.f l := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨g, a, b, d, -⟩ := L.curve ok (G := ({i | (got i).isSome} : Finset (Party p)) \ p.C) (P := P) sdiff_subset fun k => ⟨(hP k).1, fun i hi => by
    obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (mem_filter.1 (mem_sdiff.1 hi).1).2
    simpa only [e, Option.getD_some] using (hP k).2 i (mem_sdiff.1 hi).2 v e⟩
  have few : #(({i | (got i).isSome} : Finset (Party p)) ∩ p.C) ≤ #(p.C ∩ c.members) :=
    card_le_card fun i hi => mem_inter.2 ⟨(mem_inter.1 hi).2, L.members i (mem_filter.1 (mem_inter.1 hi).1).2⟩
  have := card_sdiff_add_card_inter ({i | (got i).isSome} : Finset (Party p)) p.C
  unfold Reshare.Committee.Fit at fit
  exact ⟨g, a, by rw [← L.all ok]; omega, d⟩
/-- Then the decoder and the choice of givers give the same share, or both give none. -/
theorem Lists.pick_eq {r} (h : Agree c.f l) (D : Decodes c.f 1280 l r) : pick c {i | (got i).isSome} (fun i => (got i).getD []) =
    r.map fun g (k : Fin (5 * 256)) => (through ((g.take (c.f + 1)).map (·.1)) (g.map (·.2)) 0 1280).getD k 0 := by
  have all := L.all ok
  have J : ({i | (got i).isSome} : Finset (Party p)) ⊆ c.members := fun i hi => L.members i (mem_filter.1 hi).2
  rcases r with _ | g
  · refine Reshare.pick_eq_none.2 fun G hG many most ⟨P, hP⟩ => ?_
    obtain ⟨g, a, b, d, e⟩ := L.curve ok hG hP
    cases D.2 g a (by omega) (by omega) d (e (by omega))
  obtain ⟨sub, many, P, hP⟩ := D.1 g rfl
  obtain ⟨g', sub', most, Q, hQ⟩ := h
  have n := L.card ok sub; have n' := L.card ok sub'
  have T := L.fits ok sub hP; have T' := L.fits ok sub' hQ
  rw [← T.unique ok J (L.sub ok sub) (L.sub ok sub') (by omega) T'] at T'
  have a := card_le_card (subset_union_left (s₁ := setOf c (g.map (·.1))) (s₂ := setOf c (g'.map (·.1))))
  have b := card_le_card (subset_union_right (s₁ := setOf c (g.map (·.1))) (s₂ := setOf c (g'.map (·.1))))
  rw [Reshare.pick_unique ok J (union_subset (L.sub ok sub) (L.sub ok sub')) (by omega) (by omega) (P := fun k e => (P k).coeff e)
    fun k => ⟨(T k).1, fun i hi => (mem_union.1 hi).elim ((T k).2 i) ((T' k).2 i)⟩]
  refine congrArg some (funext fun k => (through_first ⟨L.nodup.sublist (sub.map _), fun x hx => ?_⟩ (by omega) k.isLt (hP k k.isLt).1
    (hP k k.isLt).2).symm)
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  obtain ⟨i, -, e, -⟩ := (L.mem a).1 (sub.subset ha)
  exact e ▸ ZMod.val_lt _
end Lists
end Gyre.Party.Many
