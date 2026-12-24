import Gyre.Party.Many.Statement.Translator
import Gyre.Records.Proof.TypedSeats
import Gyre.Party.Proof.AlgebraTyped
/-! # Sets of members as rising lists of their numbers -/
noncomputable section
namespace Gyre.Party.Many
open Common Classical Finset
open Gyre.Engine (Setup Party Poly)
export Gyre.Records.Typed (num setOf mem_setOf)
open Gyre.Records.Typed (numbers member num_same mem_numbers numbers_length)
variable {p : Setup} {c : Reshare.Committee p} {G D : Finset (Party p)} {i j : Party p}

theorem cast_num (c : Reshare.Committee p) (j : Party p) : (num c j : Fq) = c.point j := ZMod.natCast_zmod_val _
theorem num_iff (ok : c.Ok) (hi : i ∈ c.members) (hj : j ∈ c.members) : num c i = num c j ↔ i = j := ⟨num_same ok hi hj, fun e => e ▸ rfl⟩
theorem num_mem_numbers (ok : c.Ok) (hG : G ⊆ c.members) (hj : j ∈ c.members) : num c j ∈ numbers c G ↔ j ∈ G :=
  mem_numbers.trans ⟨fun ⟨_, hi, e⟩ => num_same ok (hG hi) hj e ▸ hi, fun h => ⟨j, h, rfl⟩⟩
theorem numbers_perm (c : Reshare.Committee p) (G : Finset (Party p)) : (numbers c G).Perm (G.toList.map (num c)) :=
  ((List.perm_ext_iff_of_nodup (Records.Typed.roll_nodup ..) G.nodup_toList).2 fun _ => Records.Typed.mem_ordered.trans mem_toList.symm).map _
theorem numbers_nodup (ok : c.Ok) (hG : G ⊆ c.members) : (numbers c G).Nodup :=
  (numbers_perm c G).nodup_iff.2 (G.nodup_toList.map_on fun _ hi _ hj => num_same ok (hG (mem_toList.1 hi)) (hG (mem_toList.1 hj)))
theorem numbers_rises (ok : c.Ok) (hG : G ⊆ c.members) : (numbers c G).Pairwise (· < ·) := by
  have le : (numbers c G).Pairwise (· ≤ ·) := List.pairwise_map.2 ((List.pairwise_mergeSort (le := fun a b => decide ((c.point a).val ≤ (c.point b).val))
    (fun _ _ _ a b => by simp only [decide_eq_true_eq] at *; omega) (fun _ _ => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _).imp of_decide_eq_true)
  exact (le.and (numbers_nodup ok hG)).imp fun h => lt_of_le_of_ne h.1 h.2
theorem numbers_setOf (ok : c.Ok) {l : List ℕ} (rise : l.Pairwise (· < ·)) (mem : ∀ x ∈ l, ∃ j ∈ c.members, num c j = x) :
    numbers c (setOf c l) = l :=
  eq_of_rises (numbers_rises ok (Records.Typed.setOf_subset ..)) rise fun x => mem_numbers.trans
    ⟨fun ⟨_, hj, e⟩ => e ▸ (mem_setOf.1 hj).2, fun hx => let ⟨j, hj, e⟩ := mem x hx; ⟨j, mem_setOf.2 ⟨hj, e ▸ hx⟩, e⟩⟩
theorem numbers_erase (ok : c.Ok) (hG : G ⊆ c.members) (hj : j ∈ c.members) : numbers c (G.erase j) = (numbers c G).erase (num c j) :=
  eq_of_rises (numbers_rises ok ((erase_subset ..).trans hG)) ((numbers_rises ok hG).sublist List.erase_sublist) fun x => by
    rw [(numbers_nodup ok hG).mem_erase_iff, mem_numbers, mem_numbers]
    exact ⟨fun ⟨i, hi, e⟩ => e ▸ ⟨fun k => ne_of_mem_erase hi (num_same ok (hG (mem_of_mem_erase hi)) hj k), i, mem_of_mem_erase hi, rfl⟩,
      fun ⟨n, i, hi, e⟩ => ⟨i, mem_erase.2 ⟨fun k => n (k ▸ e.symm), hi⟩, e⟩⟩
theorem sum_numbers {M : Type} [AddCommMonoid M] (c : Reshare.Committee p) (G : Finset (Party p)) (g : ℕ → M) :
    ((numbers c G).map g).sum = ∑ j ∈ G, g (num c j) := by
  rw [((numbers_perm c G).map g).sum_eq, List.map_map, sum_map_toList]; rfl
theorem prod_numbers {M : Type} [CommMonoid M] (c : Reshare.Committee p) (G : Finset (Party p)) (g : ℕ → M) :
    ((numbers c G).map g).prod = ∏ j ∈ G, g (num c j) := by
  rw [((numbers_perm c G).map g).prod_eq, List.map_map, prod_map_toList]; rfl
theorem weight_numbers (ok : c.Ok) (hG : G ⊆ c.members) (hj : j ∈ c.members) : weight (numbers c G) 0 (num c j) = c.weight G j := by
  rw [weight_def, ← numbers_erase ok hG hj, prod_numbers, Reshare.Committee.weight]
  refine prod_congr rfl fun i _ => ?_
  rw [cast_num, cast_num, Nat.cast_zero, zero_sub, ← neg_sub (c.point i), inv_neg, neg_mul_neg]
/-- A rising list among the numbers of a set is the list of a subset. -/
theorem sub_numbers (ok : c.Ok) (hD : D ⊆ c.members) {l : List ℕ} (rise : l.Pairwise (· < ·)) (mem : ∀ x ∈ l, x ∈ numbers c D) :
    numbers c (setOf c l) = l ∧ setOf c l ⊆ D :=
  ⟨numbers_setOf ok rise fun x hx => let ⟨j, hj, e⟩ := mem_numbers.1 (mem x hx); ⟨j, hD hj, e⟩,
    fun _ hj => (num_mem_numbers ok hD (mem_setOf.1 hj).1).1 (mem _ (mem_setOf.1 hj).2)⟩
theorem parties_numbers (ok : c.Ok) (hD : D ⊆ c.members) {b k l} (h : parties b k (numbers c D) = some l) :
    numbers c (setOf c l) = l ∧ setOf c l ⊆ D :=
  let ⟨_, _, _, rise, mem⟩ := parties_some h; sub_numbers ok hD rise fun x hx => (mem x hx).2.2
/-- The group of a block is the list of 2f + 1 dealers. -/
theorem group_numbers (ok : c.Ok) (hD : D ⊆ c.members) {b k f req} (h : request b k (numbers c D) f = some req) (n : ℕ) :
    numbers c (setOf c (req.group f n)) = req.group f n ∧ setOf c (req.group f n) ⊆ D ∧ #(setOf c (req.group f n)) = 2 * f + 1 := by
  obtain ⟨act, -, many, -⟩ := request_some h
  obtain ⟨-, -, -, rise, mem⟩ := parties_some act
  have sub := group_sublist req f n
  obtain ⟨e, s⟩ := sub_numbers ok hD (rise.sublist sub) fun x hx => (mem x (sub.subset hx)).2.2
  exact ⟨e, s, by rw [← numbers_length c, e, group_length many]⟩

/-! ## The polynomial through f + 1 points -/
variable {P : List ℕ} {u : List (List Fq)} {f : ℕ}
theorem poly_high (h : Points P) (full : P.length = f + 1) (n : ℕ) {e : Fin (p.f + 1)} (he : f < e.val) : poly p P u n e = 0 :=
  Polynomial.coeff_eq_zero_of_degree_lt ((Lagrange.degree_interpolate_lt _ h.injOn).trans_le
    (by exact_mod_cast (List.toFinset_card_le P).trans (full.trans_le he)))
theorem within_eq (h : Points P) (full : P.length = f + 1) (hf : f ≤ p.f) (n : ℕ) : within (p := p) f P u n = poly p P u n := by
  have few : P.length ≤ p.f + 1 := by omega
  have at' {k} (hk : k < P.length) : entry P u (P.getD k 0) = u.getD k [] := by
    rw [List.getD_eq_getElem _ _ hk, entry, h.1.idxOf_getElem]
  obtain ⟨low, spec⟩ := epsilon_spec (p := fun q : Poly p => (∀ e, f < e.val → q e = 0) ∧
      ∀ k < P.length, ∑ e, q e * (P.getD k 0 : Fq) ^ e.val = (u.getD k []).getD n 0)
    ⟨poly p P u n, fun _ => poly_high h full n, fun k hk => by
      rw [poly_point h few n (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk), at' hk]⟩
  unfold within
  generalize (epsilon _ : Poly p) = y at low spec ⊢
  have coeff (k : Fin (p.f + 1)) : y.poly.coeff k = y k := by simp [Engine.Poly.poly, Polynomial.coeff_monomial, Fin.val_inj]
  have deg : y.poly.degree < (#P.toFinset : ℕ) := by
    rw [List.toFinset_card_of_nodup h.1, full]
    refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun k _ => ?_)
    by_cases hk : f < k.val
    · simp [low k hk]
    · exact (Polynomial.degree_monomial_le _ _).trans_lt (by exact_mod_cast (by omega : k.val < f + 1))
  have := Lagrange.eq_interpolate_of_eval_eq (fun a => (entry P u a).getD n 0) h.injOn deg fun a ha => by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 ha)
    rw [← List.getD_eq_getElem _ 0 hk, at' hk, ← spec k hk]; simp [Engine.Poly.poly, Polynomial.eval_finsetSum]
  funext k; rw [← coeff, this]; rfl
theorem cut_poly (h : Points P) (full : P.length = c.f + 1) (n : ℕ) : c.cut (poly p P u n) = poly p P u n := by
  funext e; unfold Reshare.Committee.cut; split
  · rfl
  · exact (poly_high h full n (by omega)).symm
theorem through_member (h : Points P) (len : u.length = P.length) (few : P.length ≤ p.f + 1) (j : Party p) (n : ℕ) :
    through P u (num c j) n = (List.range n).map fun k => c.at (poly p P u k) j := by
  simp only [through_interp h.1 len, eval_interp h few, cast_num, Reshare.Committee.at]
end Gyre.Party.Many
