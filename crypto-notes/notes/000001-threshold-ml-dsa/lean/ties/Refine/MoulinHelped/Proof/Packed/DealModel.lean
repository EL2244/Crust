import Refine.MoulinHelped.Proof.Packed.DealClass
import Refine.MoulinHelped.Proof.Packed.DealStreams
open MoulinMajority MoulinHelped MoulinHelped.Packed
/-! # dealing.rs: the rows after the dealings are the model's values -/
noncomputable section
namespace Refine.Helped.Packed
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Aeneas.Std.ControlFlow
open Moulin.Engine (nth)
open Refine.Helped.Audit (Tab Is tab_slice tab_vec)
open Refine.Helped.Pk (weightG belowG prod_filter_ne)
variable {G : Setup} {H : Here G} {h : Bool} [Fact (modulus h).Prime]

theorem weight_half_list {ι : Type} (x : ι → ℕ) {L : List ι} (hL : L.Nodup) {a : ℕ} (ha : a < L.length) (e : ℕ) :
    half h (weight x L.toFinset L[a] e) = weightG (L.map fun j => ((x j : ℕ) : ZMod (modulus h))) a (e : ZMod (modulus h)) := by
  unfold weight weightG belowG
  rw [prod_filter_ne, prod_filter_ne, map_prod, ← prod_inv_distrib, ← prod_mul_distrib]
  simp only [List.length_map]
  have e1 : L.toFinset.erase L[a] = ((range L.length).erase a).image fun b => L.getD b (L[a]) := by
    ext j
    simp only [mem_erase, List.mem_toFinset, mem_image, mem_range]
    constructor
    · rintro ⟨hne, hj⟩
      obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hj
      exact ⟨b, ⟨fun h => hne (by subst h; rfl), hb⟩, by rw [List.getD_eq_getElem _ _ hb]⟩
    · rintro ⟨b, ⟨hba, hb⟩, rfl⟩
      rw [List.getD_eq_getElem _ _ hb]
      exact ⟨fun h => hba ((hL.getElem_inj_iff).1 h), List.getElem_mem hb⟩
  rw [e1, prod_image]
  · refine prod_congr rfl fun b hb => ?_
    simp only [mem_erase, mem_range] at hb
    rw [List.getD_eq_getElem _ _ hb.2, List.getD_eq_getElem _ _ (by simpa using ha), List.getD_eq_getElem _ _ (by simpa using hb.2), mul_comm]
    simp only [List.getElem_map, map_mul, map_sub, map_natCast, half_inv]
  · intro b hb c hc h
    simp only [coe_erase, coe_range, Set.mem_sdiff, Set.mem_Iio, Set.mem_singleton_iff] at hb hc
    simp only [List.getD_eq_getElem _ _ hb.1, List.getD_eq_getElem _ _ hc.1] at h
    exact (hL.getElem_inj_iff).1 h
/-- The value at e through the parties of s, in the half h, as the code's weighted sum over a list L of them. -/
theorem through_half_list {ι : Type} (x : ι → ℕ) {L : List ι} (hL : L.Nodup) {s : Finset ι} (hs : ∀ j, j ∈ s ↔ j ∈ L)
    (v : ι → Twin) (e : ℕ) :
    half h (through x s v e) = ∑ a : Fin L.length,
      weightG (L.map fun j => ((x j : ℕ) : ZMod (modulus h))) a (e : ZMod (modulus h)) * half h (v L[a]) := by
  obtain rfl : s = L.toFinset := by ext j; rw [hs, List.mem_toFinset]
  unfold through
  rw [map_sum, List.sum_toFinset _ hL, ← List.ofFn_getElem_eq_map, List.sum_ofFn]
  exact sum_congr rfl fun a _ => by rw [smul_eq_mul, map_mul, ← weight_half_list x hL a.2]; rfl

/-- Dealing g of the dealer at point x, in the half h, is its weighted column: polyAt on the drawn rows of its side. -/
theorem polyAt_poly (t : MoulinHelped.Task G) (i : Party G) (o : PartyState G) (b : Bool) (hk : o.streams = H.own.streams) (hi : H.l.party = i) (ht : H.l.task = t)
    (count g x : ℕ) (hg : g < count) :
    polyAt (drawnAt H (.point b) true (dealtTo t b) count h) count (pos t b i) (dealtTo t b).length (opens t b)
      ((dealtTo t b).map G.point) g (x : ZMod (modulus h)) = half h (Packed.poly t i o b x g) := by
  subst hi ht
  have nd := Packed.seats_nodup (t := H.l.task) b
  have e : nodesAt (pos H.l.task b H.l.party) (g % (dealtTo H.l.task b).length) (dealtTo H.l.task b).length (opens H.l.task b) =
      nodesAt (pos H.l.task b H.l.party) g (dealtTo H.l.task b).length (opens H.l.task b) := List.filter_congr fun j _ => by simp only [tells_mod]
  unfold polyAt Packed.poly
  dsimp only
  rw [through_half_list G.point (nodeParties_nodup H.l.task b H.l.party g) fun j => by rw [← List.mem_toFinset, nodeParties_toFinset], e]
  unfold nodeParties
  have mem : ∀ j ∈ nodesAt (pos H.l.task b H.l.party) g (dealtTo H.l.task b).length (opens H.l.task b),
      j < (dealtTo H.l.task b).length ∧ j ≠ pos H.l.task b H.l.party := fun j hj => by
    simp only [nodesAt, List.mem_filter, List.mem_range, decide_eq_true_eq] at hj; exact ⟨hj.1, hj.2.1⟩
  generalize nodesAt (pos H.l.task b H.l.party) g (dealtTo H.l.task b).length (opens H.l.task b) = N at mem ⊢
  have pts : (N.map fun j => ((((dealtTo H.l.task b).map G.point).getD j 0 : ℕ) : ZMod (modulus h))) =
      (N.map fun j => (dealtTo H.l.task b).getD j H.l.party).map fun j => ((G.point j : ℕ) : ZMod (modulus h)) := by
    rw [List.map_map]
    exact List.map_congr_left fun j hj => by
      simp only [Function.comp, List.getD_eq_getElem _ _ (mem j hj).1, List.getD_eq_getElem _ _ (show j < ((dealtTo H.l.task b).map G.point).length by simpa using (mem j hj).1), List.getElem_map]
  rw [pts, ← List.length_map (f := fun j => (dealtTo H.l.task b).getD j H.l.party), sum_range]
  refine sum_congr rfl fun a _ => ?_
  have ha : a.val < N.length := by simpa using a.2
  obtain ⟨j1, j2⟩ := mem _ (List.getElem_mem ha)
  rw [List.getD_eq_getElem _ _ ha, drawnAt, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hg, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hg,
    if_pos ⟨j1, fun c => j2 (by rw [List.getD_eq_getElem _ _ j1] at c; exact (nd.idxOf_getElem _ j1).symm.trans (congrArg (pos H.l.task b) c))⟩, hk]
  simp

/-- The dealt rows: the dealer's own row holds its polynomials at its point, each told row its entry, and each other row its draws. -/
theorem dealtRow_eq (t : MoulinHelped.Task G) (i : Party G) (o : PartyState G) (b : Bool) (hk : o.streams = H.own.streams) (hi : H.l.party = i) (ht : H.l.task = t)
    (count : ℕ) (hcount : count = Check.ceilDiv (if h then (Packed.count t b).2 else (Packed.count t b).1) (Packed.width t)) {j g : ℕ} (hj : j < (dealtTo t b).length) (hg : g < count) :
    dealtRow (drawnAt H (.point b) true (dealtTo t b) count h) count (pos t b i) (dealtTo t b).length (opens t b)
      ((dealtTo t b).map G.point) (count * j + g) =
      if (dealtTo t b)[j] = i then half h (Packed.poly t i o b (G.point i) g)
      else if tells (pos t b i) j g (dealtTo t b).length (opens t b) then half h (entry t i o b (dealtTo t b)[j] g)
      else half h (nth ((o.streams (dealtTo t b)[j]).1 (.point b)) g) := by
  have P := polyAt_poly (h := h) t i o b hk hi ht count g (G.point (dealtTo t b)[j]) hg
  subst hi ht
  have pj : pos H.l.task b (dealtTo H.l.task b)[j] = j := (Packed.seats_nodup b).idxOf_getElem _ _
  rw [dealtRow, drawnAt, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hg, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hg,
    List.getD_eq_getElem _ _ (show j < ((dealtTo H.l.task b).map G.point).length by simpa using hj), List.getElem_map, P, List.getD_eq_getElem _ _ hj]
  by_cases c : (dealtTo H.l.task b)[j] = H.l.party
  · rw [if_pos (.inl (by rw [← c, pj])), if_neg (fun d => d.2 c), if_pos c, c, sub_zero]
  · have ne : j ≠ pos H.l.task b H.l.party := fun d => c (by subst d; exact List.getElem_idxOf hj)
    rw [if_pos (show _ ∧ _ from ⟨hj, c⟩), if_neg c, ← hk]
    simp only [if_true]
    by_cases d : tells (pos H.l.task b H.l.party) j g (dealtTo H.l.task b).length (opens H.l.task b)
    · rw [if_pos (.inr d), if_pos d, entry, half_cut, if_pos (by rw [hcount] at hg; cases h <;> exact hg),
        if_pos ((mem_told H.l.task (List.getElem_mem hj) g).2 (pj.symm ▸ d)), map_sub]
    · rw [if_neg (fun x => x.elim ne d), if_neg d]
end Refine.Helped.Packed
