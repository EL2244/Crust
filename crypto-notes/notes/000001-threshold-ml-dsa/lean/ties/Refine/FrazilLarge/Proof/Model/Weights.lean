import Refine.FrazilLarge.Proof.Model.RowedRings
import Refine.FrazilLarge.Proof.Profile.Seats
/-! # Ranks and weights of the model -/
noncomputable section
namespace Refine.FrazilLarge.Model
open Aeneas Aeneas.Std Rust frazil_large Refine.SeedEngine Refine.LargeEngine Refine.LargeEngine.Proof Classical Finset
open frazil_large.profile (Profile)
open large_engine.base (Ring)
open Common (Vec)
open _root_.LargeTables (gain lead index Long)
open _root_.LargeTables.Wire (Rings Mine keepers share weighted cellOf)

variable {π : LargeTables.Profile}

/-! ## Ranks -/
theorem mem_listed {O : Finset π.Party} {l : π.Party} : l.val ∈ listed O ↔ l ∈ O := by
  simp [listed, Fin.val_inj]
theorem listed_rising (O : Finset π.Party) : (listed O).Pairwise (· < ·) :=
  List.pairwise_map.2 (O.sortedLT_sort.pairwise.imp fun h => h)
theorem idxOf_rising {L : List ℕ} (h : L.Pairwise (· < ·)) {x : ℕ} (hx : x ∈ L) : L.idxOf x = L.countP (· < x) := by
  induction L with
  | nil => simp at hx
  | cons a L ih =>
    rw [List.pairwise_cons] at h
    rcases eq_or_ne a x with rfl | ne
    · rw [List.idxOf_cons_self, List.countP_cons_of_neg (by simp), eq_comm, List.countP_eq_zero]
      exact fun b hb => by have := h.1 b hb; simp; omega
    · have m := (List.mem_cons.1 hx).resolve_left ne.symm
      rw [List.idxOf_cons_ne _ ne, List.countP_cons_of_pos (by simpa using h.1 x m), ih h.2 m]
/-- The rank of a member is its place in the list. -/
theorem rank_listed {O : Finset π.Party} {l : π.Party} (h : l ∈ O) : (listed O).idxOf l.val = #{l' ∈ O | l' < l} := by
  rw [idxOf_rising (listed_rising O) (mem_listed.2 h), listed, List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((O.sort_nodup _).filter _)]
  congr 1
  ext a
  simp
theorem keepers_iff (O : Finset π.Party) (l : π.Party) : l ∈ keepers O ↔ l.val ∈ (listed O).take (π.f + 1) := by
  rw [keepers, mem_filter]
  refine ⟨fun ⟨m, c⟩ => ?_, fun h => ?_⟩
  · rw [List.mem_take_iff_idxOf_lt (mem_listed.2 m), rank_listed m]; omega
  · have m := mem_listed.1 (List.mem_of_mem_take h)
    rw [List.mem_take_iff_idxOf_lt (mem_listed.2 m), rank_listed m] at h
    exact ⟨m, by omega⟩

/-! ## Weights -/
theorem prod_listed {M : Type} [CommMonoid M] (O : Finset π.Party) (j : π.Party) (f : ℕ → M) :
    (((listed O).filter (· ≠ j.val)).map f).prod = ∏ l ∈ O.erase j, f l.val := by
  rw [listed, List.filter_map, List.map_map, ← List.prod_toFinset _ ((O.sort_nodup _).filter _)]
  refine prod_congr ?_ fun _ _ => rfl
  ext a
  simp [Fin.val_inj, and_comm]
theorem inverse_prod {ι A : Type} [CommRing A] (s : Finset ι) (f : ι → A) : Ring.inverse (∏ k ∈ s, f k) = ∏ k ∈ s, Ring.inverse (f k) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [prod_insert h, prod_insert h, Ring.mul_inverse_rev, ih, mul_comm]
theorem map_inverse {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {x : A} (h : IsUnit x) : φ (Ring.inverse x) = Ring.inverse (φ x) := by
  obtain ⟨w, rfl⟩ := h
  rw [Ring.inverse_unit]
  exact (Ring.inverse_unit (Units.map φ.toMonoidHom w)).symm
/-- A weight of the model and one of the code have the same image, if slots and points have. -/
theorem weight_eq {σ : Ring} {t : large_engine.points.Terms} (v : Valid t) (hN : π.N = t.n.val) {P S : Type} [CommRing P] [CommRing S] (ψ : P →+* S) (φ : Pt σ →+* S)
    (x : SeedEngine.Points π.Party P) (hx : ∀ l, ψ (x.x l) = φ (pointAt t σ l)) {a : P} {s : ℕ} (ha : ψ a = φ (slotAt σ s)) (O : Finset π.Party) (j : π.Party) :
    ψ (x.weight a O j) = φ (weightOver σ t (listed O) j s) := by
  have u (l) (h : l ∈ O.erase j) : IsUnit (pointAt t σ j - pointAt t σ l.val) :=
    unit_points σ v (hN ▸ j.2) (hN ▸ l.2) (Fin.val_ne_of_ne (ne_of_mem_erase h).symm)
  have w : x.weight a O j = ∏ l ∈ O.erase j, (a - x.x l) * Ring.inverse (x.x j - x.x l) := by unfold SeedEngine.Points.weight; congr!
  rw [w, weightOver, prod_listed O j fun l => slotAt σ s - pointAt t σ l, prod_listed O j fun l => pointAt t σ j - pointAt t σ l,
    inverse_prod, ← prod_mul_distrib, map_prod, map_prod]
  refine prod_congr rfl fun l h => ?_
  rw [map_mul, map_mul, map_inverse ψ (x.apart j l (ne_of_mem_erase h).symm), map_inverse φ (u l h), map_sub, map_sub, map_sub, map_sub, ha, hx, hx]

variable {p : Profile} {R : Rings π} {ρ : Reading R} (hp : Listed p) (h : Reads ρ p) (O : Finset π.Party) (j : π.Party)
include hp h
theorem weight_short (s : R.σ) :
    R.short.pts.weight (R.short.slots.a s) O j = ρ.short (weightOver .Small p.terms (listed O) j (ρ.slot s)) :=
  weight_eq hp.valid h.sizes.1 (RingHom.id _) ρ.short _ (fun l => (h.points l).1) (h.slots.2 s).1 O j
theorem weight_Q (s : R.σ) : R.ptsQ.weight (R.slotsQ.a s) O j = coord .Q (weightOver .Q p.terms (listed O) j (ρ.slot s)) 0 :=
  (weight_eq hp.valid h.sizes.1 (RingHom.id _) toQ _ (fun l => (h.points l).2.2.1.trans (toQ_eq _).symm) ((h.slots.2 s).2.2.trans (toQ_eq _).symm) O j).trans
    (toQ_eq _)
theorem weight_K : ρ.k (R.ptsK.weight R.slotK O j) = intoK (weightOver .Bit p.terms (listed O) j 0) := by
  rw [← toK_eq]
  exact weight_eq hp.valid h.sizes.1 ρ.k toK _ (fun l => by rw [toK_eq, (h.points l).2.2.2]) (by rw [toK_eq, h.slots.1]) O j

end Refine.FrazilLarge.Model
