import Model.Moves
import Model.Fields
set_option linter.unusedSectionVars false
namespace MM
open Lean.Grind

/-- specs/moulin-majority-bytes.md, section 4.1: the seeded places of the dealer at position d among the dealers (from 0) are
those at positions d + 1, … , d + f + 1 of the list of dealers, read in a circle. For a deal to new parties they are those at
positions d + 1, … , d + f' + 1 of the list of new places, read in a circle. -/
def circle {ι : Type} (L : List ι) (d dg : Nat) : List ι :=
  (List.range (dg + 1)).filterMap fun t => L[(d + 1 + t) % L.length]?

theorem circle_eq_map {ι : Type} {L : List ι} (hL : 0 < L.length) (d dg : Nat) :
    circle L d dg = (List.range (dg + 1)).map fun t => L[(d + 1 + t) % L.length]'(Nat.mod_lt _ hL) := by
  unfold circle
  rw [← List.filterMap_eq_map]
  congr 1
  funext t
  simp [List.getElem?_eq_getElem (Nat.mod_lt _ hL)]

theorem mod_inj_of_lt {a s t n : Nat} (hs : s < n) (ht : t < n) (h : (a + s) % n = (a + t) % n) : s = t := by
  have key : ∀ s t, s ≤ t → t < n → (a + s) % n = (a + t) % n → s = t := by
    intro s t hst ht h
    have h1 : n ∣ (a + t) - (a + s) := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h.symm)
    have h2 : a + t - (a + s) = t - s := by omega
    rw [h2] at h1
    have := Nat.eq_zero_of_dvd_of_lt h1 (by omega)
    omega
  rcases Nat.le_total s t with h' | h'
  · exact key s t h' ht h
  · exact (key t s h' hs h.symm).symm

theorem circle_spec {ι : Type} {L : List ι} (hL : L.Nodup) (d : Nat) {dg : Nat} (h : dg + 1 ≤ L.length) :
    circle L d dg ⊆ L ∧ (circle L d dg).Nodup ∧ (circle L d dg).length = dg + 1 := by
  have h0 : 0 < L.length := by omega
  rw [circle_eq_map h0]
  refine ⟨fun x hx => ?_, ?_, by simp⟩
  · obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx; exact List.getElem_mem _
  · apply nodup_map_of_injOn _ List.nodup_range
    intro s hs t ht e
    have e' := (List.getElem_inj hL).1 e
    exact mod_inj_of_lt (by have := List.mem_range.1 hs; omega) (by have := List.mem_range.1 ht; omega) e'

theorem circle_omits {ι : Type} [DecidableEq ι] {L : List ι} (hL : L.Nodup) {i : ι} (hi : i ∈ L) {dg : Nat}
    (h : dg + 2 ≤ L.length) : i ∉ circle L (L.idxOf i) dg := by
  have h0 : 0 < L.length := by omega
  rw [circle_eq_map h0]
  intro hx
  obtain ⟨t, ht, e⟩ := List.mem_map.1 hx
  have hd : L.idxOf i < L.length := List.idxOf_lt_length_of_mem hi
  have e2 : L[L.idxOf i] = i := List.getElem_idxOf hd
  have e3 := (List.getElem_inj hL).1 (e.trans e2.symm)
  have ht' := List.mem_range.1 ht
  have e4 : (L.idxOf i + (1 + t)) % L.length = (L.idxOf i + 0) % L.length := by
    rw [← Nat.add_assoc, e3, Nat.add_zero, Nat.mod_eq_of_lt hd]
  have := mod_inj_of_lt (by omega) h0 e4
  omega

/-- specs/moulin-majority-bytes.md, section 4.1: a count n takes nd = ⌈n/wd⌉ dealings. -/
def ndeal (c wd : Nat) : Nat := (c + wd - 1) / wd

theorem div_lt_ndeal {n c wd : Nat} (hw : 0 < wd) (hn : n < c) : n / wd < ndeal c wd := by
  unfold ndeal
  have h1 : n / wd + 1 = (n + wd) / wd := (Nat.add_div_right n hw).symm
  have h2 : (n + wd) / wd ≤ (c + wd - 1) / wd := Nat.div_le_div_right (by omega)
  omega

open Fields in
theorem lt_P_q {i : Nat} (h : i ≤ 256) : i < P ∧ i < q := by unfold P q; omega

/-- Places as a finite type, for the counting theorems: number i of the run, 1 ≤ i ≤ 256, is the place i − 1.
specs/moulin-majority.md, section 11: new party i takes the number 128 + i in the run and the point i on the new sharing. -/
def placePt {p : Nat} [Fields.FermatPrime p] (i : Fin 256) : Fields.Zp p := nat (i.val % 128 + 1)

theorem placePt_ne {p : Nat} [Fields.FermatPrime p] (hp : 256 < p) (i : Fin 256) : (placePt i : Fields.Zp p) ≠ 0 :=
  nat_ne_zero (by omega) (by omega)

theorem placePt_distinct {p : Nat} [Fields.FermatPrime p] (hp : 256 < p) {S : List (Fin 256)} (hS : S.Nodup)
    (h : (∀ i ∈ S, i.val < 128) ∨ ∀ i ∈ S, 128 ≤ i.val) : Distinct (placePt : Fin 256 → Fields.Zp p) S :=
  Distinct.of_inj hS fun i hi j hj e => by
    have := nat_inj (by omega) (by omega) e
    apply Fin.ext
    rcases h with h | h <;> have := h i hi <;> have := h j hj <;> omega

end MM
