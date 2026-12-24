import Refine.MoulinMajorityFull.Proof.DealList
import Refine.MoulinMajorityFull.Proof.OpenHalf
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof
variable {m : ℕ} [Fact m.Prime] {G : Setup}

def rowsOf (h : Half m) (t : MoulinMajority.Task G) (y : Party G → Vals) (count : ℕ) : List (ZMod m) :=
  t.partyList.flatMap fun j => halfRow h (y j) count

theorem range_flatMap_rowAt (h : Half m) (t : MoulinMajority.Task G) (Y : Landing G) (count : ℕ) :
    (List.range t.partyList.length).flatMap (fun k => rowAt h t Y k count) = rowsOf h t Y.lst count := by
  unfold rowsOf List.flatMap
  congr 1
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_map, List.getElem_range, rowAt]
    rw [List.getElem?_eq_getElem (by simpa using h1)]

theorem halfRow_length (h : Half m) (v : Vals) (count : ℕ) : (halfRow h v count).length = count := by simp [halfRow]

theorem rowsOf_length (h : Half m) (t : MoulinMajority.Task G) (y : Party G → Vals) (count : ℕ) :
    (rowsOf h t y count).length = count * t.partyList.length := by
  unfold rowsOf
  have hx : ∀ x ∈ t.partyList.map (fun j => (halfRow h (y j) count).length), x = count := by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨j, _, rfl⟩ := hx
    exact halfRow_length h _ _
  rw [List.length_flatMap, List.sum_eq_card_nsmul _ count hx]
  simp [mul_comm]

theorem colL_rowsOf (h : Half m) (t : MoulinMajority.Task G) (y : Party G → Vals) {count g : ℕ} (hg : g < count) :
    colL (rowsOf h t y count) count g = t.partyList.map fun j => h.get (y j g) := by
  unfold rowsOf List.flatMap
  rw [colL_flatten (c := count) (by simp [halfRow_length]) (by omega) hg]
  simp [halfRow, hg]

theorem olds_mem {t : MoulinMajority.Task G} {j : Party G} : j ∈ t.partyList ↔ j ∈ t.parties := by simp [Task.partyList]

theorem numL_olds_nodup (h : Half m) {t : MoulinMajority.Task G} (hG : G.Ok) (ht : t.Ok) :
    (numL (t.partyList.map G.point) : List (ZMod m)).Nodup := by
  have hx : Set.InjOn G.point (t.parties : Set (Party G)) := fun a ha b hb e => ((hG.2 t.committee).1.injOn) (ht.1 ha) (ht.1 hb) e
  have hv := cast_injOn (p := m) h.big hx (fun a _ => (hG.1 a).2)
  simp only [numL, List.map_map]
  exact (olds_nodup t).map_on fun a ha b hb e => hv (by simpa [olds_mem] using ha) (by simpa [olds_mem] using hb) e

theorem fitsL_col_iff (h : Half m) (t : MoulinMajority.Task G) (y : Party G → Vals) {count g : ℕ} (hg : g < count) :
    FitsL (numL (t.partyList.map G.point) : List (ZMod m)) (colL (rowsOf h t y count) count g) t.f ↔
      ∃ c : ℕ → ZMod m, ∀ j ∈ t.parties, h.get (y j g) = ∑ k ∈ range (t.f + 1), ((G.point j : ℕ) : ZMod m) ^ k * c k := by
  rw [colL_rowsOf h t y hg]
  unfold FitsL
  refine exists_congr fun c => ?_
  constructor
  · intro H j hj
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((olds_mem).2 hj)
    have := H k (by simpa [numL] using hk)
    simpa [numL, List.getD_eq_getElem?_getD, hk] using this
  · intro H k hk
    have hk' : k < t.partyList.length := by simpa [numL] using hk
    have := H (t.partyList[k]) ((olds_mem).1 (List.getElem_mem hk'))
    simpa [numL, List.getD_eq_getElem?_getD, hk'] using this
theorem land_none (h : Half m) {t : MoulinMajority.Task G} (hG : G.Ok) (ht : t.Ok) {y : Party G → Vals} {count : ℕ}
    (hz : ∀ j n, h.other (y j n)) (hc : ∀ j n, count ≤ n → y j n = 0) :
    (fittedL t (rowsOf h t y count)).2 = none ↔ (fit G.point t.parties t.f y).isSome := by
  have hf : t.f + 1 ≤ (t.partyList.map G.point).length := by simpa using f_lt_olds ht
  have hF := fitShape_new (K := ZMod m) (t.partyList.map G.point) t.f [lagrL (numL ((t.partyList.map G.point).take (t.f + 1))) 0] hf
  have hr : (rowsOf h t y count).length = count * (numL (t.partyList.map G.point) : List (ZMod m)).length := by
    rw [rowsOf_length]; simp [numL]
  unfold fittedL
  rw [FitL.atZero, read_none hF (numL_olds_nodup h hG ht) hr, h.fits G.point t.parties t.f y hz]
  constructor
  · intro H n
    by_cases hn : n < count
    · exact (fitsL_col_iff h t y hn).1 (H n hn)
    · exact ⟨0, fun j _ => by rw [hc j n (by omega), h.zero]; simp⟩
  · intro H g hg
    exact (fitsL_col_iff h t y hg).2 (H g)

theorem land_values (h : Half m) {t : MoulinMajority.Task G} (hG : G.Ok) (ht : t.Ok) {y : Party G → Vals} {count : ℕ} {c : ℕ → Vals}
    (hz : ∀ j n, h.other (y j n)) (hfit : fit G.point t.parties t.f y = some c) :
    (fittedL t (rowsOf h t y count)).1 = halfRow h (c 0) count := by
  have hf : t.f + 1 ≤ (t.partyList.map G.point).length := by simpa using f_lt_olds ht
  have hr : (rowsOf h t y count).length = count * (t.partyList.map G.point).length := by rw [rowsOf_length]; simp
  have hps := numL_olds_nodup h hG ht
  have hx : Set.InjOn G.point (t.parties : Set (Party G)) := fun a ha b hb e => ((hG.2 t.committee).1.injOn) (ht.1 ha) (ht.1 hb) e
  have hcard : t.f + 1 ≤ #t.parties := by have := f_lt_olds ht; simpa [Task.partyList] using this
  unfold fittedL
  rw [read_atZero_fst _ _ hf hr]
  unfold halfRow
  refine List.map_congr_left fun g hg => ?_
  have hg' : g < count := by simpa using hg
  have hsome : (fit G.point t.parties t.f y).isSome := by rw [hfit]; rfl
  obtain ⟨c', hc'⟩ := (h.fits G.point t.parties t.f y hz).1 hsome g
  rw [h.coef G.point t.parties t.f y c hx (fun a _ => (hG.1 a).2) hcard hfit g c' hc' 0 (Nat.zero_le _)]
  have hcl := colL_rowsOf h t y hg'
  refine weighL_zero_of_curve hps (by simpa [numL] using hf) (by rw [hcl]; simpa using hf) fun k hk => ?_
  have hk' : k < t.partyList.length := by have := f_lt_olds ht; omega
  rw [hcl]
  have := hc' (t.partyList[k]) ((olds_mem).1 (List.getElem_mem hk'))
  simpa [numL, List.getD_eq_getElem?_getD, hk'] using this
theorem land_coef_none (h : Half m) {t : MoulinMajority.Task G} (hG : G.Ok) (ht : t.Ok) {y : Party G → Vals} {count : ℕ}
    (hz : ∀ j n, h.other (y j n)) (hc : ∀ j n, count ≤ n → y j n = 0) :
    (openedL t (rowsOf h t y count)).2 = none ↔ (fit G.point t.parties t.f y).isSome := by
  have hf : t.f + 1 ≤ (t.partyList.map G.point).length := by simpa using f_lt_olds ht
  have hF := fitShape_new (K := ZMod m) (t.partyList.map G.point) t.f (coefL (numL ((t.partyList.map G.point).take (t.f + 1))) t.f) hf
  have hr : (rowsOf h t y count).length = count * (numL (t.partyList.map G.point) : List (ZMod m)).length := by
    rw [rowsOf_length]; simp [numL]
  unfold openedL
  rw [FitL.coefficients, read_none hF (numL_olds_nodup h hG ht) hr, h.fits G.point t.parties t.f y hz]
  constructor
  · intro H n
    by_cases hn : n < count
    · exact (fitsL_col_iff h t y hn).1 (H n hn)
    · exact ⟨0, fun j _ => by rw [hc j n (by omega), h.zero]; simp⟩
  · intro H g hg
    exact (fitsL_col_iff h t y hg).2 (H g)

theorem land_coef_values (h : Half m) {t : MoulinMajority.Task G} (hG : G.Ok) (ht : t.Ok) {y : Party G → Vals} {count : ℕ}
    {c : ℕ → Vals} (hz : ∀ j n, h.other (y j n)) (hfit : fit G.point t.parties t.f y = some c) :
    (openedL t (rowsOf h t y count)).1 =
      (List.range count).flatMap fun g => (List.range (t.f + 1)).map fun r => h.get (c r g) := by
  have hf : t.f + 1 ≤ (t.partyList.map G.point).length := by simpa using f_lt_olds ht
  have hr : (rowsOf h t y count).length = count * (t.partyList.map G.point).length := by rw [rowsOf_length]; simp
  have hps := numL_olds_nodup h hG ht
  have hx : Set.InjOn G.point (t.parties : Set (Party G)) := fun a ha b hb e => ((hG.2 t.committee).1.injOn) (ht.1 ha) (ht.1 hb) e
  have hcard : t.f + 1 ≤ #t.parties := by have := f_lt_olds ht; simpa [Task.partyList] using this
  unfold openedL
  rw [read_coefficients_fst _ _ hf hr]
  refine List.flatMap_congr fun g hg => List.map_congr_left fun r hr' => ?_
  have hg' : g < count := by simpa using hg
  have hr'' : r ≤ t.f := by simp at hr'; omega
  have hsome : (fit G.point t.parties t.f y).isSome := by rw [hfit]; rfl
  obtain ⟨c', hc'⟩ := (h.fits G.point t.parties t.f y hz).1 hsome g
  rw [h.coef G.point t.parties t.f y c hx (fun a _ => (hG.1 a).2) hcard hfit g c' hc' r hr'']
  have hcl := colL_rowsOf h t y hg'
  refine weighL_coefL_of_curve hps (by simpa [numL] using hf) (by rw [hcl]; simpa using hf) (fun k hk => ?_) hr''
  have hk' : k < t.partyList.length := by have := f_lt_olds ht; omega
  rw [hcl]
  have := hc' (t.partyList[k]) ((olds_mem).1 (List.getElem_mem hk'))
  simpa [numL, List.getD_eq_getElem?_getD, hk'] using this
end Refine.MoulinMajorityFull
