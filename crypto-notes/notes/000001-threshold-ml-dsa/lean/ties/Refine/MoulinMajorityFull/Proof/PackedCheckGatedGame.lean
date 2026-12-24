import Refine.MoulinMajorityFull.Proof.OpenLand
import Refine.MoulinMajorityFull.Proof.PackedCheckGatedAt
import Refine.MoulinMajorityFull.Proof.PackedCheckGatedFit
open Moulin MoulinMajority.Check MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result moulin_majority_full Moulin.Proof Finset Classical MoulinMajority
open Common (Fq)
variable {G : Setup} {t : MoulinMajority.Task G}

theorem old_fit_iff (l : Party G → Vals) :
    (fit G.point t.parties (deg t) (fun j => cut (24, 0) (l j))).isSome ↔
      (∀ g < 16, FitsL (numL (t.partyList.map G.point)) (colL (rowsN t.partyList 16 fun j g => (l j g).1) 16 g) (deg t)) ∧
      (∀ g < 8, FitsL (numL (t.partyList.map G.point)) (colL (rowsN t.partyList 8 fun j g => (l j (16 + g)).1) 8 g) (deg t)) := by
  rw [halfP.fits G.point t.parties (deg t) _ (fun j n => by simp [halfP, cut])]
  have col (n : ℕ) (v : Party G → ℕ → Fp) (N : ℕ) (hn : n < N) :
      FitsL (numL (t.partyList.map G.point)) (colL (rowsN t.partyList N v) N n) (deg t) ↔
        ∃ c : ℕ → Fp, ∀ j ∈ t.parties, v j n = ∑ k ∈ range (deg t + 1), ((G.point j : ℕ) : Fp) ^ k * c k := by
    rw [fitsL_rowsN _ _ _ _ _ hn]
    exact exists_congr fun c => forall_congr' fun j => by rw [olds_mem]
  constructor
  · intro H
    refine ⟨fun g hg => (col g _ 16 hg).2 ?_, fun g hg => (col g _ 8 hg).2 ?_⟩
    · obtain ⟨c, hc⟩ := H g; exact ⟨c, fun j hj => by rw [← hc j hj]; simp [halfP, cut, show g < 24 by omega]⟩
    · obtain ⟨c, hc⟩ := H (16 + g); exact ⟨c, fun j hj => by rw [← hc j hj]; simp [halfP, cut, show 16 + g < 24 by omega]⟩
  · rintro ⟨H1, H2⟩ n
    by_cases h8 : n < 16
    · obtain ⟨c, hc⟩ := (col n _ 16 h8).1 (H1 n h8)
      exact ⟨c, fun j hj => by rw [← hc j hj]; simp [halfP, cut, show n < 24 by omega]⟩
    · by_cases h12 : n < 24
      · obtain ⟨c, hc⟩ := (col (n - 16) _ 8 (by omega)).1 (H2 (n - 16) (by omega))
        exact ⟨c, fun j hj => by rw [show n = 16 + (n - 16) by omega, ← hc j hj]; simp [halfP, cut, show 16 + (n - 16) < 24 by omega]⟩
      · exact ⟨0, fun j _ => by simp [halfP, cut, show ¬ n < 24 by omega]⟩
theorem mem_signersSort {j : Party G} : j ∈ holders t true ↔ j ∈ t.signers := by simp [holders]

theorem keep_fit_iff (l : Party G → Vals) (hcut : ∀ j ∈ t.signers, l j = cut (56, 16) (l j)) :
    (fit G.point t.signers t.f (fun j => skip (24, 0) (l j))).isSome ↔
      (∀ g < 24, FitsL (numL ((holders t true).map G.point))
        (colL (rowsN (holders t true) 24 fun j g => (l j (24 + g)).1) 24 g) t.f) ∧
      (∀ g < 8, FitsL (numL ((holders t true).map G.point))
        (colL (rowsN (holders t true) 8 fun j g => (l j (48 + g)).1) 8 g) t.f) ∧
      (∀ g < 16, FitsL (numL ((holders t true).map G.point) : List Fq)
        (colL (rowsN (holders t true) 16 fun j g => (l j g).2) 16 g) t.f) := by
  rw [fit_isSome_halves]
  have col {K : Type} [_root_.Field K] (n : ℕ) (v : Party G → ℕ → K) (N : ℕ) (hn : n < N) :
      FitsL (numL ((holders t true).map G.point)) (colL (rowsN (holders t true) N v) N n) t.f ↔
        ∃ c : ℕ → K, ∀ j ∈ t.signers, v j n = ∑ k ∈ range (t.f + 1), ((G.point j : ℕ) : K) ^ k * c k := by
    rw [fitsL_rowsN _ _ _ _ _ hn]
    exact exists_congr fun c => forall_congr' fun j => by rw [mem_signersSort]
  have z1 (j) (hj : j ∈ t.signers) (n : ℕ) (hn : 56 ≤ n) : (l j n).1 = 0 := by
    rw [hcut j hj]; simp [cut, show ¬ n < 56 by omega]
  have z2 (j) (hj : j ∈ t.signers) (n : ℕ) (hn : 16 ≤ n) : (l j n).2 = 0 := by
    rw [hcut j hj]; simp [cut, show ¬ n < 16 by omega]
  constructor
  · rintro ⟨HP, HQ⟩
    refine ⟨fun g hg => (col g _ 24 hg).2 ?_, fun g hg => (col g _ 8 hg).2 ?_, fun g hg => (col g _ 16 hg).2 ?_⟩
    · obtain ⟨c, hc⟩ := HP g; exact ⟨c, fun j hj => by rw [← hc j hj]; simp [skip]⟩
    · obtain ⟨c, hc⟩ := HP (24 + g); exact ⟨c, fun j hj => by rw [← hc j hj]; simp [skip]; ring_nf⟩
    · obtain ⟨c, hc⟩ := HQ g; exact ⟨c, fun j hj => by rw [← hc j hj]; simp [skip]⟩
  · rintro ⟨H1, H2, H3⟩
    refine ⟨fun n => ?_, fun n => ?_⟩
    · by_cases h12 : n < 24
      · obtain ⟨c, hc⟩ := (col n _ 24 h12).1 (H1 n h12)
        exact ⟨c, fun j hj => by rw [← hc j hj]; simp [skip]⟩
      · by_cases h16 : n < 32
        · obtain ⟨c, hc⟩ := (col (n - 24) _ 8 (by omega)).1 (H2 (n - 24) (by omega))
          exact ⟨c, fun j hj => by rw [← hc j hj]; simp [skip]; congr 2; omega⟩
        · exact ⟨0, fun j hj => by simp [skip, z1 j hj (24 + n) (by omega)]⟩
    · by_cases h8 : n < 16
      · obtain ⟨c, hc⟩ := (col n _ 16 h8).1 (H3 n h8)
        exact ⟨c, fun j hj => by rw [← hc j hj]; simp [skip]⟩
      · exact ⟨0, fun j hj => by simp [skip, z2 j hj n (by omega)]⟩
theorem gate_blocks_getD {K : Type} [Zero K] (n b : ℕ) (F : ℕ → ℕ → K) {g i : ℕ} (hg : g < n) (hi : i < b) :
    ((List.range n).flatMap fun g => (List.range b).map (F g)).getD (b * g + i) 0 = F g i := by
  induction n generalizing g with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases h : g < n
    · rw [List.getD_append _ _ _ _ (by simp [List.length_flatMap]; nlinarith)]; exact ih h
    · have hg' : g = n := by omega
      subst hg'
      rw [List.getD_append_right _ _ _ _ (by simp [List.length_flatMap, Nat.mul_comm])]
      simp [List.length_flatMap, Nat.mul_comm, hi]
theorem quad_eq (v : Vals) (n : ℕ) : quad v n = ofCoords fun c => (v (n + c.val)).1 := by
  simp [quad, wide, skip]

theorem curve_fst (d : ℕ) (p : ℕ → Vals) (x g : ℕ) :
    (curve d p x g).1 = ∑ k ∈ range (d + 1), (p k g).1 * ((x : ℕ) : Fp) ^ k := by
  rw [curve_apply, Prod.fst_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_comm]

theorem old_coef {l : Party G → Vals} {p : ℕ → Vals} (hG : G.Ok) (ht : t.Ok) (hd : deg t + 1 ≤ t.partyList.length)
    (hp : fit G.point t.parties (deg t) (fun j => cut (24, 0) (l j)) = some p) {g i : ℕ} (hg : g < 16) (hi : i ≤ deg t) :
    (coefList (t.partyList.map G.point) (deg t) 16 (rowsN t.partyList 16 fun j g => (l j g).1)).getD ((deg t + 1) * g + i) 0 =
      (p i g).1 := by
  have hx : Set.InjOn G.point {j | j ∈ t.partyList} := fun a ha b hb e =>
    ((hG.2 t.committee).1.injOn) (ht.1 (olds_mem.1 ha)) (ht.1 (olds_mem.1 hb)) e
  have hto : t.partyList.toFinset = t.parties := by simp [Task.partyList]
  rw [← hto] at hp
  unfold coefList
  rw [gate_blocks_getD 16 (deg t + 1) _ hg (by omega), col_rowsN _ _ _ hg]
  have := fitted_coef_fst (olds_nodup t) hx (fun a _ => (hG.1 a).2) hd hp hi g
  rw [← this]
  congr 2
  simp [cut, show g < 24 by omega]

theorem keep_zero {l : Party G → Vals} {w : ℕ → Vals} (hG : G.Ok) (ht : t.Ok) (hK : t.signers ⊆ t.parties)
    (hf : t.f + 1 ≤ (holders t true).length)
    (hw : fit G.point t.signers t.f (fun j => skip (24, 0) (l j)) = some w) {g : ℕ} (hg : g < 24) :
    zeroAt ((holders t true).map G.point) t.f 24 (rowsN (holders t true) 24 fun j g => (l j (24 + g)).1) g =
      (w 0 g).1 := by
  have hx : Set.InjOn G.point {j | j ∈ holders t true} := fun a ha b hb e =>
    ((hG.2 t.committee).1.injOn) (ht.1 (hK (mem_signersSort.1 ha))) (ht.1 (hK (mem_signersSort.1 hb))) e
  have hto : (holders t true).toFinset = t.signers := by simp [holders]
  rw [← hto] at hw
  unfold zeroAt
  rw [col_rowsN _ _ _ hg]
  have := fitted_zero_fst (Finset.sort_nodup _ _) hx (fun a _ => (hG.1 a).2) hf hw g
  rw [← this]
  congr 2

theorem gate_eq_iff {l : Party G → Vals} {p w : ℕ → Vals} (hG : G.Ok) (ht : t.Ok) (hK : t.signers ⊆ t.parties)
    (hd : deg t + 1 ≤ t.partyList.length) (hf : t.f + 1 ≤ (holders t true).length)
    (hp : fit G.point t.parties (deg t) (fun j => cut (24, 0) (l j)) = some p)
    (hw : fit G.point t.signers t.f (fun j => skip (24, 0) (l j)) = some w) (σ : Kp) :
    (∑ s ∈ range t.slots, σ ^ (s + 1) * gateProdF (coefList (t.partyList.map G.point) (deg t) 16
        (rowsN t.partyList 16 fun j g => (l j g).1)) (deg t) (slotAt s : Fp)) +
      eightAt (zeroAt ((holders t true).map G.point) t.f 24 (rowsN (holders t true) 24 fun j g => (l j (24 + g)).1)) 0 *
      eightAt (zeroAt ((holders t true).map G.point) t.f 24 (rowsN (holders t true) 24 fun j g => (l j (24 + g)).1)) 8 =
      eightAt (zeroAt ((holders t true).map G.point) t.f 24 (rowsN (holders t true) 24 fun j g => (l j (24 + g)).1)) 16 ↔
    (∑ s ∈ range t.slots, σ ^ (s + 1) * (quad (curve (deg t) p (slotAt s)) 0 *
      quad (curve (deg t) p (slotAt s)) 8)) + quad (w 0) 0 * quad (w 0) 8 = quad (w 0) 16 := by
  set z := zeroAt ((holders t true).map G.point) t.f 24 (rowsN (holders t true) 24 fun j g => (l j (24 + g)).1)
  have hz (n : ℕ) (hn : n + 7 < 24) : eightAt z n = quad (w 0) n := by
    rw [eightAt, quad_eq]; congr 1; funext c; exact keep_zero hG ht hK hf hw (by omega)
  have hg (x : ℕ) : gateProdF (coefList (t.partyList.map G.point) (deg t) 16 (rowsN t.partyList 16 fun j g => (l j g).1))
      (deg t) (x : Fp) = quad (curve (deg t) p x) 0 * quad (curve (deg t) p x) 8 := by
    have hb (g : ℕ) (hg8 : g < 16) : gateBlockF (coefList (t.partyList.map G.point) (deg t) 16 (rowsN t.partyList 16 fun j g => (l j g).1))
        (deg t) g (x : Fp) = (curve (deg t) p x g).1 := by
      rw [gateBlockF, curve_fst]
      exact Finset.sum_congr rfl fun i hi => by rw [old_coef hG ht hd hp hg8 (by simpa [Nat.lt_succ_iff] using hi)]
    unfold gateProdF eightAt
    rw [quad_eq, quad_eq]
    congr 2
    · funext c; have := c.isLt; exact hb (0 + c.val) (by omega)
    · funext c; have := c.isLt; exact hb (8 + c.val) (by omega)
  rw [hz 0 (by norm_num), hz 8 (by norm_num), hz 16 (by norm_num)]
  simp only [hg]
theorem rowsN_getElem {K : Type} (ls : List (Party G)) (n : ℕ) (v : Party G → ℕ → K) (m : ℕ)
    (hm : m < (rowsN ls n v).length) :
    (rowsN ls n v)[m] = v (ls[m / n]'(by
      have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp [rowsN_length] at hm)
      rw [rowsN_length] at hm; rw [Nat.div_lt_iff_lt_mul hn]; rwa [Nat.mul_comm] at hm)) (m % n) := by
  induction ls generalizing m with
  | nil => simp [rowsN_length] at hm
  | cons a ls ih =>
    have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp [rowsN_length] at hm)
    have e0 : rowsN (a :: ls) n v = (List.range n).map (v a) ++ rowsN ls n v := by simp [rowsN]
    simp only [e0]
    by_cases h : m < n
    · rw [List.getElem_append_left (by simpa using h)]
      simp [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    · rw [List.getElem_append_right (by simpa using h)]
      have hm' : m - n < (rowsN ls n v).length := by
        rw [e0, List.length_append] at hm; simp at hm; omega
      simp only [List.length_map, List.length_range]
      rw [ih (m - n) hm']
      have h1 : m / n = (m - n) / n + 1 := by
        rw [← Nat.sub_add_cancel (show n ≤ m by omega), Nat.add_div_right _ hn]; simp
      have h2 : m % n = (m - n) % n := by
        conv_lhs => rw [show m = (m - n) + n by omega]
        exact Nat.add_mod_right _ _
      congr 1
      · simp only [h1, List.getElem_cons_succ]
      · exact h2.symm
theorem tab_rowsN {K W : Type} [Zero K] (R : W → K → Prop) (val : W → K) (hR : ∀ w x, R w x → val w = x)
    {rs : List W} {ls : List (Party G)} {n : ℕ} {v : Party G → ℕ → K}
    (h : Check.Tab R rs (ls.length * n) fun m => ls[m / n]?.elim 0 fun j => v j (m % n)) :
    rs.map val = rowsN ls n v := by
  refine List.ext_getElem (by simp [h.1, rowsN_length, Nat.mul_comm]) fun m h1 h2 => ?_
  rw [List.getElem_map, hR _ _ (h.2 m (by simpa using h1)), rowsN_getElem]
  have hm : m < ls.length * n := by simpa [h.1] using h1
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have hq : m / n < ls.length := by rw [Nat.div_lt_iff_lt_mul hn]; exact hm
  show (ls[m / n]?.elim 0 fun j => v j (m % n)) = _
  rw [List.getElem?_eq_getElem hq]; rfl
end Refine.MoulinMajorityFull.Packed
