-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.StopAlgShift`.
import MoulinHelped.Adaptive.Static.Proof.Packed.StopPlan
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed.Halt
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {t : Task G}

theorem mem_seats {b : Bool} {j : Party G} : j ∈ dealtTo t b ↔ j ∈ (if b then t.holders else t.parties) := by
  simp only [dealtTo, mem_sort]
theorem rest_le_top : rest t true ≤ top t true := by simp only [top, if_true]; omega
theorem top_add_le : top t true + 40 ≤ (count t true).1 := by simp only [top, count, if_true]; omega
theorem top_add_mid : top t true + 32 ≤ mid t := by simp only [top, mid, count, if_true]; omega
theorem count_snd : (count t true).2 = 2816 * t.candidates + t.macCount.2 + 32 := rfl
theorem tieAt_lt {x s : ℕ} (hw : 0 < width t) (hx : x / width t < tied t) (hs : s < t.slots) : tieAt t x s < rest t true := by
  have h1 : x % width t < width t := Nat.mod_lt _ hw
  have h2 : t.slots * (x / width t) + s + 1 ≤ t.slots * tied t := by
    have := Nat.mul_le_mul_left t.slots (Nat.succ_le_of_lt hx)
    rw [Nat.mul_succ] at this; omega
  have h3 := Nat.mul_le_mul_left (width t) h2
  simp only [tieAt, rest, if_true]
  rw [Nat.mul_add, Nat.mul_one] at h3
  omega
theorem Hidden.low {v : ℕ} {e : Vals} (he : Hidden t v e) {n : ℕ} (hn : n < top t true ∨ top t true + 32 ≤ n) : (e n).1 = 0 := by
  by_contra h
  have := he.1 n h
  omega
theorem Hidden.lowq {v : ℕ} {e : Vals} (he : Hidden t v e) {n : ℕ} (hn : n < 2816 * t.candidates + t.macCount.2 + 16 ∨ 2816 * t.candidates + t.macCount.2 + 32 ≤ n) :
    (e n).2 = 0 := by
  by_contra h
  have := he.2 n h
  omega
theorem Hidden.cut_smul {v : ℕ} {e : Vals} (he : Hidden t v e) (a : Twin) : cut (count t true) (a • e) = a • e := by
  funext n
  have := top_add_le (t := t)
  refine Prod.ext ?_ ?_ <;> simp only [cut] <;> split_ifs with h
  · rfl
  · simp [he.low (n := n) (.inr (by omega))]
  · rfl
  · simp [he.lowq (n := n) (.inr (by rw [count_snd] at h; omega))]
theorem unmix_zero (p : ℕ) : unmix (fun _ => (0 : Moulin.Fp)) p = 0 := by
  simp [unmix, mix]
theorem Hidden.tieMove {v : ℕ} {e : Vals} (he : Hidden t v e) {s n : ℕ} (hs : s < t.slots) (hn : n < width t * coverDealings t) :
    Packed.tieMove t (Pi.single true e) s n = 0 := by
  have hw : 0 < width t := Nat.pos_of_ne_zero fun h => by simp [h] at hn
  simp only [Packed.tieMove]
  split_ifs with h1 h2
  · simpa using unmix_zero _
  · have hx : (n - width t * mixing t) / width t < tied t := by
      rw [Nat.sub_mul_div]; omega
    simpa using he.low (.inl ((tieAt_lt hw hx hs).trans_le rest_le_top))
  · rfl
theorem keys_off (S : SessionView G) (T D : Table G) {u : Use} (hD : ∀ i j, D i j u = 0) (j k : Party G) :
    ((S.holds (T + D) j).streams k).1 u = ((S.holds T j).streams k).1 u ∧ ((S.holds (T + D) j).streams k).2 u = ((S.holds T j).streams k).2 u := by
  simp only [SessionView.holds]
  rcases (S.own j).1.named k with _ | z
  · simp only [Option.getD_none]
    split_ifs
    · exact ⟨rfl, rfl⟩
    · simp [hD]
  · exact ⟨rfl, rfl⟩

theorem keptShifts (F : StopFacts) : KeptShifts := by
  intro G t ok
  obtain ⟨shift, veil, h0, -, h⟩ := F.shifts G t ok
  refine ⟨shift ∘ₗ LinearMap.single Twin (fun _ : Bool => Vals) true, fun e i j u hu => h0 _ i j u hu, fun S hS T v e he j hj => ?_⟩
  obtain ⟨h1, h2⟩ := h S hS T (Pi.single true e) j hj
  have h3 := h2 0 (Deg.zero _) (fun _ _ => rfl) fun s hs n hn => (he.tieMove hs hn).symm
  have z : T + shift (Pi.single true e) + veil 0 = T + shift (Pi.single true e) := by
    rw [LinearMap.map_zero]; funext i k u n; simp
  rw [z] at h3
  refine ⟨fun k u hu => keys_off S T _ (fun i j => h0 _ i j u hu) j k, rfl, fun b => (h1 b).1, h3.1,
    fun n hn => (h3.2 n hn).trans (add_zero _), ?_, ?_⟩
  · refine ((h1 false).2 (mem_seats.2 (mem_sdiff.1 hj).1)).trans ?_
    have : moveAt t (Pi.single true e) false (G.point j) = 0 := by
      funext n
      simp [moveAt, cut]
    rw [this, add_zero]
  · split_ifs with hk
    · refine ((h1 true).2 (mem_seats.2 hk)).trans ?_
      simp only [moveAt, if_true, Pi.single_eq_same, he.cut_smul, Z_eq]
    · have hs : j ∉ dealtTo t true := fun h => hk (mem_seats.1 h)
      simp only [points, if_neg hs, add_zero]
end MoulinHelped.Adaptive.Packed.Halt
