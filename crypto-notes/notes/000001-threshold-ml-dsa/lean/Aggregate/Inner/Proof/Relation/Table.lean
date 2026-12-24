import Aggregate.Inner.Proof.Relation.Phase
import Aggregate.Inner.Proof.Relation.Split
import Aggregate.Inner.Proof.Unpack.All
import Aggregate.Inner.Proof.Unpack.Fill

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds.Circ.Slot

namespace Aggregate.Iop.Mod

open Aggregate.Iop.Decode hiding Shard Derived Digits Ok InRanges Shows vals phase

namespace Table

theorem ring_congr {R R' : ℕ → ℕ → ℤ} (h : ∀ c < 37, R' c = R c) {L : ℕ → W} (hr : RingRows R L) :
    RingRows R' L := by
  obtain ⟨⟨w, hw⟩, h6⟩ := hr
  refine ⟨⟨w, fun k hk u hu => ?_⟩, by rw [h 36 (by omega)]; exact h6⟩
  rw [h (30 + k) (by omega), sum_congr rfl fun m hm => by
    rw [h (5 * k + m) (by have := mem_range.1 hm; omega)]]
  exact hw k hk u hu

theorem unpack_index {s eA S l T} (hD : Derived s eA S l) (hG : Good s l T) {j : ℕ}
    (hj : j ∈ l.bm) : j < S.nKeys ∧ V eA (S.pk j) (l.msg j)
      (unpack eA (S.pk j) (l.msg j) (ofParts (digit (blk (T (l.slot s j)))))) := by
  let R : ℕ → ℕ → ℕ → ℕ → ℤ := fun π i c => if c < 37 then l.R π i c else 0
  have hp : ∀ π i t u, R π i (37 + t) u = part (fun _ => 0) t u % qHalf π ∧
      R π i (53 + t) u = part (fun _ => 0) t u % qHalf π := fun π i t u => by
    simp only [R, part]
    rw [if_neg (by omega), if_neg (by omega)]
    simp
  obtain ⟨T', hT, hS⟩ := exists_digest ⟨R, {j}, l.msg, fun _ _ => 0⟩ (fun _ _ => 0) (fun _ _ => 0)
    (fun _ => T (l.slot s j)) fun π _ i _ t _ u _ => hp π i t u
  have h := dec_unpack eA ⟨S.nKeys, S.pk, S.absent, 0, 0⟩ ⟨R, {j}, l.msg, fun k => blk (T' k)⟩ T'
    ⟨fun i hi k u hu => ?_, fun π _ i _ t _ u _ => hp π i t u, hD.sizes.1,
      fun i hi => mem_singleton.1 hi ▸ hD.sizes.2 j hj⟩
    ⟨⟨fun i hi => ?_, fun i hi => ?_⟩, hS, fun _ _ _ _ => rfl⟩ j (mem_singleton_self j)
  · rwa [hT (Decode.InnerStmt.slot _ _) (Nat.le_add_right _ _)] at h
  · obtain rfl := mem_singleton.1 hi
    have h := hD.keys i hj k u hu
    have hk := k.2
    have hR : ∀ c < 37, R 0 i c = l.R 0 i c := fun c hc => if_pos hc
    refine ⟨fun m => ?_, ?_, ?_⟩
    · have := m.2
      exact (congrFun (hR _ (by omega)) u).trans (h.1 m)
    · exact (congrFun (hR _ (by omega)) u).trans h.2.1
    · exact (congrFun (hR _ (by omega)) u).trans h.2.2
  · obtain rfl := mem_singleton.1 hi
    rw [hT (Decode.InnerStmt.slot _ _) (Nat.le_add_right _ _)]
    exact hG.circuit i hj
  · obtain rfl := mem_singleton.1 hi
    rw [hT (Decode.InnerStmt.slot _ _) (Nat.le_add_right _ _)]
    exact ring_congr (fun c hc => if_pos hc) (hG.ring i hj)

theorem digits_slot (L : ℕ → W) : Digits (digit L) := by
  intro i u _
  unfold digit bound
  split_ifs
  · exact loD_range _ _ _
  · exact hiD_range _ _ _
  · exact hc_range _ _
  · exact ⟨le_rfl, le_rfl⟩

theorem dot_modEq {s : Shape} {R : ℕ → ℕ → ℤ} {M : ℕ → ℕ → ℕ → ℤ} {m : ℤ} {t u : ℕ} (hu : u < 256)
    (h : ∀ c < s.w, ∀ u < 256, R (37 + s.w * t + c) u = M t c u % m) (d : ℕ → ℕ → ℤ) (γ : ℕ) :
    s.dot (fun t c => R (37 + s.w * t + c)) d γ t u ≡ s.dot M d γ t u [ZMOD m] :=
  Int.ModEq.sum fun c hc => mulX_modEq hu
    (fun x hx => by
      show R (37 + s.w * t + c) x ≡ _ [ZMOD m]
      rw [h c (mem_range.1 hc) x hx]
      exact Int.mod_modEq _ _)
    fun _ _ => Int.ModEq.refl _

end Table

open Aggregate.Iop.Mod.Table in
theorem table_all : TableStmt := by
  intro s eA S l T hw hD hG
  refine ⟨fun j hj => (unpack_index hD hG hj).1, fun j _ => digits_slot _,
    fun ρ _ u _ => Split.rest_range _ _ _, fun j hj => (unpack_index hD hG hj).2, fun ρ hρ u hu => ?_⟩
  rw [← (split_all _ _ ρ (hG.clear ρ hρ) u hu).1]
  refine modEq_P fun π hπ => (hG.rows π hπ ρ hρ u hu).symm.trans (Int.ModEq.sum fun j hj => ?_)
  exact dot_modEq hu (hD.entries π hπ j hj _ (Shape.row_lt hw hρ)) _ _

end Aggregate.Iop.Mod
