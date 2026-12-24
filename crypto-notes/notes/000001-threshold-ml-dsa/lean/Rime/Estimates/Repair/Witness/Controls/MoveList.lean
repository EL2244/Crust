import Rime.Estimates.Repair.Witness.Live.MovePlay
noncomputable section
namespace Rime.Estimates.Repair.Live.Mv
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Live (Toy mem_parts)
variable {y : Toy}
theorem nodup_parts (G : Setting) : (pieceSets G).Nodup := by
  refine List.Pairwise.filterMap _ (fun _ _ r => r) (List.nodup_range.pairwise_of_forall_ne fun a ha b hb e x hx y hy h => e ?_)
  simp only at hx hy
  split_ifs at hx hy
  have k := congrArg Subtype.val ((Option.some.inj hx).trans (h.trans (Option.some.inj hy).symm))
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases c : i < G.n
  · have := congrArg ((⟨i, c⟩ : Party G) ∈ ·) k; simpa using this
  · rw [Nat.testBit_lt_two_pow ((List.mem_range.1 ha).trans_le (Nat.pow_le_pow_right two_pos (by omega))),
      Nat.testBit_lt_two_pow ((List.mem_range.1 hb).trans_le (Nat.pow_le_pow_right two_pos (by omega)))]
theorem nodup_common (j q : Party y.G) : (common j q).Nodup := ((nodup_parts y.G).filter _).filter _
theorem mem_common {j q : Party y.G} {C : PieceSet y.G} : C ∈ common j q ↔ j ∉ C.1 ∧ q ∉ C.1 := by
  simp only [common, held, List.mem_filter, mem_parts, true_and, decide_eq_true_eq]
theorem mem_held {q : Party y.G} {C : PieceSet y.G} : C ∈ held q ↔ q ∉ C.1 := by simp [held, mem_parts]
theorem hide_map (x : List Key) (h : x.length ≤ y.G.width) (v : Key) :
    hide (G := y.G) x (fun _ => v) = x.map (xor · v) :=
  List.ext_getElem (by simp [hide, h]) fun _ _ _ => by simp [hide]
theorem xor_ne {u v : Key} (h : u ≠ v) : xor u v ≠ 0 := fun e => h <| funext fun b => Fin.ext <|
  Nat.xor_eq_zero_iff.1 (congrArg Fin.val (congrFun e b))
theorem mem_offer {q : Party y.G} {ps : List (Party y.G × Parcel y.G)} {z : PieceSet y.G × Key} : z ∈ offer q ps ↔
    ∃ p ∈ ps, p.2.2.length = (common p.1 q).length ∧ z ∈ (common p.1 q).zip (p.2.2.map (xor · (padv p.1))) := by
  simp only [offer, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
  refine exists_congr fun p => ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, ?_⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, ?_⟩⟩
  · rwa [hide_map _ (b.trans_le (common_le p.1 q))] at c
  · rwa [hide_map _ (b.trans_le (common_le p.1 q))]
theorem mem_zip {α β : Type} {l : List α} {m : List β} {z : α × β} :
    z ∈ l.zip m ↔ ∃ i : ℕ, l[i]? = some z.1 ∧ m[i]? = some z.2 := by
  rw [List.mem_iff_getElem?]; exact exists_congr fun i => List.getElem?_zip_eq_some
theorem unfound {q : Party y.G} (l : List (PieceSet y.G × Key)) {D : PieceSet y.G} (hD : D ∈ held q) (h : ∀ z ∈ l, z.1 = D → z.2 ≠ 0) :
    found q (passed l (l.map fun z => okv z.2)) = none := by
  rw [passed_map]
  refine found_none q _ D hD fun x hx e => ?_
  have m := List.mem_filter.1 hx
  simpa [okv_ne (h x m.1 e)] using m.2
theorem all_found {q : Party y.G} (l : List (PieceSet y.G × Key)) (h : ∀ C ∈ held q, (C, 0) ∈ l) :
    found q (passed l (l.map fun z => okv z.2)) = some ((held q).map fun _ => 0) := by
  rw [passed_map]
  refine found_zeros q _ (fun x hx => ?_) fun C hC => ⟨(C, 0), List.mem_filter.2 ⟨h C hC, okv_zero⟩, rfl⟩
  by_contra e
  simpa [okv_ne e] using (List.mem_filter.1 hx).2
theorem helps_cover (hy : y.Fit) (q : Party y.G) (J : List (Party y.G)) (nd : J.Nodup) (hJ : J.length = y.t) (more) :
    ∀ C ∈ held q, (C, (0 : Key)) ∈ offer q (helps q J ++ more) := fun C hC => by
  obtain ⟨j, hj, hc⟩ := covered hy q J nd hJ C hC
  have : (C, (0 : Key)) ∈ offer q (helps q J) := by
    rw [offer_helps]; exact List.mem_flatMap.2 ⟨j, hj, List.mem_map.2 ⟨C, hc, rfl⟩⟩
  obtain ⟨p, a, b⟩ := mem_offer.1 this
  exact mem_offer.2 ⟨p, List.mem_append_left _ a, b⟩
def partOf (J : List (Party y.G)) (nd : J.Nodup) (hJ : J.length + 1 = y.t) : PieceSet y.G :=
  ⟨J.toFinset, by rw [List.toFinset_card_of_nodup nd]; change J.length = y.t - 1; omega⟩
variable {q j : Party y.G} {J : List (Party y.G)} {nd : J.Nodup} {hJ : J.length + 1 = y.t}
theorem partOf_held (hq : q ∉ J) : partOf J nd hJ ∈ held q := mem_held.2 (by simpa [partOf] using hq)
theorem partOf_common (hj : j ∉ J) (hq : q ∉ J) : partOf J nd hJ ∈ common j q :=
  mem_common.2 ⟨by simpa [partOf] using hj, by simpa [partOf] using hq⟩
theorem tail_miss {p : Party y.G × Parcel y.G} (hp : p ∈ helps q J) {z : PieceSet y.G × Key} {m : List Key}
    (hz : z ∈ (common p.1 q).zip m) : z.1 ≠ partOf J nd hJ := fun e => by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
  have := (mem_common.1 (List.of_mem_zip (a := z.1) (b := z.2) hz).1).1
  rw [e] at this
  exact this (by simpa [partOf] using ha)
def changed (j q : Party y.G) (b : ℕ) : Party y.G × Parcel y.G := (j, (parcelOf j q).1, (parcelOf j q).2.set b 0)
theorem changed_at {b : ℕ} {D : PieceSet y.G} (hb : (common j q)[b]? = some D) {z : PieceSet y.G × Key} (e : z.1 = D) :
    z ∈ (common j q).zip ((changed j q b).2.2.map (xor · (padv j))) ↔ z.2 = padv j := by
  have lt : b < (common j q).length := (List.getElem?_eq_some_iff.1 hb).1
  have at_b : ((changed j q b).2.2.map (xor · (padv j)))[b]? = some (padv j) := by
    simp [changed, parcelOf, lt, zero_xor']
  refine ⟨fun h => ?_, fun h => mem_zip.2 ⟨b, e ▸ hb, h ▸ at_b⟩⟩
  obtain ⟨i, h₁, h₂⟩ := mem_zip.1 h
  have : i = b := (List.getElem?_inj (List.getElem?_eq_some_iff.1 h₁).1 (nodup_common j q)).1 (h₁.trans (by rw [e, hb]))
  rw [this, at_b] at h₂
  exact (Option.some.inj h₂).symm
theorem changed_length (b : ℕ) : (changed j q b).2.2.length = (common j q).length := by simp [changed, parcelOf]
end Rime.Estimates.Repair.Live.Mv
