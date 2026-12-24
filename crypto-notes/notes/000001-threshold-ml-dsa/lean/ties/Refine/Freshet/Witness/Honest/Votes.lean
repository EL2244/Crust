import Refine.Freshet.Witness.Honest.Parts
/-! # The holdings vote -/
noncomputable section
namespace Refine.Freshet.Prepare.Honest
open Common Rust Spec Classical
open View
variable {R : Run}

theorem place_used {T : Table} {M : Bytes} {p : ℕ} (e : T.placeOf M = .ok p) : (T.entry p).nonce ≠ noNonce := by
  obtain ⟨v, -, e⟩ := Laying.bind_ok e
  obtain ⟨u, -, e⟩ := Laying.bind_ok e
  split at e
  · cases e
  · cases e; assumption

theorem votes [Lock] (h : R.Deals) (V : R.Values) (L : R.Lays) (T : R.Tables) : R.Votes := by
  intro M coins p who _ hp nd sub len
  have hv : p < R.sh.views := place_lt hp
  have hs : p < R.supply := by_contra fun c => place_used hp ((if_neg c).mp (T.reads p hv))
  have hκ : p / R.table.terms.span < R.sh.keys := T.table.2.2.2 ▸ (Dealt.count_ok h.ok T.table.2.1.1.2.2.1).2.2.2 p hv
  have n0 : 0 < R.table.s.n := Nat.lt_of_lt_of_le (by norm_num) h.ok.1
  let fin (l : ℕ) : Fin R.table.s.n := ⟨(l - 1) % R.table.s.n, Nat.mod_lt _ n0⟩
  have back : ∀ l ∈ R.S, (fin l).val + 1 = l := fun l hl => by
    obtain ⟨a, b⟩ := h.rising.2 l hl
    show (l - 1) % R.g.s.n + 1 = l
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have again : ∀ i : Fin R.table.s.n, fin (i.val + 1) = i := fun i => Fin.ext (Nat.mod_eq_of_lt i.isLt)
  obtain ⟨w, rfl⟩ : ∃ w : List (Fin R.table.s.n), who = w.map (·.val + 1) :=
    ⟨who.map fin, by rw [List.map_map]; exact ((List.map_congr_left fun l hl => back l (sub hl)).trans (List.map_id' _)).symm⟩
  have room (k : Fin 4) : 36 * p + 9 * k + 9 ≤ 36 * R.sh.views := by have := k.isLt; omega
  obtain ⟨x, x', x'', a, b, r, head, c, z, ch, e1, e2, e3, e4, e5, e6, e7, e8⟩ := both_votes (O := R.O) (T := R.table) h.ok
    T.table.2.1 hp (fun i => R.parts (i + 1)) (fun i => parts_fit h.toFair L _) (fun k => R.lock (36 * p + 9 * k))
    (fun i k => rows_eq h.toFair L (room k) _) (fun i k => List.map_congr_left fun b hb => columns_eq h.toFair V L (room k) _ hb)
    (fun c => modq (((R.nonce p).map fun y => rot y.1 y.2.1).sum + scale c (R.key (p / R.table.terms.span)).1))
    (fun c => by
      obtain ⟨r, r1, r2, r3⟩ := packs_response h.toFair V L hs hκ c
      exact ⟨r, r1, r2, fun i k => (congrFun (congrArg (· + _) (if_pos hs)) k).trans (r3 _ k)⟩)
    (who := w) (nd.of_map _) ((List.length_map _).symm.trans len) coins
  refine ⟨fun l => x (fin l), fun l => x' (fin l), fun l => x'' (fin l), fun l => a (fin l), fun l => b (fin l), r, head, c, z, ch,
    fun l hl => ?_, ?_, e3, e4, fun l hl => ?_, ?_, e7, e8⟩
  · have := e1 (fin l)
    rwa [back l hl, ← holding_eq h.toFair L T] at this
  · rw [List.foldlM_map]; simp only [again]; exact e2
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
    simpa only [again] using e5 i hi
  · rw [List.foldlM_map]; simp only [again]; exact e6

end Refine.Freshet.Prepare.Honest
