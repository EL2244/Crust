import CompactSync.CompactSyncSound
/-! COMPLETE: a block that a live node took under the grid rule has a compact form with the same header and state; the hidden anchor is in the table; tables agree. -/
namespace CompiledCircuits
open LedgerRules.ChainCircuits LedgerRules.Safe List
variable {o : LedgerRules.Ops W4} {P : Par} {Hs : Hist} {Ln : Lane W4}
theorem flat1 {α} (k : List α) : (k.map ([·])).flatten = k := by induction k <;> simp_all
/-- the same bodies, alone, at any held anchors not below their epochs: same verdict, same state -/
theorem reform (hP : P.Ok) {s s' : NdC Hs Ln} {b ms} {k : Pack W4} (a : applyL o P Hs Ln s b ms = .ok s') (e : k.map (·.1) = b.flatten.map (·.1))
    (n : ∀ z ∈ k, z.2 ∈ s.1.ancs ∧ z.1.x.toNat ≤ P.x z.2.1) : applyL o P Hs Ln s (k.map ([·])) ms = .ok s' := by
  have lv : Blk.leaves (k.map ([·])) = Blk.leaves b := by
    simp only [Blk.leaves, flat1]; have := congrArg (flatMap Body.leaves) e; simpa only [flatMap_map] using this
  have vw : ∀ m, Blk.view o P (k.map ([·])) m = Blk.view o P b m := fun m => by
    simp only [Blk.view, lv, flat1]; congr 1
    have := congrArg (flatMap fun y : Body W4 => y.pairs.map fun g => (y.x.toNat, g)) e; simpa only [flatMap_map] using this
  have ap : ∀ t, apply o P Hs s.1 b (ms.map (mintCm o)) = .ok t → apply o P Hs s.1 (k.map ([·])) (ms.map (mintCm o)) = .ok t := fun t h => by
    rw [apply_iff hP] at h ⊢; rw [lv, vw, flat1]
    refine ⟨⟨h.1.1, h.1.2.1, by simp [Pack.one]⟩, fun z m => ?_, h.2.2⟩
    obtain ⟨y, my, q⟩ := mem_map.1 (e ▸ mem_map_of_mem m : z.1 ∈ b.flatten.map (·.1))
    have u := h.2.1 y my; have v := n z m
    simp only [St.cks, forall_mem_cons, q] at u ⊢
    exact ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2.1, u.2.2.2.2.2.1, decide_eq_true v.2, contains_iff_mem.2 v.1, nofun⟩
  have fl : ∀ l : Pack W4, l.foldlM (fun l y => Ln.step l y.1.coin (toInt y.1.vbal) y.1.fee.toNat y.1.lane (y.1.m o P)) s.2 =
      (l.map (·.1)).foldlM (fun l y => Ln.step l y.coin (toInt y.vbal) y.fee.toNat y.lane (y.m o P)) s.2 := fun l => by rw [foldlM_map]
  simp only [applyL, bind_ok, flat1, fl, e] at a ⊢
  obtain ⟨_, x, l, y, t, z, w⟩ := a
  exact ⟨_, x, l, y, t, ap t z, w⟩
/-- the header does not move -/
theorem head_same (s' : St W4 X) (l : List (Pack W4 × LedgerRules.Bytes)) (ms ix) :
    headC o P s' ⟨(l.map (·.1)).flatten.map (·.1), ix, l.map (stampW P o), ms⟩ = header P o s' l ms := by
  have : ((l.map (·.1)).flatten.map (·.1)).map (wtxid o P · .z) = wtxids P o l := by
    unfold wtxids; induction l <;> simp_all [Function.comp_def]
  simp only [headC, header, blkRest, this, Blk.leaves, flatMap_map]
variable {vs as} {s : St W4 (Hs.S W4)} (N : Sound o P Hs) (h : Spec o P Hs vs as s)
include N h
/-- a leaf at a held anchor z of the body's epoch, not above the grid: the default cut is held, lies in that epoch, and its table has z -/
theorem cut_ok (E0 : 0 < P.E) {g} {y : Body W4} {z} (m : z ∈ s.ancs) (e : P.x z.1 = y.x.toNat) (l : z.1 ≤ s.n / g * g) :
    let c := cutOf P g s.n y.x.toNat; P.x c = y.x.toNat ∧ ∃ a, (c, a) ∈ s.ancs ∧ z.2 ∈ Pack.table P s.ancs [(y, c, a)] := by
  intro c
  have c1 : c ≤ s.n := (Nat.min_le_left ..).trans (Nat.div_mul_le_self ..)
  have c2 : c ≤ (y.x.toNat + 1) * P.E + P.lag := Nat.min_le_right ..
  have z1 : z.1 - 1 - P.lag < (y.x.toNat + 1) * P.E := by rw [← e, Par.x, Nat.mul_comm]; exact Nat.lt_mul_div_succ _ E0
  have c3 : z.1 ≤ c := Nat.le_min.2 ⟨l, by omega⟩
  have p : 0 < (y.x.toNat + 1) * P.E := Nat.mul_pos (Nat.succ_pos _) E0
  have x : P.x c = y.x.toNat := Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul E0).2 (by show _ < (y.x.toNat + 1) * P.E; omega))) (e ▸ Nat.div_le_div_right (by omega))
  have len : c < as.length := by have := h.anc.len; have := h.n; omega
  have k : (c, as[c].word o P) ∈ s.ancs := h.known.2 ⟨⟨_, getElem?_eq_getElem len, rfl⟩, by rw [x, ← e]; exact (h.known.1 m).2⟩
  exact ⟨x, _, k, table_full N h (forall_mem_singleton.2 k) m (forall_mem_singleton.2 c3) (.head _) e.ge⟩
/-- the table of a cut is a function of the chain below the cut: the same in every block that holds the cut -/
theorem table_cut {y : Body W4} {c a} (m : (c, a) ∈ s.ancs) (e : P.x c = y.x.toNat) :
    Pack.table P s.ancs [(y, c, a)] = (as.filter fun t => t.n ≤ c && P.x t.n == P.x c).map (·.word o P) := by
  have x := (h.known.1 m).2
  rw [Pack.table, take_of_length_le ((length_filter_le ..).trans (ancs_len N h)), h.ancs]
  simp only [filter_reverse, map_reverse, reverse_reverse, filter_map, map_map, filter_filter, Function.comp_def]
  congr 1; refine filter_congr fun t _ => ?_
  simp only [map_cons, map_nil, min?_cons', max?_cons', foldl_nil, Option.getD_some, ← e]
  by_cases u : t.n ≤ c
  · have : P.x t.n ≤ P.x c := Nat.div_le_div_right (by omega)
    by_cases v : P.x t.n = P.x c
    · simp [u, v, h.n, x]
    · have : ¬ P.x c ≤ P.x t.n := by omega
      simp [v, this]
  · simp [u]
/-- so the test on tables passes along one chain -/
theorem table_same {vs' t} {s' : St W4 (Hs.S W4)} (h' : Spec o P Hs vs' (as ++ t) s') {y y' : Body W4} {c a a'} (m : (c, a) ∈ s.ancs) (m' : (c, a') ∈ s'.ancs)
    (e : P.x c = y.x.toNat) (e' : P.x c = y'.x.toNat) : Pack.table P s'.ancs [(y', c, a')] = Pack.table P s.ancs [(y, c, a)] := by
  rw [table_cut N h m e, table_cut N h' m' e', filter_append, filter_eq_nil_iff (l := t).2, append_nil]
  intro u v; obtain ⟨i, q⟩ := getElem?_of_mem v
  have := (h'.anc.opn (as.length + i) u (by rw [getElem?_append_right (by omega)]; simpa using q)).1
  have := (near N h m).1; have := h.n; have := h.anc.len
  simp; omega
omit N h in
/-- under the grid rule every word of a live table is a held anchor at or below the grid -/
theorem grid_table {g} {b : Blk W4} {k w} (r : gridOk g s.n b = true) (m : k ∈ b) (ne : k ≠ []) (u : w ∈ k.table P s.ancs) : ∃ z ∈ s.ancs, z.2 = w ∧ z.1 ≤ s.n / g * g := by
  obtain ⟨z, t, rfl⟩ := mem_map.1 (mem_reverse.1 u); obtain ⟨t1, v⟩ := mem_filter.1 (mem_of_mem_take t)
  obtain ⟨y, my⟩ := exists_mem_of_ne_nil _ ne
  simp only [Bool.and_eq_true, decide_eq_true_eq] at v
  exact ⟨z, t1, rfl, (v.1.1.trans (min?_getD_le_of_mem (mem_map_of_mem my))).trans (of_decide_eq_true (all_eq_true.1 r y (mem_flatten.2 ⟨k, m, my⟩)))⟩
#print axioms table_same
#print axioms grid_table
#print axioms reform
#print axioms head_same
#print axioms cut_ok
#print axioms table_cut
end CompiledCircuits
