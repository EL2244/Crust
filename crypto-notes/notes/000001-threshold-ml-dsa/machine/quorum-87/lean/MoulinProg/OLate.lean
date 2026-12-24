import MoulinProg.OFormD
import MoulinProg.OLateA
/-! Pair values: keys, key polynomials, terms and tickets. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle) {o : Ops} {U : Setup} {P : SP} {rid : Y} {pub sec hd sx ks : Vec} {e x t : Nat}

/-- The peers among the first k holders. -/
def before (U : Setup) (P : SP) (k : Nat) : List Place := ((U.par P.hd).S.take k).filter (· ≠ P.i)
theorem mates_len (c : HCtx U P hd sx) : (mates U P.hd P.i).length + 1 = (U.par P.hd).S.length := by
  have n : (U.par P.hd).S.Nodup := c.ok.S_sorted.imp fun h => Fin.ne_of_lt h
  have := List.length_erase_of_mem c.batch.2
  have l := List.length_pos_of_mem c.batch.2
  rw [n.erase_eq_filter] at this
  have e : (mates U P.hd P.i).length = _ := (congrArg List.length (List.filter_congr fun a _ => by by_cases q : a = P.i <;> simp [q])).trans this
  omega
theorem before_end (c : HCtx U P hd sx) (k : Nat) (h : rd hd 7 ≤ k) : before U P k = mates U P.hd P.i ∧ (U.par P.hd).S.take k = (U.par P.hd).S := by
  have := List.take_of_length_le (l := (U.par P.hd).S) (i := k) (by have := c.nums.2.2.2.1; omega)
  exact ⟨by rw [before, this, mates], this⟩
theorem peer_step (c : HCtx U P hd sx) (k : Nat) (h : k < rd hd 7) : ∃ g ∈ (U.par P.hd).S, rd hd (16 + k) = g.val ∧ g.val < 128 ∧
    (U.par P.hd).S.take (k + 1) = (U.par P.hd).S.take k ++ [g] ∧ (g = P.i → before U P (k + 1) = before U P k) ∧
    (g ≠ P.i → before U P (k + 1) = before U P k ++ [g] ∧ (before U P k).length + 1 < rd hd 7) := by
  have n7 := c.nums.2.2.2.1
  have kn : k < (U.par P.hd).S.length := by omega
  have tk := List.take_succ_eq_append_getElem kn
  have b : (before U P (k + 1)).length ≤ (mates U P.hd P.i).length := ((List.take_sublist _ _).filter _).length_le
  have m := mates_len c
  refine ⟨_, List.getElem_mem kn, ?_, c.ok.S_old _ (List.getElem_mem kn), tk, fun q => ?_, fun q => ?_⟩
  · rw [c.par.at (k := k) (by simp [Par.places]; omega)]; simp [Par.places, List.getElem_append_left, kn]
  · rw [before, tk, List.filter_append, q, List.filter_cons_of_neg (by simp), List.filter_nil, List.append_nil, before]
  · have z : before U P (k + 1) = before U P k ++ [(U.par P.hd).S[k]] := by
      rw [before, tk, List.filter_append, List.filter_cons_of_pos (by simpa using q), List.filter_nil, before]
    rw [z, List.length_append, List.length_singleton] at b
    exact ⟨z, by omega⟩
theorem snoc_at {α : Type} {l : List α} {g a : α} {u : Nat} (h : (l ++ [g])[u]? = some a) : (u < l.length ∧ l[u]? = some a) ∨ (u = l.length ∧ a = g) := by
  by_cases q : u < l.length
  · exact .inl ⟨q, by rwa [List.getElem?_append_left q] at h⟩
  · have z := (List.getElem?_eq_some_iff.1 h).1
    rw [List.length_append, List.length_singleton] at z
    obtain rfl : u = l.length := by omega
    exact .inr ⟨rfl, by simpa using h.symm⟩
theorem Priv.xi (h : Priv o U P rid) {n z : Nat} (hn : n < 32) (hz : z < 60) :
    xiAt P.out n z = keyAmong (lateOf o P rid) (U.par P.hd).S P.i (8192 * n + 7680 + z) := by
  rw [xiAt, h _ (by omega), privAt]
  rw [if_neg (by omega), if_pos (by unfold pv pd; omega), show pv + 8192 * n + 7680 + z - pv = 8192 * n + 7680 + z by omega]
theorem row_split {m u n k z : Nat} (hn : n < 32) (hk : k < 128) (hz : z < 60) (e : m = 262144 * u + 8192 * n + 60 * k + z) :
    m % 8192 / 60 = k ∧ m % 262144 / 8192 = n ∧ m % 8192 % 60 = z := by
  obtain ⟨r, hr⟩ : ∃ r, r = 60 * k + z := ⟨_, rfl⟩
  have l : r < 8192 := by omega
  have a : m % 8192 = r := by rw [show m = 8192 * (32 * u + n) + r by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt l]
  have b : m % 262144 = 8192 * n + r := by rw [show m = 262144 * u + (8192 * n + r) by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [a, b, Nat.mul_add_div (by decide), Nat.div_eq_of_lt l, hr, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hz, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
  exact ⟨rfl, rfl, rfl⟩
theorem Priv.rows (h : Priv o U P rid) {k : Place} {n z : Nat} (hk : k ∈ (U.par P.hd).S ∧ k ≠ P.i ∧ k.val < 128) (hn : n < 32) (hz : z < 60) :
    ownAt P.out n k z = valP o (P.pk k) (.late rid (lo P.i k) (hi P.i k) false) (rowNo P.i k n z) ∧
    farAt P.out n k z = valP o (P.pk k) (.late rid (lo k P.i) (hi k P.i) false) (rowNo k P.i n z) := by
  have pp : pv ≤ pd := by decide
  have q : ∀ m, m % 8192 / 60 = k.val → (Fin.ofNat 256 (m % 8192 / 60) : Place) = k := fun m e => Fin.ext (by rw [e]; exact Nat.mod_eq_of_lt k.isLt)
  have l := hk.2.2
  have a := row_split (u := 0) (m := 8192 * n + 60 * k.val + z) hn l hz (by omega)
  have b := row_split (u := 1) (m := 262144 + 8192 * n + 60 * k.val + z) hn l hz (by omega)
  have a0 : 8192 * n + 60 * k.val + z < 262144 := by clear a b; omega
  have b0 : ¬ 262144 + 8192 * n + 60 * k.val + z < 262144 ∧ 262144 + 8192 * n + 60 * k.val + z < 524288 := by clear a b; omega
  have z1 : ∀ m, pv ≤ pd + m := fun m => Nat.le_trans pp (Nat.le_add_right ..)
  constructor
  · rw [ownAt, h _ (z1 _), privAt, if_neg (Nat.not_lt.2 (z1 _)), if_neg (Nat.not_lt.2 (Nat.le_add_right ..)), Nat.add_sub_cancel_left, q _ a.1,
      if_pos ⟨Nat.lt_trans a0 (by decide), hk.1, hk.2.1⟩, if_pos a0, a.2.1, a.2.2, rowAt, lo, hi]
    split
    · rw [lateOf, if_pos rfl]
    · rw [lateOf, if_neg hk.2.1]
  · rw [farAt, h _ (z1 _), privAt, if_neg (Nat.not_lt.2 (z1 _)), if_neg (Nat.not_lt.2 (Nat.le_add_right ..)), Nat.add_sub_cancel_left, q _ b.1,
      if_pos ⟨b0.2, hk.1, hk.2.1⟩, if_neg b0.1, b.2.1, b.2.2, rowAt, lo, hi]
    split
    · rw [lateOf, if_neg hk.2.1]
    · rw [lateOf, if_pos rfl]
theorem among_snoc {l : List Place} {g : Place} {n z : Nat} : keyAmong (lateOf o P rid) (l ++ [g]) P.i (8192 * n + 7680 + z) =
    keyAmong (lateOf o P rid) l P.i (8192 * n + 7680 + z) +
      if g = P.i then 0 else valP o (P.pk g) (.late rid (lo P.i g) (hi P.i g) false) (rowNo P.i g n 0 - 60 + z) := by
  have a : (if P.i < g then lateOf o P rid .late P.i g (262144 + (8192 * n + 7680 + z)) else if g < P.i then lateOf o P rid .late g P.i (524288 + (8192 * n + 7680 + z)) else 0) =
      if g = P.i then 0 else valP o (P.pk g) (.late rid (lo P.i g) (hi P.i g) false) (rowNo P.i g n 0 - 60 + z) := by
    by_cases q : g = P.i
    · rw [if_pos q, q, if_neg (Fin.lt_irrefl _), if_neg (Fin.lt_irrefl _)]
    · rw [if_neg q, lo, hi, rowNo]
      by_cases c1 : P.i < g
      · simp only [if_pos c1]; rw [lateOf, if_pos rfl]; congr 1; omega
      · have c3 : g < P.i := by have : ¬ P.i.val < g.val := c1; have : g.val ≠ P.i.val := fun e => q (Fin.ext e); show g.val < P.i.val; omega
        simp only [if_neg c1]; rw [if_pos c3, lateOf, if_neg q]; congr 1; omega
  rw [← a]
  simp only [keyAmong, lsum_append, lsum]; grind
theorem row_no (a b : Place) (n z : Nat) : rowNo a b n 0 - 60 + (60 + z) = rowNo a b n z := by unfold rowNo; omega
theorem term_own (h : Priv o U P rid) {k : Place} {n j : Nat} {ys : List FP} (hk : k ∈ mates U P.hd P.i) (ok : (U.par P.hd).Ok) (hn : n < 24) (hj : j < 3) :
    TermOk P.out n j k ys ↔ ys.tail = termIn (o.ro (.key (P.pk k) (.late rid (lo P.i k) (hi P.i k) false))) P.i k n j (ys.headD 0) := by
  have m := List.mem_filter.1 hk
  have q : k ∈ (U.par P.hd).S ∧ k ≠ P.i ∧ k.val < 128 := ⟨m.1, by simpa using m.2, ok.S_old k m.1⟩
  have : (tab 10 fun e => ownAt P.out n k (20 * j + e) * ys.headD 0 + ownAt P.out n k (20 * j + 10 + e)) =
      termIn (o.ro (.key (P.pk k) (.late rid (lo P.i k) (hi P.i k) false))) P.i k n j (ys.headD 0) := by
    unfold termIn tab
    refine List.map_congr_left fun e he => ?_
    have := List.mem_range.1 he
    rw [(h.rows q (by omega) (by omega)).1, (h.rows q (by omega) (by omega)).1]; rfl
  rw [TermOk, this]
set_option maxRecDepth 8000 in
theorem fars_spec (T : Tied O o) {a : Vec} {n : Nat} (c : FCtx o U P rid hd sx ks x) (ha : a.size = 7680 ∧ Bnd a 16291530649) (hn : n < 24) :
    j_fars.Does O [n] [a, hd, ks] fun _ out => ((out 0).size = 7680 ∧ Bnd (out 0) 16291530649) ∧
      ∀ u k, (partySlotOf U P).peers[u]? = some k → ∀ z, z < 60 → rd (out 0) (60 * u + z) = (farAt P.out n k z).val := by
  obtain ⟨sk, bk⟩ := c.ks_ok
  obtain ⟨n2, -, -, n7, -, -, m7, -⟩ := c.nums
  have s1 := c.par.size; have b1 := c.par.bnd
  have sr : (slice hd 480 64).toList = bytesOf rid := by have := c.late.1.slice; rwa [E2E.PF.bytesOf_length] at this
  have ps := peer_step c.toHCtx
  have pe := before_end c.toHCtx
  have pk := c.pk
  have fp : FermatPrime 16291530649 := inferInstanceAs (FermatPrime Fields.P)
  obtain ⟨sa, ba⟩ := ha
  have pr := fun g q z hz => (c.late.2.rows (k := g) (n := n) (z := z) q (by omega) hz).2
  clear c
  vc_start
  vc_step 1
  vc_for c = (before U P k).length ∧ Bnd a 16291530649 ∧ ∀ u g, (before U P k)[u]? = some g → ∀ z, z < 60 → rd a (60 * u + z) = (farAt P.out n g z).val
  · exact ⟨by simpa [before], ba, fun u g h => by simp [before] at h⟩
  · obtain ⟨i1, i2, i3⟩ := inv
    vc_split
    · obtain ⟨g, mg, rj, gl, -, g1, g2⟩ := ps k (by simpa using hc)
      vc_step 1
      vc_split
      · have ne : g ≠ P.i := fun e => by rw [e] at rj; omega
        obtain ⟨g3, g4⟩ := g2 ne
        vc_call late_at O T (i := g) (j := P.i) ⟨hj.trans rj, n2⟩ sz_v ⟨size_slice (a := ks) (o := 1704 + 64 * j) (by omega), bk.slice⟩ sr (show n < 32 by omega)
        obtain ⟨v1, v2, v3⟩ := h_j_late
        rw [show (slice ks (1704 + 64 * j) 64).toList = P.pk g by rw [← pk g mg ne, hj, rj]; exact toList_slice] at v3
        have s6 : (slice v 60 60).size = 60 := size_slice (by omega)
        vc
        rw [g3]
        refine ⟨by rw [List.length_append]; simp; omega, i2.splice v2.slice, fun u a h z hz => ?_⟩
        rcases snoc_at h with ⟨l, h⟩ | ⟨rfl, rfl⟩
        · rw [rd_splice_out (by omega)]; exact i3 u a h z hz
        · rw [← i1, rd_splice_add (by omega) (by omega), rd_slice_lt hz, v3 _ (by omega), row_no, pr a ⟨mg, ne, gl⟩ z hz]
      · vc
        rw [g1 (Fin.ext (by omega))]
        exact ⟨i1, i2, i3⟩
    · vc
      have q : rd hd 7 ≤ k := by simpa using hc
      rw [(pe _ (by omega)).1, ← (pe k q).1]
      exact ⟨i1, i2, i3⟩
  · vc
    rw [(pe 128 m7).1] at inv
    exact ⟨⟨by omega, inv.2.1⟩, inv.2.2⟩
set_option maxRecDepth 8000 in
theorem owns_spec (T : Tied O o) {a y : Vec} {n : Nat} (c : FCtx o U P rid hd sx ks x) (ha : a.size = 7680 ∧ Bnd a 16291530649) (hy : y.size = 128) (hn : n < 24) :
    j_owns.Does O [n] [a, y, hd, ks] fun _ out => ((out 0).size = 7680 ∧ Bnd (out 0) 16291530649) ∧ (out 1).size = 128 ∧ rd (out 1) 0 = 0 ∧
      (∀ z, z < 60 → rd (out 0) z = (xiAt P.out n z).val) ∧ ∀ u k, (partySlotOf U P).peers[u]? = some k →
        rd (out 1) (u + 1) = k.val + 1 ∧ ∀ z, z < 60 → rd (out 0) (60 * (u + 1) + z) = (ownAt P.out n k z).val := by
  obtain ⟨sk, bk⟩ := c.ks_ok
  obtain ⟨n2, -, -, n7, -, -, m7, -⟩ := c.nums
  have s1 := c.par.size; have b1 := c.par.bnd
  have sr : (slice hd 480 64).toList = bytesOf rid := by have := c.late.1.slice; rwa [E2E.PF.bytesOf_length] at this
  have ps := peer_step c.toHCtx
  have pe := before_end c.toHCtx
  have pk := c.pk
  have fp : FermatPrime 16291530649 := inferInstanceAs (FermatPrime Fields.P)
  obtain ⟨sa, ba⟩ := ha
  have pr := fun g q z hz => (c.late.2.rows (k := g) (n := n) (z := z) q (by omega) hz).1
  have px := fun z hz => c.late.2.xi (n := n) (z := z) (by omega) hz
  clear c
  have s0 : (slice a 0 60).size = 60 := size_slice (by omega)
  vc_start
  vc_step 3
  vc_for c = (before U P k).length + 1 ∧ Bnd a 16291530649 ∧ rd x 0 = 0 ∧
    (∀ z, z < 60 → rd a z = (keyAmong (lateOf o P rid) ((U.par P.hd).S.take k) P.i (8192 * n + 7680 + z)).val) ∧
    ∀ u g, (before U P k)[u]? = some g → rd x (u + 1) = g.val + 1 ∧ ∀ z, z < 60 → rd a (60 * (u + 1) + z) = (ownAt P.out n g z).val
  · refine ⟨by simpa [before], ba.splice (Bnd.zeros (by decide)), rd_wr_same (by omega), fun z hz => ?_, fun u g h => by simp [before] at h⟩
    rw [rd_splice_in (by omega) (by rw [size_zeros]; omega) (by omega), rd_zeros]
    exact Zp.val_zero.symm
  · obtain ⟨i1, i2, i0, i4, i3⟩ := inv
    vc_split
    · obtain ⟨g, mg, rj, gl, tk, g1, g2⟩ := ps k (by simpa using hc)
      vc_step 1
      vc_split
      · have ne : g ≠ P.i := fun e => by rw [e] at rj; omega
        obtain ⟨g3, g4⟩ := g2 ne
        vc_call late_at O T (i := P.i) (j := g) ⟨n2, hj.trans rj⟩ sz_v ⟨size_slice (a := ks) (o := 1704 + 64 * j) (by omega), bk.slice⟩ sr (show n < 32 by omega)
        obtain ⟨v1, v2, v3⟩ := h_j_late
        rw [show (slice ks (1704 + 64 * j) 64).toList = P.pk g by rw [← pk g mg ne, hj, rj]; exact toList_slice] at v3
        have s6 : (slice v 60 60).size = 60 := size_slice (by omega)
        have A : IsV (slice a 0 60) 60 fun z => keyAmong (lateOf o P rid) ((U.par P.hd).S.take k) P.i (8192 * n + 7680 + z) :=
          ⟨size_slice (by omega), fun z hz => by rw [rd_slice_lt hz, Nat.zero_add]; exact i4 z hz⟩
        have B : IsV (slice v 0 60) 60 fun z => valP o (P.pk g) (.late rid (lo P.i g) (hi P.i g) false) (rowNo P.i g n 0 - 60 + z) :=
          ⟨size_slice (by omega), fun z hz => by rw [rd_slice_lt hz, Nat.zero_add]; exact v3 z (by omega)⟩
        vc_call vadd_spec O Md.P A B
        have s7 := h_j_vadd.size
        vc
        rw [g3, tk]
        refine ⟨by rw [List.length_append]; simp; omega, (i2.splice h_j_vadd.bnd).splice v2.slice, by rw [rd_wr_ne (by omega)]; exact i0,
          fun z hz => ?_, fun u b h => ?_⟩
        · rw [rd_splice_out (by omega), rd_splice_in (by omega) (by omega) (by omega), among_snoc, if_neg ne]; exact h_j_vadd.get hz
        · rcases snoc_at h with ⟨l, h⟩ | ⟨rfl, rfl⟩
          · exact ⟨by rw [rd_wr_ne (by omega)]; exact (i3 u b h).1, fun z hz => by
              rw [rd_splice_out (by omega), rd_splice_out (by omega)]; exact (i3 u b h).2 z hz⟩
          · rw [← i1]
            exact ⟨by rw [rd_wr_same (by omega)]; omega, fun z hz => by
              rw [rd_splice_add (by omega) (by rw [size_splice]; omega), rd_slice_lt hz, v3 _ (by omega), row_no, pr b ⟨mg, ne, gl⟩ z hz]⟩
      · vc
        have q : g = P.i := Fin.ext (by omega)
        rw [g1 q, tk]
        exact ⟨i1, i2, i0, fun z hz => by rw [among_snoc, if_pos q, Lean.Grind.Semiring.add_zero]; exact i4 z hz, i3⟩
    · vc
      have q : rd hd 7 ≤ k := by simpa using hc
      rw [(pe k q).1] at i1 i3
      rw [(pe k q).2] at i4
      rw [(pe _ (by omega)).1, (pe (k + 1) (by omega)).2]
      exact ⟨i1, i2, i0, i4, i3⟩
  · vc
    rw [(pe 128 m7).1, (pe 128 m7).2] at inv
    exact ⟨⟨by omega, inv.2.1⟩, by omega, inv.2.2.1, fun z hz => by rw [px z hz]; exact inv.2.2.2.1 z hz, inv.2.2.2.2⟩
end Threshold.JPf
