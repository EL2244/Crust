import CallerProg.NamingSpecD
/-! Contracts: the test of a naming. -/
namespace Threshold.CCode
open Threshold.Lang Threshold.Caller Classical
variable (O : Oracle) {ls : List Bytes}

theorem c_heads.size : c_heads.data.size = 7 := by decide
theorem c_heads.bnd : Bnd c_heads.data 35 := Bnd.of_all (by decide) (by decide)
theorem heads_at : ∀ i < 6, rd c_heads.data i ≤ rd c_heads.data (i + 1) ∧
    (slice c_words.data (rd c_heads.data i) (rd c_heads.data (i + 1) - rd c_heads.data i)).toList = heads.getD i [] := by decide
theorem cut_all {l : Bytes} : cut l 0 l.length = l := by simp [cut]
theorem cut_rest {l : Bytes} {o : Nat} : cut l o (l.length - o) = l.drop o := by rw [cut, List.take_of_length_le (by simp)]
theorem c_tops.spec (t s : Vec) (hs : s.size = 135) (h : Starts s ls) (e : unlines ls = t.toList) (h6 : 6 ≤ ls.length) (ht : t.size < 2 ^ 32) :
    c_tops.Does O [] [t, s] fun r _ => r = bit (Tops ls) := by
  vc_start; vc
  vc_for ok = bit (∀ j < i, (ls.getD j []).length ≤ 400 ∧ heads.getD j [] <+: ls.getD j [])
  · exact (bit_pos nofun).symm
  · obtain ⟨l1, l2, l3⟩ := h.line e (i := i) (by omega)
    obtain ⟨k1, k2⟩ := heads_at i hi_i
    have := c_heads.bnd (i + 1)
    vc
    have := l3 0 _ (Nat.le_of_eq (Nat.zero_add _))
    rw [cut_all, Nat.add_zero] at this
    rw [k2, show rd s (i + 1) - 1 - rd s i = (ls.getD i []).length by omega, this] at h_c_starts
    rw [hok, inv, h_c_starts, band, band]
    exact bit_congr (by rw [forall_lt_succ', and_assoc]; exact and_congr_right fun _ => and_congr_left fun _ => by omega)
  · vc; exact inv.trans (bcongr .rfl)
theorem c_keyed.spec (k : Vec) (bk : Bnd k 256) : c_keyed.Does O [] [k] fun r _ => r = bit (KeyForm k.toList) := by
  vc_start; vc
  vc_for ok = bit (k.size = 128 ∧ ∀ j < i, HexDigit (rd k j))
  · exact bit_congr (by simp)
  · vc
    rw [hok, inv, band, hx]; exact bcongr (by rw [forall_lt_succ', and_assoc]; rfl)
  · have m : (∀ v ∈ k.toList, HexDigit v) ↔ ∀ j < k.size, HexDigit (rd k j) := by
      rw [toList_eq_map rfl]; simp
    unfold KeyForm
    vc
    · have : k.toList = [rd k 0] := by rw [toList_eq_map hc]; rfl
      rw [this]; exact bcongr (by simp)
    · rw [inv, m, length_toList']
      exact bcongr ⟨.inr, fun h => h.resolve_left fun y => hc (by simpa using congrArg List.length y)⟩
/-- p holds place and length of the first n operators. -/
def Placed (p t : Vec) (ls : List Bytes) (n : Nat) : Prop := ∀ j < n, rd p (5 + 2 * j) ≤ 100 ∧ rd p (4 + 2 * j) + rd p (5 + 2 * j) ≤ t.size ∧
  (slice t (rd p (4 + 2 * j)) (rd p (5 + 2 * j))).toList = opOf ls j
theorem c_rows.spec (n : Nat) (p t s : Vec) (hp : p.size = 260) (hs : s.size = 135) (h : Starts s ls) (e : unlines ls = t.toList) (hn : n + 6 = ls.length)
    (hl : n ≤ 128) (ht : t.size < 2 ^ 32) (bt : Bnd t 256) :
    c_rows.Does O [n] [p, t, s] fun r out => r = bit (∀ j < n, Row ls j) ∧ (r = 1 → Placed (out 0) t ls n) := by
  vc_start; vc
  vc_for Bnd a 256 ∧ ok = bit (∀ j < i, Row ls j) ∧ (ok = 1 → Placed p t ls i)
  · exact ⟨Bnd.zeros (by decide), (bit_pos nofun).symm, fun _ => nofun⟩
  · obtain ⟨i1, i2, i3⟩ := inv
    obtain ⟨l1, l2, l3⟩ := h.line e (i := 6 + i) (by omega)
    rw [show 6 + i + 1 = 7 + i by omega] at l1 l2
    vc_step 1
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := h_c_dec
    have b : Bnd (wr (splice a 0 a') l 32) 256 := (i1.splice d6).wr (by omega)
    have k : (slice (wr (splice a 0 a') l 32) 0 (l + 1)).toList = dec i ++ [32] := by
      rw [← take_toList, take_wr_succ (by simp; omega), toList_splice (by omega), d5]; simp [d1]
    vc
    · have q : (slice t (rd s (6 + i)) (l + 1) = slice (wr (splice a 0 a') l 32) 0 (l + 1)) ↔ Row ls i := by
        have := l3 0 (l + 1) (by omega)
        rw [Nat.add_zero, cut_zero] at this
        rw [vec_eq, k, this, Row, List.prefix_iff_eq_take, List.length_append, ← d1]
        exact ⟨fun y => ⟨by omega, y.symm⟩, fun y => y.2.symm⟩
      refine ⟨b, by rw [hok, i2, h_c_same, band]; exact bcongr (by rw [forall_lt_succ', q]), fun o j hj => ?_⟩
      by_cases y : j = i
      · subst y
        rw [rd_wr_same (by simp; omega), rd_wr_ne (by omega), rd_wr_same (by omega), Nat.add_assoc (rd s (6 + j)) l 1, l3 (l + 1) _ (by omega), opOf, ← d1, ← cut_rest]
        exact ⟨by omega, by omega, by congr 1; omega⟩
      · rw [rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega)]
        refine i3 ?_ j (by omega)
        have := @Nat.and_le_left ok_0 c_same_r
        have := @bit_le (∀ j < i, Row ls j) _
        omega
    · refine ⟨b, (bit_neg fun y => hc ?_).symm, nofun⟩
      obtain ⟨y1, y2⟩ := y i (by omega)
      have := y2.length_le
      rw [List.length_append, ← d1] at this
      simp only [List.length_singleton] at this; omega
  · vc; exact inv.2
theorem c_first.spec (i n : Nat) (p t : Vec) (hp : p.size = 260) (h : Placed p t ls n) (hi : i < n) (hn : n ≤ 128) (bt : Bnd t 256) :
    c_first.Does O [i] [p, t] fun r _ => r = bit (∀ j < i, opOf ls i ≠ opOf ls j) := by
  vc_start; vc
  vc_for ok = bit (∀ k < j, opOf ls i ≠ opOf ls k)
  · exact (bit_pos nofun).symm
  · obtain ⟨a1, a2, a3⟩ := h i hi
    obtain ⟨b1, b2, b3⟩ := h j (by omega)
    vc
    rw [hok, inv, h_c_equal, bnot, band]; exact bcongr (by rw [forall_lt_succ', vec_eq, a3, b3])
  · vc; exact inv
theorem c_distinct.spec (n : Nat) (p t : Vec) (hp : p.size = 260) (h : Placed p t ls n) (hn : n ≤ 128) (bt : Bnd t 256) :
    c_distinct.Does O [n] [p, t] fun r _ => r = bit (∀ i < n, ∀ j < i, opOf ls i ≠ opOf ls j) := by
  vc_start; vc
  vc_for ok = bit (∀ k < i, ∀ j < k, opOf ls k ≠ opOf ls j)
  · exact (bit_pos nofun).symm
  · vc_call (c_first.spec O i n p t hp h hi_i hn bt)
    vc
    rw [hok, inv, h_c_first, band]; exact bit_congr forall_lt_succ'.symm
  · vc; exact inv

/-- p and hd tell where the parts of the naming n lie in the text t. -/
structure Laid (n : Naming) (t : Bytes) (p hd : Vec) : Prop where
  head : hd.toList = n.own.head
  fit : n.own.Fit
  fixed : rd p 0 ≤ t.length ∧ t.take (rd p 0) = n.fixed.flatMap (· ++ [10])
  key : rd p 1 + rd p 2 ≤ t.length ∧ cut t (rd p 1) (rd p 2) = n.key
  ops : ∀ i < n.own.N, rd p (5 + 2 * i) ≤ 100 ∧ rd p (4 + 2 * i) + rd p (5 + 2 * i) ≤ t.length ∧
    cut t (rd p (4 + 2 * i)) (rd p (5 + 2 * i)) = n.operators.getD i []
theorem c_named.spec (d : Nat) (p hd t : Vec) (hp : p.size = 260) (sh : hd.size = 4) (ht : t.size < 2 ^ 32) (hd' : d < 2 ^ 64) (bh : Bnd hd 256) (bt : Bnd t 256) :
    c_named.Does O [d] [p, hd, t] fun r out => r ≤ 1 ∧ Bnd (out 1) 256 ∧ (r = 0 → named d t.toList = none) ∧
      (r = 1 → ∃ n, named d t.toList = some n ∧ Laid n t.toList (out 0) (out 1)) := by
  vc_start
  vc_step 1
  obtain ⟨c1, c2, c3⟩ := h_c_lines
  by_cases z : c = 0
  · have no : named d t.toList = none := named_none fun ls cs y => c2 z ls (fun q => by have := y.six; simp [q] at this)
      (by have := y.count; have := y.ok.fit.small; have := y.six; simp only [build, Naming.own] at *; omega) y.plain
    subst z
    vc_step 1
    iterate 3 (vc_cut ok = 0; · (vc_split <;> first | omega | (vc; omega) | vc))
    vc_split
    · omega
    vc
    exact ⟨by omega, bh, fun _ => no, by omega⟩
  obtain ⟨ls, e1, e2, e3, e4⟩ := c3 z
  have no : (∀ cs, ¬ Passes d ls cs) → named d t.toList = none := fun y => named_none fun ls' cs q r => by
    obtain rfl := unlines_inj (fun l m => (q.plain l m).line) (fun l m => (e2 l m).line) (r.trans e3.symm)
    exact y cs q
  vc_step 1
  vc_cut ok = bit (6 ≤ c ∧ Tops ls)
  · vc_split
    · vc_call (c_tops.spec O t s sz_s e4 e3 (by omega) ht)
      vc
      exact h_c_tops.trans (bcongr (by simp [hc]))
    · vc; exact (bit_neg (by omega)).symm
  vc_cut ok ≤ 1 ∧ (ok = 0 → named d t.toList = none) ∧ (ok = 1 → 6 ≤ c ∧ Tops ls ∧ (∀ j < c - 6, Row ls j) ∧ Placed p t ls (c - 6))
  · vc_split
    · obtain ⟨y1, y2⟩ := bit_eq_one.1 (hcut ▸ hc)
      vc_call (c_rows.spec O (c - 6) p t s hp sz_s e4 e3 (by omega) (by omega) ht bt)
      vc
      obtain ⟨r1, r2⟩ := h_c_rows
      exact ⟨r1 ▸ bit_le, fun o => no fun cs q => bit_eq_zero.1 (r1 ▸ o) (e1 ▸ q.rows), fun o => ⟨y1, y2, bit_eq_one.1 (r1 ▸ o), r2 o⟩⟩
    · vc
      exact ⟨hcut ▸ bit_le, fun o => no fun cs q => bit_eq_zero.1 (hcut ▸ o) ⟨e1 ▸ q.six, q.tops⟩, fun o => absurd o hc⟩
  vc_cut ok ≤ 1 ∧ (ok = 0 → named d t.toList = none) ∧ (ok = 1 → 6 ≤ c ∧ Tops ls ∧ (∀ j < c - 6, Row ls j) ∧ Placed p t ls (c - 6) ∧
    ∀ i < c - 6, ∀ j < i, opOf ls i ≠ opOf ls j)
  · vc_split
    · obtain ⟨y1, y2, y3, y4⟩ := hcut.2.2 hc
      vc_call (c_distinct.spec O (c - 6) p t sz_p y4 (by omega) bt)
      vc
      exact ⟨h_c_distinct ▸ bit_le, fun o => no fun cs q => bit_eq_zero.1 (h_c_distinct ▸ o) (e1 ▸ q.apart),
        fun o => ⟨y1, y2, y3, y4, bit_eq_one.1 (h_c_distinct ▸ o)⟩⟩
    · vc
      exact ⟨hcut.1, hcut.2.1, fun o => absurd o hc⟩
  vc_split
  · obtain ⟨y1, y2, y3, y4, y5⟩ := hcut.2.2 hc
    obtain ⟨a1, a2, a3⟩ := e4.line e3 (i := 3) (by omega)
    obtain ⟨b1, b2, b3⟩ := e4.line e3 (i := 4) (by omega)
    obtain ⟨f1, f2, f3⟩ := e4.line e3 (i := 5) (by omega)
    have a4 : 6 ≤ (ls.getD 3 []).length := (y2 3 (by omega)).2.length_le
    have b4 : 7 ≤ (ls.getD 4 []).length := (y2 4 (by omega)).2.length_le
    have f4 : 4 ≤ (ls.getD 5 []).length := (y2 5 (by omega)).2.length_le
    simp only [Nat.reduceAdd] at a1 a2 b1 b2 f1 f2
    have a5 := a3 6 (rd s 4 - rd s 3 - 7) (by omega)
    have b5 := b3 7 (rd s 5 - rd s 4 - 8) (by omega)
    have f5 := f3 4 (rd s 6 - rd s 5 - 5) (by omega)
    rw [show rd s 4 - rd s 3 - 7 = (ls.getD 3 []).length - 6 by omega, cut_rest, show (ls.getD 3 []).length - 6 = rd s 4 - rd s 3 - 7 by omega] at a5
    rw [show rd s 5 - rd s 4 - 8 = (ls.getD 4 []).length - 7 by omega, cut_rest, show (ls.getD 4 []).length - 7 = rd s 5 - rd s 4 - 8 by omega] at b5
    rw [show rd s 6 - rd s 5 - 5 = (ls.getD 5 []).length - 4 by omega, cut_rest, show (ls.getD 5 []).length - 4 = rd s 6 - rd s 5 - 5 by omega] at f5
    clear a3 b3 f3
    vc_step 3
    obtain ⟨k1, k2, k3, k4⟩ := h_c_sizes
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := h_c_dec
    rw [a5] at k3 k4
    vc_split
    · have := Nat.mod_lt d (show 0 < k by omega)
      vc
      obtain ⟨cs, m1, m2, m3, m4⟩ := k4 hc
      have n1 : slice t (rd s 4 + 7) (rd s 5 - rd s 4 - 8) = slice a 0 l ↔ (ls.getD 4 []).drop 7 = dec d := by
        rw [vec_eq, b5, ← take_toList, d5, List.take_left' d1.symm]
      have n2 := m4 _ this
      have n3 : rd g (4 * (d % k) + 2) = (cs.getD (d % k) ⟨0, 0, 0, 0⟩).N := by
        rw [← rd_slice_lt (n := 4) (by omega), rd_of_toList n2]; rfl
      rw [h_c_equal, h_c_keyed, band, band, f5, n3] at hok
      refine ⟨bok, k2.slice, fun o => no fun cs' q => bit_eq_zero.1 (hok.symm.trans o) ⟨⟨n1.2 q.number, q.key⟩, ?_⟩, fun o => ?_⟩
      · obtain rfl := sizesText_inj m2 q.sizes.2.2.2 (m3.symm.trans q.sizes.1)
        rw [← m1, ← e1]; exact q.count
      · obtain ⟨⟨o1, o2⟩, o3⟩ := bit_eq_one.1 (hok.symm.trans o)
        have q : Passes d ls cs := ⟨by omega, e2, y2, ⟨m3, by omega, by omega, m2⟩, n1.1 o1, o2, by rw [e1, m1]; exact o3, e1 ▸ y3, e1 ▸ y5⟩
        have w : (build d ls cs).own.N = c - 6 := by rw [o3, ← m1]; rfl
        refine ⟨_, e3 ▸ q.named, by rw [n2, ← m1]; rfl, q.ok.fit, ?_, ?_, fun i hi => ?_⟩
        · rw [rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_same (by omega), length_toList']
          refine ⟨a2, ?_⟩
          have u : (build d ls cs).fixed = ls.take 4 := by rw [← q.lines]; rfl
          rw [u, e4 4 (by omega), ← e3]
          conv => lhs; arg 2; rw [← List.take_append_drop 4 ls, unlines, List.flatMap_append]
          exact List.take_left' rfl
        · rw [rd_wr_same (by simp; omega), rd_wr_ne (by omega), rd_wr_same (by simp; omega), length_toList', cut_toList]
          exact ⟨by omega, f5⟩
        · rw [rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega),
            length_toList', cut_toList]
          obtain ⟨v1, v2, v3⟩ := y4 i (w ▸ hi)
          refine ⟨v1, v2, v3.trans ?_⟩
          simp [build, List.getD_eq_getElem?_getD, show i < ls.length - 6 by omega]
    · vc
      exact ⟨by omega, bh, fun _ => no fun cs q => k3 (by omega) cs q.sizes.2.1 q.sizes.2.2.1 q.sizes.2.2.2 q.sizes.1, nofun⟩
  · vc
    exact ⟨hcut.1, bh, hcut.2.1, fun o => absurd o hc⟩
end Threshold.CCode
