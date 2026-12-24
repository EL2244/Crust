import MoulinProg.KDealE
import MoulinProg.KDealG
import MoulinProg.KRoundCode
/-! Contract: the draw of the audit. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
variable (O : Oracle)

theorem take_of_rd {a : Vec} {l : List Nat} (h : l.length ≤ a.size) (e : ∀ i, i < l.length → rd a i = l.getD i 0) : a.toList.take l.length = l := by
  rw [← toList_slice_zero]
  exact toList_of_rd (size_slice (by omega)) fun i hi => by
    rw [size_slice (by omega)] at hi
    rw [rd_slice_lt hi, Nat.zero_add, e i hi]
theorem mask_eq : ∀ l, l ≤ 64 → (l ||| l / 2 ^ 1 ||| (l ||| l / 2 ^ 1) / 2 ^ 2) ||| (l ||| l / 2 ^ 1 ||| (l ||| l / 2 ^ 1) / 2 ^ 2) / 2 ^ 4 =
    2 ^ Sig.bitlength l - 1 := by decide +kernel
theorem getD_eraseIdx (L : List Nat) (g j : Nat) : (L.eraseIdx g).getD j 0 = if j < g then L.getD j 0 else L.getD (j + 1) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eraseIdx]
  split <;> rfl
theorem filter_back {L : List Nat} {n : Nat} (h : L.Sublist (List.range n)) :
    (List.range n).filter (fun c => decide (c ∉ (List.range n).filter fun c => decide (c ∉ L))) = L := by
  have p : L.Pairwise (· < ·) := List.pairwise_lt_range.sublist h
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h1 h2 => by omega) (List.pairwise_lt_range.filter _) p ?_
  refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (List.nodup_range.sublist h)).2 fun c => ?_
  have := fun m => List.mem_range.1 (h.subset (a := c) m)
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · intro ⟨a, b⟩; exact byContradiction fun m => b ⟨a, m⟩
  · intro m; exact ⟨this m, fun x => x.2 m⟩
/-- Block b of the stream of the audit. -/
theorem audit_block {o : Ops} (hO : Tied O o) {rid : Y} {salt : Bytes} (hs : Octs 64 salt) {b t : Nat} (hb : b < 256) (ht : t < 4096) :
    byteAt O .cshake ([69, b, 0] ++ (bytesOf rid ++ salt)) t = (o.ro (.pub (.audit rid salt))).byte (4096 * b + t) := by
  rw [← hO.bytes (.pub (.audit rid salt)) b t hs rfl (by omega) ht]
  have e : input (.pub (.audit rid salt)) b = [69, b, 0] ++ (bytesOf rid ++ salt) := by
    show 69 :: [b / 256 ^ 0 % 256, b / 256 ^ 1 % 256] ++ (bytesOf rid ++ salt) = _
    rw [show b / 256 ^ 0 % 256 = b by omega, show b / 256 ^ 1 % 256 = 0 by omega]
  rw [e]; rfl
/-- The list L of the pairs that are left stands in a. -/
structure LeftIn (a : Vec) (L : List Nat) (n m : Nat) : Prop where
  len : L.length = m
  sub : L.Sublist (List.range n)
  get : ∀ j, j < m → rd a j = L.getD j 0
theorem LeftIn.facts {a L n m} (h : LeftIn a L n m) : (∀ i j, i < j → j < m → rd a i < rd a j) ∧ (∀ j, j < m → rd a j < n) ∧
    ∀ c, c ∈ L ↔ ∃ j, j < m ∧ rd a j = c := by
  have g : ∀ j (hj : j < L.length), rd a j = L[j] := fun j hj => by
    rw [h.get j (h.len ▸ hj), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  have l := h.len
  refine ⟨fun i j hi hj => ?_, fun j hj => ?_, fun c => ⟨fun hc => ?_, fun ⟨j, hj, e⟩ => ?_⟩⟩
  · rw [g i (by omega), g j (by omega)]
    exact List.pairwise_iff_getElem.1 (List.pairwise_lt_range.sublist h.sub) i j (by omega) (by omega) hi
  · rw [g j (by omega)]; exact List.mem_range.1 (h.sub.subset (List.getElem_mem _))
  · obtain ⟨j, hj, e⟩ := List.getElem_of_mem hc
    exact ⟨j, by omega, by rw [g j hj, e]⟩
  · rw [← e, g j (by omega)]; exact List.getElem_mem _
theorem LeftIn.erase {a a' L n m g j m'} (h : LeftIn a L n m) (hg : g < m) (hj : m - 1 ≤ j) (hm : m' = m - 1)
    (h1 : ∀ i, g ≤ i → i < j → rd a' i = rd a (i + 1)) (h2 : ∀ i, i < g ∨ j ≤ i → rd a' i = rd a i) : LeftIn a' (L.eraseIdx g) n m' := by
  have l := h.len
  refine ⟨by rw [List.length_eraseIdx, if_pos (by omega)]; omega, (List.eraseIdx_sublist ..).trans h.sub, fun i hi => ?_⟩
  rw [getD_eraseIdx]
  split
  · rw [h2 i (.inl ‹_›), h.get i (by omega)]
  · rw [h1 i (by omega) (by omega), h.get _ (by omega)]
/-- The pairs below c are sorted out: x struck ones in aud, y others. -/
def Sorted (left aud : Vec) (n m c x y : Nat) : Prop := Bnd aud 64 ∧ x + y ≤ c ∧ ∀ L, LeftIn left L n m → x + y = c ∧ y ≤ m ∧
  (∀ j, j < y → rd left j < c) ∧ (∀ j, y ≤ j → j < m → c ≤ rd left j) ∧ x = ((List.range c).filter fun c => decide (c ∉ L)).length ∧
  ∀ i, i < x → rd aud i = ((List.range c).filter fun c => decide (c ∉ L)).getD i 0
theorem Sorted.hit {left aud n m c x y y'} (h : Sorted left aud n m c x y) (hy : y < m) (e : rd left y = c) (hy' : y' = y + 1) :
    Sorted left aud n m (c + 1) x y' := by
  subst hy'
  refine ⟨h.1, by have := h.2.1; omega, fun L hL => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.2.2 L hL
  obtain ⟨f1, -, f3⟩ := hL.facts
  have mem : c ∈ L := (f3 c).2 ⟨y, hy, e⟩
  have ef : ((List.range (c + 1)).filter fun c => decide (c ∉ L)) = (List.range c).filter fun c => decide (c ∉ L) := by
    rw [List.range_succ, List.filter_append]; simp [mem]
  rw [ef]
  refine ⟨by omega, by omega, fun j hj => ?_, fun j h1 h2 => ?_, a5, a6⟩
  · by_cases k : j = y
    · subst k; omega
    · have := a3 j (by omega); omega
  · have := f1 y j (by omega) h2; omega
theorem Sorted.miss {left aud n m c x y x'} (h : Sorted left aud n m c x y) (e : ¬ (y < m ∧ rd left y = c)) (hc : c < 64) (hs : aud.size = 64)
    (hx' : x' = x + 1) : Sorted left (wr aud x c) n m (c + 1) x' y := by
  subst hx'
  have b := h.2.1
  refine ⟨h.1.wr hc, by omega, fun L hL => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.2.2 L hL
  obtain ⟨f1, -, f3⟩ := hL.facts
  have up : ∀ j, y ≤ j → j < m → c + 1 ≤ rd left j := fun j h1 h2 => by
    have := a4 y (Nat.le_refl _) (by omega)
    by_cases k : j = y
    · subst k; omega
    · have := f1 y j (by omega) h2; omega
  have mem : c ∉ L := fun m => by
    obtain ⟨j, hj, ej⟩ := (f3 c).1 m
    by_cases k : j < y
    · have := a3 j k; omega
    · have := up j (by omega) hj; omega
  have ef : ((List.range (c + 1)).filter fun c => decide (c ∉ L)) = ((List.range c).filter fun c => decide (c ∉ L)) ++ [c] := by
    rw [List.range_succ, List.filter_append]; simp [mem]
  rw [ef]
  refine ⟨by omega, a2, fun j hj => by have := a3 j hj; omega, up, by rw [List.length_append, ← a5]; rfl, fun i hi => ?_⟩
  rw [rd_wr, List.getD_eq_getElem?_getD]
  split
  · rw [List.getElem?_append_right (by omega), show i - _ = 0 by omega]; rfl
  · rw [List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]; exact a6 i (by omega)
theorem strike_succ (B : Nat → Nat) (l f pos : Nat) : strike B l (f + 1) pos =
    if B pos % 2 ^ Sig.bitlength l < l then some (B pos % 2 ^ Sig.bitlength l, pos + 1) else strike B l f (pos + 1) := rfl
theorem strikes_succ (B : Nat → Nat) (m : Nat) (L : List Nat) (pos : Nat) : strikes B (m + 1) L pos =
    (strike B L.length 1026 pos).bind fun x => strikes B m (L.eraseIdx x.1) x.2 := rfl
variable {o : Ops} {rid : Y} {hd salt : Vec}
/-- The bits of the rows stand in st from pos on. -/
theorem audraw_spec (hO : Tied O o) {st aud left : Vec} {k n : Nat} (h0 : hd.size = 608) (hr : Has hd 480 (bytesOf rid)) (hs : Octs 64 salt.toList)
    (bs : Bnd st 256) (h1 : 20226 * k + 4095 ≤ st.size) (h1' : st.size < 2 ^ 40) (h2 : aud.size = 64) (b2 : Bnd aud 64) (h3 : left.size = 64)
    (hk : k ≤ 32) (hn : k < n) (hn' : n ≤ 64) :
    j_audraw.Does O [k, n] [st, aud, left, hd, salt] fun r out => (out 0).size = st.size ∧ Bnd (out 0) 256 ∧ (out 1).size = 64 ∧ Bnd (out 1) 64 ∧
      (out 2).size = 64 ∧ Bnd (out 2) 64 ∧ r ≤ 1026 * k + 1 ∧
      match auditOf k n salt.toList (o.ro (.pub (.audit rid salt.toList))).byte with
      | .draw _ l rows => 1 ≤ r ∧ l.Pairwise (· < ·) ∧ l.length = k ∧ (∀ c ∈ l, c < n) ∧ (out 1).toList.take k = l ∧
          (out 2).toList.take (n - k) = (List.range n).filter (· ∉ l) ∧
          rows = tab 40 fun j => tab (3840 * k) fun m => (rd (out 0) (r - 1 + 480 * k * j + m / 8)).testBit (m % 8)
      | _ => r = 0 := by
  have ss : salt.size = 64 := by have := hs.1; simpa using this
  have er : (slice hd 480 64).toList = bytesOf rid := by
    have := hr.slice; rwa [show (bytesOf rid).length = 64 by simp [bytesOf]] at this
  have blk := fun b t => audit_block O hO (rid := rid) hs (b := b) (t := t)
  generalize (o.ro (.pub (.audit rid salt.toList))).byte = B at blk ⊢
  vc_start
  vc
  vc_for rd h 0 = 69 ∧ rd h 2 = 0 ∧ Bnd st 256 ∧ ∀ m, m < 4096 * b → m < 20226 * k → rd st m = B m
  · exact ⟨by simp [rd_wr], by simp [rd_wr], bs, fun m hm => by omega⟩
  · obtain ⟨i1, i2, i3, i4⟩ := inv
    vc_split
    · vc
      have eh : (wr h 1 b).toList = [69, b, 0] := by
        rw [toList_eq_map (n := 3) (by simp [sz_h])]
        simp [List.range_succ, rd_wr, sz_h, i1, i2]
      refine ⟨by rw [rd_wr_ne (by decide), i1], by rw [rd_wr_ne (by decide), i2], i3.splice bnd_s, fun m h4 h5 => ?_⟩
      by_cases c : m < 4096 * b
      · rw [rd_splice_out (.inl c), i4 m c h5]
      · rw [rd_splice_in (by omega) (by omega) (by omega), rd_of_stream xof_s (by omega), eh, er, blk _ _ (by omega) (by omega)]
        exact congrArg B (by omega)
    · vc
      exact ⟨i1, i2, i3, fun m _ h5 => i4 m (by omega) h5⟩
  · obtain ⟨-, -, s3, s4⟩ := inv
    vc_for ∀ i, i < j → rd left i = i
    · intro i hi; omega
    · vc
      intro i hi
      rw [rd_wr]; split
      · omega
      · exact inv i (by omega)
    · have l0 := inv
      vc_for pos ≤ 1026 * t ∧ Bnd left 64 ∧ ((ok = 1 ∧ ∃ L, LeftIn left L n (n - t) ∧ strikes B k (List.range n) 0 = strikes B (k - t) L pos) ∨
        (ok = 0 ∧ strikes B k (List.range n) 0 = none))
      · refine ⟨by omega, Bnd.of_lt (by decide) fun i hi => by rw [l0 i (by omega)]; omega,
          .inl ⟨rfl, List.range n, ⟨by simp, List.Sublist.refl _, fun j hj => ?_⟩, rfl⟩⟩
        rw [l0 j (by omega), List.getD_eq_getElem?_getD, List.getElem?_range (by omega)]; rfl
      · obtain ⟨p1, p2, p3⟩ := inv
        vc
        have em : mask = 2 ^ Sig.bitlength l - 1 := by rw [hmask, hmask_1, hmask_0]; exact mask_eq l (by omega)
        vc_for (got = 64 ∧ pos = pos₀ + u ∧ strike B l 1026 pos₀ = strike B l (1026 - u) pos) ∨
          (got < l ∧ pos ≤ pos₀ + u ∧ strike B l 1026 pos₀ = some (got, pos))
        · exact .inl ⟨rfl, rfl, rfl⟩
        · rcases inv with ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩
          · rw [show 1026 - u = (1026 - (u + 1)) + 1 by omega, strike_succ B l (1026 - (u + 1)), ← s4 _ (by omega) (by omega), ← Nat.and_two_pow_sub_one_eq_mod, ← em] at q3
            vc_split
            · vc
              · rw [← hv, if_pos hc, ← hpos] at q3
                exact .inr ⟨hc, by omega, q3⟩
              · rw [← hv, if_neg hc, ← hpos] at q3
                exact .inl ⟨q1, by omega, q3⟩
            · omega
          · vc_split
            · omega
            · vc
              exact .inr ⟨q1, by omega, q3⟩
        · have st1 : ∀ L : List Nat, L.length = n - t → ∀ p, strikes B (k - t) L p =
              (strike B l 1026 p).bind fun x => strikes B (k - (t + 1)) (L.eraseIdx x.1) x.2 := fun L e p => by
            rw [show k - t = (k - (t + 1)) + 1 by omega, strikes_succ, e, hl]
          rcases inv with ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩
          · vc_split
            · vc
              refine ⟨by omega, p2, .inr ⟨rfl, ?_⟩⟩
              rcases p3 with ⟨-, L, a, e⟩ | ⟨-, e⟩
              · rw [e, st1 L a.len, q3]; rfl
              · exact e
            · omega
          · vc_split
            · omega
            · vc_for Bnd left 64 ∧ (∀ i, got ≤ i → i < j → rd left i = rd left₀ (i + 1)) ∧ ∀ i, i < got ∨ j ≤ i → rd left i = rd left₀ i
              · exact ⟨p2, fun i h1 h2 => by omega, fun _ _ => rfl⟩
              · obtain ⟨r1, r2, r3⟩ := inv
                vc
                refine ⟨r1.wr (r1 _), fun i h1 h2 => ?_, fun i hi => ?_⟩
                · rw [rd_wr]; split
                  · rw [r3 _ (by omega), ‹i = j ∧ _›.1]
                  · exact r2 i h1 (by omega)
                · rw [rd_wr_ne (by omega)]; exact r3 i (by omega)
              · obtain ⟨r1, r2, r3⟩ := inv
                vc
                refine ⟨by omega, r1, ?_⟩
                rcases p3 with ⟨e0, L, a, e⟩ | ⟨e0, e⟩
                · exact .inl ⟨e0, _, a.erase (by omega) (by omega) (by omega) r2 r3, by rw [e, st1 L a.len, q3]; rfl⟩
                · exact .inr ⟨e0, e⟩
      · obtain ⟨p1, p2, p3⟩ := inv
        vc
        vc_for Sorted left aud n (n - k) c x y
        · exact ⟨b2, by omega, fun L _ => ⟨rfl, by omega, fun j hj => by omega, fun _ _ _ => by omega, rfl, fun i hi => by omega⟩⟩
        · have xb := inv.2.1
          vc
          vc_split <;> vc
          all_goals first
            | omega
            | exact inv.hit (by omega) (bit_eq_one.1 (by omega)) (by omega)
            | exact inv.miss (fun h => by have := h.1; have := bit_pos h.2; omega) (by omega) (by omega) (by omega)
        · have okb : ok ≤ 1 := by omega
          vc
          refine ⟨by omega, s3, by omega, inv.1, by omega, p2, ?_⟩
          rcases p3 with ⟨e0, L, a, e⟩ | ⟨e0, e⟩
          · subst e0
            obtain ⟨a1, a2, a3, a4, a5, a6⟩ := inv.2.2 L a
            obtain ⟨f1, f2, f3⟩ := a.facts
            have ey : y = n - k := byContradiction fun c => by
              have := a4 y (Nat.le_refl _) (by omega); have := f2 y (by omega); omega
            have ek : ((List.range n).filter fun c => decide (c ∉ L)).length = k := by omega
            refine ⟨by omega, ?_⟩
            rw [auditOf, e, Nat.sub_self]
            refine ⟨by omega, List.pairwise_lt_range.filter _, ek, fun c hc => List.mem_range.1 (List.mem_filter.1 hc).1, ?_, ?_, ?_⟩
            · rw [← ek]; exact take_of_rd (by omega) fun i hi => a6 i (by omega)
            · rw [filter_back a.sub, ← a.len]; exact take_of_rd (by rw [a.len]; omega) fun i hi => a.get i (a.len ▸ hi)
            · refine List.map_congr_left fun j hj => List.map_congr_left fun m hm => ?_
              have hj := List.mem_range.1 hj; have hm := List.mem_range.1 hm
              have : 480 * k * j ≤ 480 * k * 39 := Nat.mul_le_mul_left _ (by omega)
              rw [show 1 * (pos + 1) - 1 = pos by omega, s4 _ (by omega) (by omega)]
          · subst e0
            refine ⟨by omega, ?_⟩
            rw [auditOf, e]
            exact Nat.zero_mul _
end Threshold.JPf
