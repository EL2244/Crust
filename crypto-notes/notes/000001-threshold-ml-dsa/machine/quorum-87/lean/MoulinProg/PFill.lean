import MoulinProg.PWordsB
/-! The packed deal: streams into rows, corrections into a list, shares from rows. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

variable {p : Nat} [FermatPrime p] (hp : Md p) {R : Par} {i : Place} {hd sx : Vec} (hh : Params R i hd) (hn : R.places.Nodup)
  (hl : R.places.length ≤ 128) (bs : Bnd sx 256) (ss : sx.size < 2 ^ 40)
include hp hh hn hl bs ss
theorem pfill_spec {o : Ops} (hO : Tied O o) {ks : Vec} {v n nd : Nat} {l : E2E.Lab} {out : Bool} {st : Place → Nat → Zp p} (hk : ks.size = 85672)
    (bk : Bnd ks 256) (h1 : n ≤ R.places.length) (h2 : nd ≤ 2 ^ 21) (h3 : v + 8 * (nd * n) ≤ sx.size)
    (hs : ∀ j ∈ R.places.take n, j ≠ i → Src o (rkAt ks j) (.strm l (if out then i else j) (if out then j else i) (decide (p = 8380417))) (st j)) :
    j_pfill.Does O [v, n, nd, labByte l, out.toNat, p] [sx, hd, ks] fun _ out => But (Ico v (v + 8 * (nd * n))) sx (out 0) ∧
      Wd 8 (out 0) v (nd * n) fun x => if R.places[x % n]! = i then 0 else st R.places[x % n]! (x / n) := by
  obtain ⟨F, hF⟩ : ∃ F : Nat → Nat → Zp p, F = fun k d => if R.places[k]! = i then 0 else st R.places[k]! d := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : Vec → Nat → Nat → Prop, I = fun a k m => But (Ico v (v + 8 * (nd * n))) sx a ∧
    Cells a v (fun x => (F (x % n) (x / n)).val) fun x => x < nd * n ∧ (x % n < k ∨ x % n = k ∧ x / n < m) := ⟨_, rfl⟩
  have up : ∀ {a k m k' m'}, I a k m → (∀ x y : Nat, x < n → y < nd → (x < k' ∨ x = k' ∧ y < m') → x < k ∨ x = k ∧ y < m) →
      I a k' m' := by
    subst hI
    refine fun h e => ⟨h.1, h.2.mono fun x hx => ⟨hx.1, e _ _ (Nat.mod_lt _ (Nat.pos_of_ne_zero fun z => ?_)) ?_ hx.2⟩⟩
    · have := hx.1; rw [z] at this; omega
    · exact Index.div_lt_of_lt_mul' (Nat.mul_comm nd n ▸ hx.1)
  have sh := hh.size
  have bh := hh.bnd
  have p10 := hh.par.2.2.2.2.2.2.2.2
  have p2 := hh.par.2.1
  have bo : out.toNat ≤ 1 := Bool.toNat_le out
  generalize eo : out.toNat = on at bo
  generalize el : labByte l = lab
  vc_start
  vc_for I sx k 0
  · subst hI; exact ⟨but_refl bs, fun x hx => by simp at hx⟩
  · vc_split
    · vc_step
      have ej := hj.trans (place_at hh (by omega))
      vc_for I sx k (512 * b)
      · exact inv
      · vc_split
        · vc_cut IsV a 512 fun t => F k (512 * b + t)
          · vc_split
            · vc
              refine ⟨by rw [size_zeros]; assumption, fun t _ => ?_⟩
              simp only [rd_zeros, hF, if_pos ((pos_eq hn hh.me (by omega)).2 (hc.trans p10)), val_zero]
            · have ne : R.places[k]! ≠ i := fun e => hc (((pos_eq hn hh.me (by omega)).1 e).trans p10.symm)
              have mem : R.places[k]! ∈ R.places.take n := by
                rw [← take_at (n := n) (by omega) h1, getElem!_pos _ k (by rw [List.length_take]; omega)]; exact List.getElem_mem _
              vc_call (strmN O hO hp l (if out then i else R.places[k]!) (if out then R.places[k]! else i) (st R.places[k]!))
              · vc
                refine h_j_strm.congr fun t _ => ?_
                rw [hF]; exact (if_neg ne).symm
              all_goals first
                | omega
                | exact el.symm
                | (rw [toList_slice, ej]; exact hs _ mem ne)
                | (cases out <;> subst eo <;> simp [ej, p2])
          vc_for I sx k (512 * b + t)
          · exact inv
          · have ht : t < 512 ∧ 512 * b + t < nd := by split at hi_t <;> omega
            have hx := cell_lt ht.2 (show k < n by omega)
            have hv := hcut.get ht.1
            have := md_lt hp (F k (512 * b + t))
            have bb : Bnd sx 256 := by subst hI; exact inv.1.bnd
            vc
            subst hI
            refine ⟨but_st8 inv.1 sz_sx' h_j_st8.2.1 (by omega) fun y a b => ⟨by omega, by omega⟩,
              inv.2.put sz_sx' (by omega) ?_ fun x hx => ?_⟩
            · rw [h_j_st8.2.2, hv, Index.divmod_mod _ (by omega), Index.divmod_div _ (by omega)]
            · have := Nat.div_add_mod x n
              by_cases c : x % n = k ∧ x / n = 512 * b + t
              · right; rw [← c.1, ← c.2, this]
              · left; exact ⟨hx.1, by omega⟩
          · vc
            exact up inv fun x _ _ _ h => by split <;> omega
        · vc
          exact up inv fun x _ _ _ h => by omega
      · vc
        exact up inv fun x _ _ _ h => by omega
    · vc
      exact up inv fun x _ _ _ h => by omega
  · vc
    subst hI
    refine ⟨inv.1, by rw [inv.1.size]; exact h3, fun x hx => ?_⟩
    have : 0 < n := Nat.pos_of_ne_zero fun z => by rw [z] at hx; omega
    have := Nat.mod_lt x this
    rw [inv.2 x ⟨hx, .inl (by omega)⟩, hF]
omit hp hh hn hl bs ss in
theorem range_pre {a b : Nat} (h : a ≤ b) : List.range a <+: List.range b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.range_add]; exact List.prefix_append ..
omit hp hh hn hl bs ss in
theorem flat_range {α : Type} [Inhabited α] {β : Type} (l : List α) (g : α → List β) : l.flatMap g = (List.range l.length).flatMap fun k => g l[k]! := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons, List.flatMap_map, ih]; rfl
omit hh in
theorem pcorr_spec {v f n dg wd cnt : Nat} {st : Place → Place → Nat → Zp p} {g : Nat → Zp p} (hi : i ∈ R.places) (h1 : n ≤ R.places.length)
    (h2 : dg + 2 ≤ n) (h3 : Index.cdiv cnt wd ≤ 2 ^ 21) (hv : Wd 8 sx v (Index.cdiv cnt wd * n) g)
    (hg : ∀ d k, d < Index.cdiv cnt wd → k < n → R.places[k]! ∈ corrSet (R.places.take n) (openSet (R.places.take n) dg d) i →
      g (n * d + k) = dcorr (R.places.take n) dg st i d R.places[k]!)
    (h4 : v + 8 * (Index.cdiv cnt wd * n) ≤ f) (h5 : f + 8 * (Index.cdiv cnt wd * (n - dg - 1)) ≤ sx.size) :
    j_pcorr.Does O [v, f, n, dg, Index.cdiv cnt wd, R.places.idxOf i] [sx] fun r out =>
      r = (corrs (ptZ p) (R.places.take n) dg wd cnt st i).length ∧ But (Ico f (f + 8 * r)) sx (out 0) ∧
      Wd 8 (out 0) f r ((corrs (ptZ p) (R.places.take n) dg wd cnt st i).getD · 0) := by
  have len : (R.places.take n).length = n := by rw [List.length_take]; omega
  have nG : (R.places.take n).Nodup := hn.sublist (List.take_sublist ..)
  have tot := corrs_le (p := p) (wd := wd) (cnt := cnt) (i := i) nG (show dg + 2 ≤ _ by omega) st
  rw [len] at tot
  obtain ⟨row, hrow⟩ : ∃ row : Nat → Nat → List (Zp p), row = fun k d => ((List.range d).filter fun ι =>
    R.places[k]! ∈ corrSet (R.places.take n) (openSet (R.places.take n) dg ι) i).map fun ι => dcorr (R.places.take n) dg st i ι R.places[k]! := ⟨_, rfl⟩
  generalize end' : Index.cdiv cnt wd = nd at *
  have all : corrs (ptZ p) (R.places.take n) dg wd cnt st i = (List.range n).flatMap (row · nd) := by
    rw [corrs, flat_range, len, end', hrow, List.flatMap_def, List.flatMap_def]
    congr 1
    exact List.map_congr_left fun k hk => by rw [take_at (List.mem_range.1 hk) h1]; rfl
  obtain ⟨L, hL⟩ : ∃ L : Nat → Nat → List (Zp p), L = fun k d => (List.range k).flatMap (row · nd) ++ row k d := ⟨_, rfl⟩
  have fit : ∀ k d, k < n → d ≤ nd → (L k d).length ≤ nd * (n - dg - 1) := fun k d hk hd => by
    refine Nat.le_trans (List.IsPrefix.length_le ?_) tot
    rw [all, hL]
    refine List.IsPrefix.trans (l₂ := (List.range (k + 1)).flatMap (row · nd)) ?_ ?_
    · rw [flatMap_range_succ, hrow]
      exact (List.prefix_append_right_inj _).2 (((range_pre hd).filter _).map _)
    · obtain ⟨r, e⟩ := range_pre (show k + 1 ≤ n from hk)
      rw [← e, List.flatMap_append]; exact List.prefix_append ..
  have nxt : ∀ k d, L k (d + 1) = L k d ++ if R.places[k]! ∈ corrSet (R.places.take n) (openSet (R.places.take n) dg d) i
      then [dcorr (R.places.take n) dg st i d R.places[k]!] else [] := fun k d => by
    simp only [hL, hrow, List.range_succ, List.filter_append, List.map_append, List.append_assoc, List.filter_cons, List.filter_nil,
      decide_eq_true_eq]
    split <;> rfl
  have mc : ∀ k d, k < n → (R.places[k]! ∈ corrSet (R.places.take n) (openSet (R.places.take n) dg d) i ↔
      k ∈ Index.corrected n (n - dg - 1) (d % n) (R.places.idxOf i)) := fun k d hk => by
    have := mem_corr (dg := dg) (d := d) (k := k) (i := i) nG (by omega) (side_pos (l := R.places) (i := i) n)
    rwa [len, take_at hk h1] at this
  generalize R.places.idxOf i = me at *
  vc_start
  vc
  vc_for c = (L j 0).length ∧ But (Ico f (f + 8 * c)) sx₀ sx ∧ Wd 8 sx f c ((L j 0).getD · 0)
  · refine ⟨by simp [hL, hrow], but_refl bs, by omega, fun x hx => by omega⟩
  · vc
    have B0 := inv.2.1
    vc_for t = d % n ∧ c = (L j d).length ∧ But (Ico f (f + 8 * c)) sx_0 sx ∧ Wd 8 sx f c ((L j d).getD · 0)
    · exact ⟨by simp, inv⟩
    · obtain ⟨i1, i2, i3, i4⟩ := inv
      have ht : t < n := i1 ▸ Nat.mod_lt _ (by omega)
      have hx := cell_lt hi_d hi_j
      have bb := i3.bnd
      have f1 := fit j (d + 1) hi_j hi_d
      have e1 := nxt j d
      vc
      vc_cut c = (L j (d + 1)).length ∧ But (Ico f (f + 8 * c)) sx_0 sx ∧ Wd 8 sx f c ((L j (d + 1)).getD · 0)
      · vc_split
        · have m : R.places[j]! ∈ corrSet (R.places.take n) (openSet (R.places.take n) dg d) i :=
            (mc j d hi_j).2 (i1 ▸ bit_eq_one.1 (by omega))
          rw [if_pos m] at e1
          have l1 : (L j (d + 1)).length = c + 1 := by rw [e1, List.length_append, ← i2]; rfl
          vc_step 2
          have hb := but_splice (o := f + 8 * c) bb h_j_st8.2.1 (by omega)
          rw [sz_sx'] at hb
          suffices z : c + 1 = (L j (d + 1)).length ∧ But (Ico f (f + 8 * (c + 1))) sx_0 (splice sx (f + 8 * c) sx') ∧
            Wd 8 (splice sx (f + 8 * c) sx') f (c + 1) ((L j (d + 1)).getD · 0) by vc; rw [hc]; exact z
          refine ⟨by omega, but_trans i3 hb fun x hx => by unfold Ico at *; omega, ?_⟩
          refine wd_push (i4.congr fun x hx => ?_) hb (by omega) ?_
          · rw [e1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
          · rw [le_put sz_sx' (by omega), h_j_st8.2.2, h_load64.1, le_slice_zero (Nat.le_refl _),
              wd_get (wd_but hv i3 fun x a b => by unfold Ico; omega) hx, hg d j hi_d hi_j m, e1, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by omega), i2, Nat.sub_self]; rfl
        · have m : R.places[j]! ∉ corrSet (R.places.take n) (openSet (R.places.take n) dg d) i := fun m => by
            have := (mc j d hi_j).1 m
            rw [← i1] at this
            have := bit_pos this
            omega
          rw [if_neg m, List.append_nil] at e1
          vc
          rw [e1]; exact ⟨i2, i3, i4⟩
      vc
      exact ⟨by rw [← succ_mod (by omega), ← i1]; assumption, hcut⟩
    · vc
      have : L (j + 1) 0 = L j nd := by simp only [hL, flatMap_range_succ]; simp [hrow]
      rw [this]; exact inv.2
  · vc
    have : L n 0 = corrs (ptZ p) (R.places.take n) dg wd cnt st i := by rw [all]; simp only [hL]; simp [hrow]
    rw [← this]; exact inv
theorem pext_spec {v ow a wd cnt base gap ws : Nat} {g own old : Nat → Zp p} (hw : ws = 8 ∨ ws = 4 ∧ p = 8380417) (h0 : 0 < wd) (h1 : wd ≤ 128)
    (h2 : cnt < 2 ^ 24) (h3 : base ≤ cnt) (h4 : ∀ j ∈ R.places, j.val < 128) (hv : Wd 8 sx v (Index.cdiv cnt wd * R.places.length) g)
    (ho : Wd 8 sx ow (Index.cdiv cnt wd) own) (ha : Wd ws sx a (cnt + gap) old) (h5 : a + ws * (cnt + gap) ≤ ow) (h6 : a + ws * (cnt + gap) ≤ v) :
    j_pext.Does O [v, ow, a, R.places.length, wd, Index.cdiv cnt wd, cnt, base, gap, ws, p] [sx, hd] fun _ out =>
      But (Ico a (a + ws * (cnt + gap))) sx (out 0) ∧ ∃ new : Nat → Zp p, Wd ws (out 0) a (cnt + gap) new ∧
        (∀ x, base ≤ x → x < base + gap → new x = old x) ∧ ∀ n, n < cnt → new (spot base gap n) =
          lsum (List.range R.places.length) fun k => ptZ p R.places[k]! ^ (n % wd) *
            if R.places[k]! = i then own (n / wd) else g (R.places.length * (n / wd) + k) := by
  obtain ⟨val, hval⟩ : ∃ val : Nat → Zp p, val = fun n => lsum (List.range R.places.length) fun k => ptZ p R.places[k]! ^ (n % wd) *
    if R.places[k]! = i then own (n / wd) else g (R.places.length * (n / wd) + k) := ⟨_, rfl⟩
  obtain ⟨cur, hcur⟩ : ∃ cur : Nat → Nat → Zp p, cur = fun N x => if x < base ∧ x < N then val x
    else if base + gap ≤ x ∧ x - gap < N then val (x - gap) else old x := ⟨_, rfl⟩
  have sh := hh.size
  have bh := hh.bnd
  have p10 := hh.par.2.2.2.2.2.2.2.2
  have pm : R.places.idxOf i < R.places.length := List.idxOf_lt_length_of_mem hh.me
  have pp := md_pos hp
  have nd1 : Index.cdiv cnt wd ≤ cnt := Index.cdiv_le_of_le_mul h0 (Nat.le_mul_of_pos_left _ h0)
  have cov := Index.le_mul_cdiv cnt h0
  have so := ho.1
  have sv := hv.1
  have hg : gap < 2 ^ 40 := by have := ha.1; rcases hw with e | ⟨e, _⟩ <;> subst e <;> omega
  have pa : ∀ k, k < R.places.length → rd hd (16 + k) % 128 + 1 = (ptZ p R.places[k]!).val := fun k hk => by rw [place_at hh hk, pt_val hp]
  have pe := fun k hk => pos_eq hn hh.me (k := k) hk
  generalize Index.cdiv cnt wd = nd at *
  generalize R.places.length = m at *
  vc_start
  vc_for ∀ h j, h < wd → j < k → rd w (128 * h + j) = (sc p * ptZ p R.places[j]! ^ h).val
  · intro h j _ c; omega
  · vc_call (powersN O hp (ptZ p R.places[k]!))
    · rw [size_slice (by omega)] at h_j_powers
      vc_for (∀ h j, h < wd → j < k → rd w (128 * h + j) = (sc p * ptZ p R.places[j]! ^ h).val) ∧
        ∀ h', h' < h → rd w (128 * h' + k) = (sc p * ptZ p R.places[k]! ^ h').val
      · exact ⟨inv, fun _ c => by omega⟩
      · vc
        refine ⟨fun h' j a b => by rw [rd_wr_ne (by omega)]; exact inv.1 h' j a b, fun h' c => ?_⟩
        by_cases q : h' = h
        · subst q
          rw [rd_wr_same (by omega)]
          first
            | exact h_j_powers.get hi_h
            | (rw [rd_splice_in (by omega) (by omega) (by omega)]; exact h_j_powers.get hi_h)
        · rw [rd_wr_ne (by omega)]; exact inv.2 h' (by omega)
      · vc
        intro h j a b
        by_cases q : j = k
        · subst q; exact inv.2 h a
        · exact inv.1 h j a (by omega)
    · exact pa k hi_k
  have W := inv
  vc_for But (Ico a (a + ws * (cnt + gap))) sx₀ sx ∧ Wd ws sx a (cnt + gap) (cur (wd * d)) ∧ Bnd row p
  · exact ⟨but_refl bs, ha.congr fun x _ => by simp [hcur], Bnd.zeros (by omega)⟩
  · obtain ⟨i1, i2, i3⟩ := inv
    have hx := row_le (n := m) hi_d
    have bb := i1.bnd
    have wb : wd * d + wd ≤ wd * nd := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi_d
    have wn : wd * nd ≤ 128 * 2 ^ 24 := Nat.mul_le_mul h1 (by omega)
    vc_call (fun a s ha e => ldN O hp g m v (nd * m) (m * d) sx a s ha (wd_but hv i1 fun x a b => by unfold Ico; omega) bb hx e (by omega))
    · vc
      have eo : load64_r = (own d).val := by
        rw [h_load64.1, le_slice_zero (Nat.le_refl _), wd_get (wd_but ho i1 fun x a b => by unfold Ico; omega) hi_d]
      have br : Bnd (wr (splice row 0 row') (rd hd 10) load64_r) p := (i3.splice h_j_ld.bnd).wr (eo ▸ val_lt _)
      have er : ∀ k, k < m → rd (wr (splice row 0 row') (rd hd 10) load64_r) k =
          (if R.places[k]! = i then own d else g (m * d + k)).val := fun k hk => by
        by_cases q : R.places[k]! = i
        · rw [if_pos q, (pe k hk).1 q, ← p10, rd_wr_same (by simp; omega), eo]
        · rw [if_neg q, rd_wr_ne (fun e => q ((pe k hk).2 (e.trans p10))), rd_splice_in (by omega) (by omega) (by omega)]
          exact h_j_ld.get hk
      have sr : (wr (splice row 0 row') (rd hd 10) load64_r).size = 128 := by simpa using sz_row
      generalize wr (splice row 0 row') (rd hd 10) load64_r = rw at *
      vc_for But (Ico a (a + ws * (cnt + gap))) sx_0 sx ∧ Wd ws sx a (cnt + gap) (cur (wd * d + h))
      · exact ⟨i1, i2⟩
      · obtain ⟨j1, j2⟩ := inv
        have bb := j1.bnd
        vc_step
        vc_split
        · have sp : spot base gap n < cnt + gap := by unfold spot; split <;> omega
          have s1 : ws * spot base gap n + ws ≤ ws * (cnt + gap) := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ sp
          have s2 := j2.1
          unfold spot at s1
          vc_call (dotN O hp m (fun k => ptZ p R.places[k]! ^ h) fun k => if R.places[k]! = i then own d else g (m * d + k))
          · have ev : j_dot1_r = (val n).val := by
              rw [h_j_dot1, hval, hn]
              simp only [Index.divmod_mod _ hi_h, Index.divmod_div _ hi_h]
            have := md_lt hp (val n)
            have lq : ws = 4 ∧ j_dot1_r < 2 ^ 32 ∨ ws = 8 ∧ j_dot1_r < 2 ^ 64 := by
              have := val_lt (val n); rcases hw with e | ⟨e, e'⟩
              · right; omega
              · left; omega
            vc
            refine ⟨but_trans j1 h_j_pst.1 fun x hx => by unfold Ico at *; omega, ?_⟩
            refine (wd_put (k := spot base gap n) j2 sp h_j_pst.1 (h_j_pst.2.trans ev)).congr fun x hx => ?_
            simp only [hcur, spot, ← hn]
            by_cases q : n < base
            · rw [if_pos q]
              by_cases q' : x = n
              · rw [if_pos q', q', if_pos (by omega)]
              · rw [if_neg q']; congr 1; exact propext (by omega); congr 1; exact propext (by omega)
            · rw [if_neg q]
              by_cases q' : x = n + gap
              · rw [if_pos q', q', if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel]
              · rw [if_neg q']; congr 1; exact propext (by omega); congr 1; exact propext (by omega)
          all_goals first
            | omega
            | exact br
            | exact er
            | exact ⟨size_slice (by omega), fun k hk => by rw [rd_slice_lt hk]; exact W h k hi_h hk⟩
        · vc
          refine ⟨j1, j2.congr fun x hx => ?_⟩
          simp only [hcur]
          congr 1; exact propext (by omega); congr 1; exact propext (by omega)
      · vc
        exact ⟨inv.1, by rw [Nat.mul_succ]; exact inv.2, br⟩
    all_goals first | omega | rfl
  · vc
    refine ⟨inv.1, _, inv.2.1, fun x a b => ?_, fun n hn => ?_⟩
    · simp only [hcur]; rw [if_neg (by omega), if_neg (by omega)]
    · simp only [hcur, spot]
      split
      · rw [if_pos (by omega), hval]
      · rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel, hval]
end Threshold.JPf.Pk
