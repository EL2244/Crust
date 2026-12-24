import MoulinProg.KDealB
/-! Contract: the shares of one deal. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem kIn_sum {F : Type} [Lean.Grind.Field F] {ι : Type} [Inhabited ι] (L : List ι) (f : ι → F) :
    lsum (List.range L.length) (fun e => f L[e]!) = lsum L f := by
  have : (List.range L.length).map (L[·]!) = L := List.ext_getElem (by simp) fun n h1 h2 => by simp [h2]
  rw [← lsum_map (List.range L.length) (L[·]!) f, this]
theorem kIn_put {a b : Vec} {w o k0 k : Nat} (hb : b.size = w) (ho : o = w * k0) (ha : o + w ≤ a.size) :
    Num.le (splice a o b).toList (w * k) w = if k = k0 then Num.le b.toList 0 w else Num.le a.toList (w * k) w := by
  split
  · rename_i e; subst e
    exact le_same fun j hj => by rw [getD_toList, getD_toList, ← ho, rd_splice_add (by omega) (by omega), Nat.zero_add]
  · rename_i e
    refine le_same fun j hj => ?_
    rw [getD_toList, getD_toList, rd_splice_out]
    rcases Nat.lt_or_gt_of_ne e with e | e
    · have := Nat.mul_le_mul_left w (show k + 1 ≤ k0 from e); rw [Nat.mul_succ] at this; omega
    · have := Nat.mul_le_mul_left w (show k0 + 1 ≤ k from e); rw [Nat.mul_succ] at this; omega
theorem kIn_four {b : Vec} {x : Nat} (h : b.toList = tab 4 fun i => x / 256 ^ i % 256) (hx : x < 2 ^ 32) : Num.le b.toList 0 4 = x ∧ Bnd b 256 := by
  refine ⟨?_, Pf.bnd_of_bytes h fun y hy => ?_⟩
  · rw [le_four, rd_of_toList h, rd_of_toList h, rd_of_toList h, rd_of_toList h]
    simp [tab]; omega
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hy; exact Nat.mod_lt _ (by decide)
variable {p : Nat} [FermatPrime p]
theorem kIn_strm {o : Ops} (hO : Tied O o) (hp : Md p) {l : E2E.Lab} {x y j : Place} {st : Nat → Zp p} {ks : Vec} {b : Nat}
    (h : Src o (rkAt ks j) (.strm l x y (decide (p = 8380417))) st) (hb : b < 8192) (a : Vec) (L X Y J : Nat) (ha : a.size = 512)
    (hk : ks.size = 75048) (hL : L = labByte l) (hX : X = x.val) (hY : Y = y.val) (hJ : J = j.val) :
    j_strm.Does O [L, X, Y, p, b] [a, slice ks (17704 + 64 * J) 64] fun _ out => IsV (out 0) 512 fun t => st (512 * b + t) := by
  subst hL hX hY hJ
  exact strm_spec O hO hp ha (size_slice (by have := j.isLt; omega)) (by rw [toList_slice]; exact h) hb
/-- What dealer j gives to place i in dealing n. -/
noncomputable def kInVal (R : Par) (st : E2E.Lab → Place → Place → Nat → Zp p) (kept : Bool) (del : Place → List (Zp p)) (i j : Place) (n : Nat) : Zp p :=
  if i = j then R.dpoly (ptZ p) st kept n j (ptZ p j) else if i ∈ R.seeded kept j then st (.point kept) j i n
  else (del j).getD n 0 - st (.deal kept) j i n
theorem kIn_row {V B : Vec} {e l : Nat} {F : Nat → Nat → Zp p} (inv : Bnd V p ∧ ∀ u, u < e → ∀ t, t < l → rd V (512 * u + t) = (F u t).val)
    (hB : Bnd B p) (hl : l ≤ B.size) (hs : B.size ≤ 512) (hV : 512 * e + 512 ≤ V.size) (h : ∀ t, t < l → rd B t = (F e t).val) :
    Bnd (splice V (512 * e) B) p ∧ ∀ u, u < e + 1 → ∀ t, t < l → rd (splice V (512 * e) B) (512 * u + t) = (F u t).val := by
  refine ⟨inv.1.splice hB, fun u hu t ht => ?_⟩
  by_cases c : u = e
  · subst c; rw [rd_splice_add (by omega) (by omega)]; exact h t ht
  · rw [rd_splice_out (by omega)]; exact inv.2 u (by omega) t ht
section
variable {R : Par} {i : Place} {hd : Vec} (up : ¬ R.pk) (ok : R.Ok) (hh : Params R i hd) (hp : Md p) {o : Ops} (hO : Tied O o) {ks g : Vec}
  {kept : Bool} {st : E2E.Lab → Place → Place → Nat → Zp p} (hk : ks.size = 75048) (bk : Bnd ks 256) (hl : Lanes o R i ks st) (hg : IsGeo R kept g)
include up ok hh hp hO hk bk hl hg
theorem kIn_rows {inp ix : Vec} {skip nd : Nat} {del : Place → List (Zp p)} (hi : i ∈ R.recv kept) (bi : Bnd inp 256) (si : inp.size < 2 ^ 40)
    (hx : ix.size = 1288) (hP : ∀ j, R.Sends kept j i → (del j).length = nd ∧ Has inp (rd ix (264 + 256 * kept.toNat + j.val) + skip) (encZ (del j)))
    (V v : Vec) (l b : Nat) (sV : V.size = 65536) (bV : Bnd V p) (sv : v.size = 512) (bv : Bnd v p) (l1 : l ≤ 512) (l2 : 512 * b + l ≤ nd)
    (hb : b < 2304) (hv : i ∈ R.D → ∀ t, t < 512 → rd v t = (R.dpoly (ptZ p) st kept (512 * b + t) i (ptZ p i)).val) :
    j_dealRows.Does O [kept.toNat, skip, l, p, b] [V, v, inp, ix, hd, ks, g] fun _ out => Bnd (out 0) p ∧
      ∀ e, e < R.D.length → ∀ t, t < l → rd (out 0) (512 * e + t) = (kInVal R st kept del i R.places[e]! (512 * b + t)).val := by
  obtain ⟨kb, hkb⟩ : ∃ kb, kb = kept := ⟨_, rfl⟩
  subst hkb
  have G := geo up ok; have n := G.num kb; have ln := G.len; have dl := G.D_le
  obtain ⟨g7, g0, -, g2, g3, g4, -⟩ := hg.get
  have sz := hh.size; have bh := hh.bnd; have e2 := hh.par.2.1
  obtain ⟨p1, p2⟩ := hh.pos
  have kq : kb.toNat = labByte (.point kb) ∧ 2 + kb.toNat = labByte (.deal kb) ∧ kb.toNat ≤ 1 := by cases kb <;> decide
  obtain ⟨kb1, kb2, kb3⟩ := kq
  have l3 : ∀ l ∈ [E2E.Lab.point kb, .deal kb], l ∈ laneLabels := by cases kb <;> simp [laneLabels]
  vc_start
  vc_for Bnd V p ∧ ∀ u, u < min e R.D.length → ∀ t, t < l → rd V (512 * u + t) = (kInVal R st kb del i R.places[u]! (512 * b + t)).val
  · exact ⟨bV, fun u hu => by omega⟩
  · vc_split
    · have c0 : e < R.D.length := by omega
      rw [show min e R.D.length = e by omega] at inv
      have ej := hh.kat (k := e) (by omega)
      have mD := (G.mem_D (k := e) (by omega)).2 c0
      vc_step 1
      vc_split
      · have ei : R.places[e]! = i := by rw [← p2]; congr 1
        vc
        rw [show min (e + 1) R.D.length = e + 1 by omega]
        refine kIn_row inv bv (by omega) (by omega) (by omega) fun t ht => ?_
        rw [hv (ei ▸ mD) t (by omega), ei, kInVal, if_pos rfl]
      · have ne : R.places[e]! ≠ i := fun x => by rw [← p2, G.inj (by omega) p1] at x; omega
        have pa := G.partner up (i := i) (j := R.places[e]!) (by rw [Geo.at_eq (by omega)]; exact List.getElem_mem _) ne (.inr mD)
        have ms := G.mem_seeded (kept := kb) c0 p1
        rw [p2, ← g2, ← g3, ← g4] at ms
        vc_step 1
        rw [← kBit_congr ms] at h_j_seeded
        vc_split
        · have sd : i ∈ R.seeded kb R.places[e]! := bit_eq_one.1 (by omega)
          vc_call kIn_strm O hO hp (hl _ pa (.point kb) (l3 _ (by simp))).2 (b := b) (by omega)
          vc
          rw [show min (e + 1) R.D.length = e + 1 by omega]
          refine kIn_row inv h_j_strm.bnd (by have := h_j_strm.size; omega) (by have := h_j_strm.size; omega) (by omega) fun t ht => ?_
          rw [h_j_strm.get (by omega), kInVal, if_neg (Ne.symm ne), if_pos sd]
        · have sd : i ∉ R.seeded kb R.places[e]! := fun x => by rw [bit_pos x] at h_j_seeded; omega
          obtain ⟨d1, d2⟩ := hP _ ⟨mD, hi, Ne.symm ne, sd⟩
          have ch := d2.chunk (k := 512 * b) (m := l) (by omega) (by omega)
          rw [← ej, ← hj] at ch
          vc_call kIn_strm O hO hp (hl _ pa (.deal kb) (l3 _ (by simp))).2 (b := b) (by omega)
          vc_step 1
          obtain ⟨rfl, -⟩ := h_j_bytes
          vc_step 1
          obtain ⟨rfl, -⟩ := h_j_bytes
          vc_call fun x h1 h2 => unpack_spec O hp (a := x) (n := l) (l := (del R.places[e]!).drop (512 * b)) h1 h2 (by rw [List.length_drop]; omega) ch.2 (by omega)
          vc_call vsub_spec O hp h_j_unpack (h_j_strm.slice (o := 0) (m := l) (by omega))
          vc
          rw [show min (e + 1) R.D.length = e + 1 by omega]
          try rw [splice_splice_same (by omega)]
          refine kIn_row inv h_j_vsub.bnd (by have := h_j_vsub.size; omega) (by have := h_j_vsub.size; omega) (by omega) fun t ht => ?_
          rw [h_j_vsub.get ht, kInVal, if_neg (Ne.symm ne), if_neg sd, Nat.zero_add]
          simp [List.getD_eq_getElem?_getD]
    · vc
      rwa [show min (e + 1) R.D.length = min e R.D.length by omega]
  · vc
    exact ⟨inv.1, fun e he => inv.2 e (by omega)⟩
theorem dealIn_spec {a inp ix : Vec} {skip cnt w : Nat} {del : Place → List (Zp p)} (hi : i ∈ R.recv kept) (hw : w = 8 ∨ (w = 4 ∧ p = 8380417))
    (ha : a.size = w * cnt) (ba : Bnd a 256) (hn : ndeal cnt R.wd ≤ 512 * 2304) (hc : cnt < 2 ^ 30) (bi : Bnd inp 256) (si : inp.size < 2 ^ 40)
    (hx : ix.size = 1288) (h : ∀ j, R.Sends kept j i → (del j).length = ndeal cnt R.wd ∧
      Has inp (rd ix (264 + 256 * kept.toNat + j.val) + skip) (encZ (del j))) :
    j_dealIn.Does O [kept.toNat, skip, cnt, w, p] [a, inp, ix, hd, ks, g] fun _ out => (out 0).size = a.size ∧ Bnd (out 0) 256 ∧
      Wd w (out 0) 0 cnt (R.share (ptZ p) st kept del i) := by
  obtain ⟨kb, hkb⟩ : ∃ kb, kb = kept := ⟨_, rfl⟩
  subst hkb
  have rows := kIn_rows O up ok hh hp hO hk bk hl hg hi bi si hx h
  have N1 := hn; have C1 := hc; have W1 := hw; have A1 := ha
  clear h hn hc hw ha
  have G := geo up ok; have gn := G.num kb; have ln := G.len; have dl := G.D_le
  obtain ⟨g7, g0, g1, g2, g3, g4, g5, g6⟩ := hg.get
  have bg : Bnd g 257 := Bnd.of_lt (by decide) fun k hk => by
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases this with e | e | e | e | e | e | e <;> subst e <;> omega
  have sz := hh.size; have bh := hh.bnd; have e2 := hh.par.2.1
  have iD := (places_small up ok hh).2.2.2.2.2.2.1
  have pp : 2 ≤ p ∧ p < 2 ^ 44 := by rcases hp with e | e <;> omega
  have w2 : 2 ≤ rd g 1 := by omega
  have ptv : rd hd 2 % 2 ^ 7 + 1 = (ptZ p i).val := by rw [e2]; exact pt_val hp i
  vc_start
  vc_step 2
  have en : n = R.deg kb + 1 := by omega
  have ed : nd = ndeal cnt R.wd := by rw [hnd, g1]; rfl
  vc_cut i ∈ R.D → IsV (slice z 0 n) (R.seeded kb i).length fun k => sc p * lag (ptZ p) (R.seeded kb i) (R.seeded kb i)[k]! (ptZ p i)
  · vc_split
    · have mi := iD.2 (by omega)
      vc_call fun x h1 => seedpts_spec O up ok hh hp hg (x := x) mi h1
      obtain ⟨s1, s2, s3⟩ := h_j_seedpts
      vc_call (fun (y : Nat) (x : Vec) (e : y = (ptZ p i).val) (h1 : x.size = (R.seeded kb i).length) =>
        (e ▸ lag_spec O hp s1 s2 h1 (by omega) : j_lag.Does O [y, p] [x, _] fun _ out =>
          IsV (out 0) (R.seeded kb i).length fun k => sc p * lag (ptZ p) (R.seeded kb i) (R.seeded kb i)[k]! (ptZ p i)))
      vc
      intro _
      rw [slice_splice_same (by omega) (by rw [size_zeros]; omega)]
      exact h_j_lag
    · vc
      exact fun x => absurd (iD.1 x) (by omega)
  have Z := hcut
  vc_call fun x h1 => points_spec O hp (x := x) (o := 0) hh h1 (by omega)
  have X : IsV x' R.D.length fun k => ptZ p R.D[k]! := by
    have e : (R.places.drop 0).take (slice x 0 (rd g 0)).size = R.D := by rw [size_slice (by omega), g0, List.drop_zero, ← G.D]
    exact e ▸ h_j_points
  vc_call vup_spec O hp X
  have X2 := h_j_vup
  vc_for Bnd a 256 ∧ Bnd V p ∧ Bnd v p ∧ ∀ k, k < cnt → k / rd g 1 < 512 * b → Num.le a.toList (w * k) w = (R.share (ptZ p) st kb del i k).val
  · exact ⟨ba, Bnd.zeros (by omega), Bnd.zeros (by omega), fun k _ h => absurd h (Nat.not_lt_zero _)⟩
  · vc_split
    · vc_step 1
      have m1 : l ≤ 512 ∧ 512 * b + l ≤ nd ∧ (l = 512 ∨ 512 * b + l = nd) := by rw [hl]; split <;> omega
      obtain ⟨i1, i2, i3, i4⟩ := inv
      vc_cut Bnd V p ∧ Bnd v p ∧ (i ∈ R.D → ∀ t, t < 512 → rd v t = (R.dpoly (ptZ p) st kb (512 * b + t) i (ptZ p i)).val)
      · vc_split
        · have mi := iD.2 (by omega)
          have s3 := (G.seeded_facts kb mi).2.2.1
          vc_call fun x h1 h2 => seedrows_spec O up ok hh hp hO hk bk hl_0 hg (V := x) (b := b) mi h1 h2 (by omega)
          obtain ⟨r1, r2, r3⟩ := h_j_seedrows
          have bW := i2.splice (o := 0) r2
          vc_call fun (r A : Vec) (h1 : r.size = 512) (h2 : A.size = 512 * n) (h3 : Bnd A p) =>
            comb_spec O hp (r := r) (Z mi) (IsV.of_bnd h2 h3) h1 (by omega) (by omega) (by omega)
          · vc
            refine ⟨bW, h_j_comb.bnd, fun _ t ht => ?_⟩
            rw [h_j_comb.get ht, Par.dpoly, ← lsum_lag]
            refine congrArg _ (lsum_congr fun k hk => ?_)
            have hk := List.mem_range.1 hk
            try dsimp only
            rw [rd_slice_lt (by omega), Nat.zero_add]
            first | rw [r3 k (by omega) t ht, nat_val] | rw [rd_splice_in (by omega) (by omega) (by omega), Nat.sub_zero, r3 k (by omega) t ht, nat_val]
          all_goals first | exact bW.slice | exact r2.slice | exact i2.slice
        · vc
          exact ⟨i2, i3, fun x => absurd (iD.1 x) (by omega)⟩
      vc_call fun V v h1 h2 h3 h4 h5 => rows V v l b h1 h2 h3 h4 m1.1 (by omega) (by omega) h5
      · obtain ⟨r1, r2⟩ := h_j_dealRows
        vc_for ∀ u, u < e → rd y u = (sc p : Zp p).val
        · exact fun u hu => by omega
        · vc_call j_up.spec O 1 hp (by omega)
          vc
          intro u hu
          rw [rd_wr]; split
          · exact (val_nat h_j_up.1).symm.trans (congrArg _ (h_j_up.2.trans (by
              rw [nat_cast, Lean.Grind.Semiring.natCast_one, Lean.Grind.Semiring.mul_one])))
          · exact inv u (by omega)
        vc_for Bnd a 256 ∧ Bnd v p ∧ IsV (slice y 0 (rd g 0)) R.D.length (fun k => sc p * ptZ p R.D[k]! ^ h) ∧
          ∀ k, k < cnt → k / rd g 1 < 512 * b ∨ (k / rd g 1 < 512 * b + l ∧ k % rd g 1 < h) →
            Num.le a.toList (w * k) w = (R.share (ptZ p) st kb del i k).val
        · refine ⟨i1, hcut.2.1, ⟨by rw [size_slice (by omega), g0], fun k hk => ?_⟩, fun k hk e => i4 k hk (by omega)⟩
          rw [rd_slice_lt (by omega), Nat.zero_add, inv k (by omega)]
          show (sc p : Zp p).val = (sc p * ptZ p R.D[k]! ^ 0).val
          rw [Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.mul_one]
        · obtain ⟨j1, j2, j3, j4⟩ := inv
          vc_call fun (r A : Vec) (h1 : r.size = 512) (h2 : A.size = 512 * rd g 0) (h3 : Bnd A p) =>
            comb_spec O hp (r := r) j3 (IsV.of_bnd h2 h3) h1 (by omega) (by omega) (by omega)
          have val : ∀ t, t < l → rd v t = (R.share (ptZ p) st kb del i (rd g 1 * (512 * b + t) + h)).val := fun t ht => by
            rw [h_j_comb.get (by omega), Par.share, ← g1, Nat.mul_add_mod, Nat.mod_eq_of_lt hi_h, Nat.mul_add_div (by omega),
              Nat.div_eq_of_lt hi_h, Nat.add_zero, ← kIn_sum R.D]
            refine congrArg _ (lsum_congr fun e he => ?_)
            have he := List.mem_range.1 he
            rw [rd_slice_lt (by omega), Nat.zero_add, r2 e he t ht, nat_val, ← G.D_at he]; rfl
          have bv := h_j_comb.bnd
          vc_for Bnd a 256 ∧ ∀ k, k < cnt → k / rd g 1 < 512 * b ∨ (k / rd g 1 < 512 * b + l ∧ k % rd g 1 < h) ∨
            (k / rd g 1 < 512 * b + t ∧ k % rd g 1 = h) → Num.le a.toList (w * k) w = (R.share (ptZ p) st kb del i k).val
          · exact ⟨j1, fun k hk e => j4 k hk (by omega)⟩
          · have mm := Nat.mul_le_mul (show rd g 1 ≤ 256 by omega) (show 512 * b + t ≤ 2 ^ 21 by omega)
            vc_step 1
            have one : ∀ u, u / rd g 1 = 512 * b + t → u % rd g 1 = h → u = k := fun u a1 a2 => by
              rw [hk, ← a1, ← a2, Nat.div_add_mod]
            have vt := val t hi_t
            rw [← hk] at vt
            have bt := bv t
            vc_split
            · have wk := Nat.mul_le_mul_left w (show k + 1 ≤ cnt by omega)
              rw [Nat.mul_succ] at wk
              vc_split
              · have e8 : w * k = 8 * k := by rw [show w = 8 by omega]
                vc
                refine ⟨inv.1.splice h_j_st8.2.1, fun u hu e => ?_⟩
                rw [kIn_put (w := w) (k0 := k) (by omega) (by omega) (by omega)]
                split
                · rename_i c; rw [c, ← vt, ← h_j_st8.2.2]; congr 1 <;> omega
                · rename_i c; exact inv.2 u hu (by by_cases q : u / rd g 1 = 512 * b + t ∧ u % rd g 1 = h; exact absurd (one u q.1 q.2) c; omega)
              · have e4 : w * k = 4 * k := by rw [show w = 4 by omega]
                have q4 : p = 8380417 := by omega
                vc
                have f4 := kIn_four h_store32 (by omega)
                refine ⟨inv.1.splice f4.2, fun u hu e => ?_⟩
                rw [kIn_put (w := w) (k0 := k) (by omega) (by omega) (by omega)]
                split
                · rename_i c; rw [c, ← vt, ← f4.1]; congr 1 <;> omega
                · rename_i c; exact inv.2 u hu (by by_cases q : u / rd g 1 = 512 * b + t ∧ u % rd g 1 = h; exact absurd (one u q.1 q.2) c; omega)
            · vc
              exact ⟨inv.1, fun u hu e => inv.2 u hu (by
                by_cases q : u / rd g 1 = 512 * b + t ∧ u % rd g 1 = h
                · have := one u q.1 q.2; omega
                · omega)⟩
          · vc_call vmont_spec O hp j3 X2
            vc
            refine ⟨inv.1, bv, ?_, fun k hk e => inv.2 k hk (by omega)⟩
            rw [slice_splice_same (by have := h_j_vmont.size; omega) (by omega)]
            exact h_j_vmont.congr fun k _ => by rw [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.mul_assoc]
        · vc
          refine ⟨inv.1, r1, inv.2.1, fun k hk e => inv.2.2.2 k hk ?_⟩
          have := Nat.mod_lt k (show 0 < rd g 1 by omega)
          have := div_lt_ndeal (n := k) (c := cnt) (wd := R.wd) (by omega) hk
          rw [← g1] at this
          rw [← g1] at ed
          omega
      all_goals first | exact hcut.1 | exact hcut.2.1 | exact hcut.2.2
    · vc
      refine ⟨inv.1, inv.2.1, inv.2.2.1, fun k hk _ => inv.2.2.2 k hk ?_⟩
      have := div_lt_ndeal (n := k) (c := cnt) (wd := R.wd) (by omega) hk
      rw [← g1] at this
      rw [← g1] at ed
      omega
  · vc
    refine ⟨by omega, inv.1, by omega, fun k hk => ?_⟩
    rw [Nat.zero_add]
    refine inv.2.2.2 k hk ?_
    have := div_lt_ndeal (n := k) (c := cnt) (wd := R.wd) (by omega) hk
    rw [g1]
    omega
end
end Threshold.JPf
