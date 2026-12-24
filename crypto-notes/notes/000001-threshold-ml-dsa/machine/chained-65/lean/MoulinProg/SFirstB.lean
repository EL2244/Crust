import MoulinProg.SFirstB1
/-! The hashes of seeds and run keys. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical Keyed
variable (O : Oracle)

/-- The hashes that follow the message of round 2. -/
noncomputable def bindsOf (o : Ops) (R : Par) (i : Place) (rid nonce : Y) (ks : Vec) : List Bytes :=
  (List.range (nSeeds R i)).map (fun c => (o.ro (.key (seedAt ks c) (.seedHash nonce i c))).take 192) ++
    (if R.kind = .batch then partners R i else []).map fun j => (o.ro (.key (rkAt ks j) (.rkHash rid (lo i j) (hi i j)))).take 192
theorem flat_len {α : Type} (F : α → Big) : ∀ l : List α, (l.map fun a => (F a).take 192).flatten.length = 192 * l.length
  | [] => rfl
  | a :: l => by rw [List.map_cons, List.flatten_cons, List.length_append, flat_len F l]; simp [Big.take, tab]; omega
theorem has_snoc {a b : Vec} {x y : Nat} {l m : Bytes} (h : Has a x l) (hy : y = x + l.length) (hb : b.toList = m) (hs : y + b.size ≤ a.size) :
    Has (splice a y b) x (l ++ m) :=
  has_append.2 ⟨h.keep size_splice fun _ _ _ => rd_splice_out (by omega), by rw [← hy, ← hb]; exact Has.splice hs⟩
theorem span_succ {R : Par} {k : Nat} {x : Place} (h : R.places[k]? = some x) : span R 0 (k + 1) = span R 0 k ++ [x] := by
  rw [span, span, List.drop_zero, List.take_add_one, h]; rfl
theorem span_len (R : Par) (k : Nat) (p : Place → Bool) : ((span R 0 k).filter p).length ≤ k :=
  Nat.le_trans (List.length_filter_le ..) (List.length_take_le ..)
theorem binds_run {o : Ops} (T : Tied O o) (R : Par) (i : Place) (rid nonce : Y) (sx ks hd z : Vec) (x x0 : Nat) (hz : z = sx) (hx0 : x0 = x)
    (hp : Params R i hd) (ok : R.Ok) (hs : R.places.Pairwise (· < ·)) (sk : ks.size = 75040) (bk : Bnd ks 256) (er : Has hd 480 (bytesOf rid))
    (eo : Has hd 416 (bytesOf nonce)) (bs : Bnd sx 256) (room : x + 65536 ≤ sx.size) (hx' : sx.size < 2 ^ 40) :
    j_binds.Does O [x] [sx, ks, hd] fun r out => let l := (bindsOf o R i rid nonce ks).flatten
      r = x0 + l.length ∧ l.length ≤ 65536 ∧ (out 0).size = z.size ∧ Bnd (out 0) 256 ∧ Has (out 0) x0 l ∧ ∀ k, k < x0 → rd (out 0) k = rd z k := by
  have sz := hp.size
  have bh := hp.bnd
  have p1 := hp.par.1
  have p2 := hp.par.2.1
  have pl := places_le hs
  have il := i.isLt
  have kc := kindOf_cases R
  have zs : z.size = sx.size := hz ▸ rfl
  obtain ⟨F, hF⟩ : ∃ F : Nat → Big, F = fun c => o.ro (.key (seedAt ks c) (.seedHash nonce i c)) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Place → Big, G = fun j => o.ro (.key (rkAt ks j) (.rkHash rid (lo i j) (hi i j))) := ⟨_, rfl⟩
  have xb : rd hd 1 % 2 ^ 1 ^^^ 1 = if R.kind = .batch then 1 else 0 := by
    rw [p1]
    rcases kc with a | a | ⟨a | a, b⟩
    · rw [a.1, a.2]; rfl
    · rw [a.1, a.2]; rfl
    · rw [a, b]; rfl
    · rw [a, b]; rfl
  have xl : rd hd 1 % 2 ^ 1 ^^^ 1 ≤ 1 := by rw [xb]; split <;> omega
  vc_start
  vc_step 1
  vc_call j_npartners.spec O hd hp ok
  obtain ⟨n1, n2⟩ := h_j_npartners
  have xm := Nat.mul_le_mul_left j_npartners_r xl
  vc_step 1
  have en : (if R.kind = .batch then partners R i else []) = (span R 0 n).filter (· ≠ i) ∧ n ≤ R.places.length := by
    rw [hn, xb]
    split
    · rw [Nat.mul_one]; exact ⟨n2, n1⟩
    · exact ⟨rfl, Nat.zero_le _⟩
  vc_call j_nseeds.spec O hd hp ok
  obtain ⟨c1, c2⟩ := h_j_nseeds
  vc
  vc_for rd h 0 = 78 ∧ rd h 1 = 0 ∧ rd h 2 = 0 ∧ rd h 3 = i.val ∧ Bnd h 256 ∧ Bnd sx 256 ∧ (∀ m, m < x0 → rd sx m = rd z m) ∧
    y = x0 + 192 * min t c ∧ Has sx x0 ((List.range (min t c)).map fun a => (F a).take 192).flatten
  · exact ⟨by simp [rd_wr], by simp [rd_wr], by simp [rd_wr], by simp [rd_wr, p2], ((Bnd.zeros (by decide)).wr (by decide)).wr (by omega), bs,
      fun _ _ => by rw [hz], by omega, by rw [Nat.zero_min]; exact ⟨by simp; omega, rfl⟩⟩
  · obtain ⟨j0, j1, j2, j3, j4, j5, j6, j7, j8⟩ := inv
    vc_split
    · have m1 : min t c = t := by omega
      have m2 : min (t + 1) c = t + 1 := by omega
      rw [m1] at j7 j8
      vc
      rw [head3 (l := 78) (by simp [sz_h]) (by simp [rd_wr, j0, j1, j2]), tail2 (by simp [sz_h]), y64 eo, toList_slice, ← cut,
        rd_wr_ne (by decide), rd_wr_same (by omega), j3, bind_pt T (octs (by omega) bk) _ _ (by omega)] at xof_sx'
      refine ⟨by simp [rd_wr, j0], by simp [rd_wr, j1], by simp [rd_wr, j2], by simp [rd_wr, j3], j4.wr (by omega), j5.splice bnd_sx',
        fun m hm => by rw [rd_splice_out (by omega), j6 m hm], by omega, ?_⟩
      rw [m2, List.range_succ, List.map_append, List.flatten_append]
      refine has_snoc j8 (by rw [flat_len, List.length_range]; omega) ?_ (by omega)
      rw [xof_sx', hF]; simp [seedAt]
    · vc
      have m2 : min (t + 1) c = min t c := by omega
      rw [m2]
      exact ⟨j0, j1, j2, j3, j4, j5, j6, j7, j8⟩
  obtain ⟨j0, j1, j2, j3, j4, j5, j6, j7, j8⟩ := inv
  rw [show min 64 c = c by omega] at j7 j8
  obtain ⟨L, hL⟩ : ∃ L, L = ((List.range c).map fun a => (F a).take 192).flatten := ⟨_, rfl⟩
  have lL : L.length = 192 * c := by rw [hL, flat_len, List.length_range]
  rw [← hL] at j8
  vc
  vc_for rd h 0 = 77 ∧ rd h 1 = 0 ∧ rd h 2 = 0 ∧ Bnd h 256 ∧ Bnd sx 256 ∧ (∀ m, m < x0 → rd sx m = rd z m) ∧
    y = x0 + 192 * c + 192 * ((span R 0 (min k n)).filter (· ≠ i)).length ∧
    Has sx x0 (L ++ (((span R 0 (min k n)).filter (· ≠ i)).map fun a => (G a).take 192).flatten)
  · exact ⟨by simp [rd_wr, sz_h], by simp [rd_wr, j1], by simp [rd_wr, j2], j4.wr (by decide), j5, j6, by simp [span, j7],
      by simpa [span] using j8⟩
  · obtain ⟨i0, i1, i2, i3, i4, i5, i6, i7⟩ := inv
    vc_split
    · have kl : k < R.places.length := by omega
      obtain ⟨w, hw⟩ : ∃ w, w = R.places[k] := ⟨_, rfl⟩
      have ex : rd hd (16 + k) = w.val := hw ▸ hp.at kl
      have gx : R.places[k]? = some w := by rw [hw, List.getElem?_eq_getElem kl]
      have wl := w.isLt
      have m1 : min k n = k := by omega
      have m2 : min (k + 1) n = k + 1 := by omega
      have sl := span_len R k (· ≠ i)
      rw [m1] at i6 i7
      vc_step 1
      vc_split
      · have wi : w ≠ i := fun e => by subst e; omega
        vc_cut rd h 0 = 77 ∧ rd h 1 = 0 ∧ rd h 2 = 0 ∧ Bnd h 256 ∧ rd h 3 = (lo i w).val ∧ rd h 4 = (hi i w).val
        · rw [lo_val, hi_val]
          vc_split
          · vc
            exact ⟨by simp [rd_wr, i0], by simp [rd_wr, i1], by simp [rd_wr, i2], (i3.wr (by omega)).wr (by omega),
              by rw [if_pos (by omega)]; simp [rd_wr, sz_h, p2], by rw [if_pos (by omega)]; simp [rd_wr, sz_h, hj, ex]⟩
          · vc
            exact ⟨by simp [rd_wr, i0], by simp [rd_wr, i1], by simp [rd_wr, i2], (i3.wr (by omega)).wr (by omega),
              by rw [if_neg (by omega)]; simp [rd_wr, sz_h, hj, ex], by rw [if_neg (by omega)]; simp [rd_wr, sz_h, p2]⟩
        obtain ⟨k0, k1, k2, k3, k4, k5⟩ := hcut
        have ej : j = w.val := by omega
        vc
        rw [head3 sz_h ⟨k0, k1, k2⟩, tail2 sz_h, k4, k5, y64 er, toList_slice, ← cut, ej, rk_pt T (octs (by omega) bk)] at xof_sx'
        have fw : [w].filter (· ≠ i) = [w] := by simp [wi]
        rw [m2, span_succ gx, List.filter_append, fw, List.map_append, List.flatten_append, ← List.append_assoc]
        refine ⟨k0, k1, k2, k3, i4.splice bnd_sx', fun m hm => by rw [rd_splice_out (by omega), i5 m hm],
          by rw [List.length_append, List.length_singleton]; omega,
          has_snoc i7 (by rw [List.length_append, flat_len]; omega) ?_ (by omega)⟩
        rw [xof_sx', hG]; simp [rkAt]
      · vc
        have wi : w = i := Fin.ext (by omega)
        have fw : [w].filter (· ≠ i) = [] := by simp [wi]
        rw [m2, span_succ gx, List.filter_append, fw, List.append_nil]
        exact ⟨i0, i1, i2, i3, i4, i5, i6, i7⟩
    · vc
      rw [show min (k + 1) n = min k n by omega]
      exact ⟨i0, i1, i2, i3, i4, i5, i6, i7⟩
  · vc
    obtain ⟨-, -, -, -, i4, i5, i6, i7⟩ := inv
    rw [show min 256 n = n by omega] at i6 i7
    have e : (bindsOf o R i rid nonce ks).flatten = L ++ (((span R 0 n).filter (· ≠ i)).map fun a => (G a).take 192).flatten := by
      rw [bindsOf, List.flatten_append, en.1, hL, hF, hG, nSeeds, ← c1]
    have sl := span_len R n (· ≠ i)
    have le : (bindsOf o R i rid nonce ks).flatten.length = 192 * c + 192 * ((span R 0 n).filter (· ≠ i)).length := by
      rw [e, List.length_append, flat_len, lL]
    exact ⟨by omega, by omega, by omega, i4, e ▸ i7, i5⟩
theorem j_binds.spec {o : Ops} (T : Tied O o) (R : Par) (i : Place) (rid nonce : Y) (sx ks hd : Vec) (x : Nat) (h : Params R i hd) (ok : R.Ok)
    (hs : R.places.Pairwise (· < ·)) (hk : ks.size = 75040 ∧ Bnd ks 256) (hr : Has hd 480 (bytesOf rid)) (hn : Has hd 416 (bytesOf nonce))
    (bs : Bnd sx 256) (hx : x + 65536 ≤ sx.size ∧ sx.size < 2 ^ 40) :
    j_binds.Does O [x] [sx, ks, hd] fun r out => let l := (bindsOf o R i rid nonce ks).flatten
      r = x + l.length ∧ l.length ≤ 65536 ∧ (out 0).size = sx.size ∧ Bnd (out 0) 256 ∧ Has (out 0) x l ∧ ∀ k, k < x → rd (out 0) k = rd sx k :=
  binds_run O T R i rid nonce sx ks hd sx x x rfl rfl h ok hs hk.1 hk.2 hr hn bs hx.1 hx.2
end Threshold.JPf
