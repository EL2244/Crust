import MoulinProg.OForm5
import MoulinProg.OFormD
/-! The shares of b and of nu, and the keys. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)
variable {o : Ops} {U : Setup} {P : SP} {V I : List Nat} {rid : Y} {pub hd sx ks : Vec} {e d x : Nat}

theorem Does.args' {q : Lang.Proc} {xs : List Nat} {bs : List Vec} {R : Nat → (Nat → Vec) → Prop} (h : q.Does O xs bs R) :
    ∀ xs', xs' = xs → q.Does O xs' bs R := fun _ a => a ▸ h
theorem side_facts' (c : HCtx U P hd sx) : (U.par P.hd).S.length ≤ (U.par P.hd).places.length ∧ (U.par P.hd).places.length ≤ 256 ∧
    (U.par P.hd).places.Nodup ∧ Distinct (ptZ Fields.P) (U.par P.hd).S := by
  have nd : (U.par P.hd).places.Nodup := c.sorted.imp fun h => Fin.ne_of_lt h
  refine ⟨by simp [Par.places], ?_, nd, distinct_pt Md.P (c.ok.S_sorted.imp fun h => Fin.ne_of_lt h) (.inl c.ok.S_old)⟩
  simpa using nd.length_le_of_subset (l₂ := List.finRange 256) fun x _ => List.mem_finRange x
set_option maxRecDepth 8000 in
theorem cellsum_spec {u s : Nat} {v : FP} {y : Nat} (bs : Bnd sx 256 ∧ sx.size < 2 ^ 40) (h : NonceKit U P u sx 0) (hs : s < 2)
    (hy : y = kitAt (U.par P.hd) + 1968 * u + 984 * s + 8) :
    j_cellsum.Does O [v.val, y] [sx] fun r _ => r = (bShare P.out (2 * u + s, v)).val := by
  have fp : FermatPrime 16291530649 := inferInstanceAs (FermatPrime Fields.P)
  have mp : Md 16291530649 := Md.P
  have w1 := (w8_iff.1 h).sub (k := 123 * s + 1) (m := 122) (by omega)
  rw [show 0 + kitAt (U.par P.hd) + 1968 * u + 8 * (123 * s + 1) = y by omega] at w1
  have w2 := w1.1
  have es : side (2 * u + s) = base u + 3464 + 123 * s := by
    rw [side, show (2 * u + s) / 2 = u by omega, show (2 * u + s) % 2 = s by omega]
  obtain ⟨z, hz⟩ : ∃ z, z = side (2 * u + s) := ⟨_, rfl⟩
  have w5 : Wd 8 sx y 122 fun n => P.out.p (z + 1 + n) := w1.congr fun n _ => by congr 1; omega
  obtain ⟨vv, rfl⟩ : ∃ vv, vv = v := ⟨_, rfl⟩
  have ba := valP_lt vv
  obtain ⟨b1, b2⟩ := bs
  rw [bShare, ← hz]
  clear w1 es hz hy hs h
  vc_start
  vc
  vc_for s < 16291530649 ∧ (nat s : FP) = Sig.sumTo j fun n => if rowL.Admits vv.val (2 ^ 27 * n : Nat) then P.out.p (z + 1 + n) else 0
  · exact ⟨by omega, rfl⟩
  · obtain ⟨i1, i2⟩ := inv
    have w3 := word_at w5 hi_j
    have w4 := valP_lt (P.out.p (z + 1 + j))
    vc
    vc_split
    · vc
      refine ⟨h_j_add.1, ?_⟩
      rw [h_j_add.2, i2, h_load64.1, w3, nat_val, Sig.sumTo_succ, if_pos (by rwa [h_j_admits, bit_eq_one] at hc)]
    · vc
      refine ⟨i1, ?_⟩
      rw [i2, Sig.sumTo_succ, if_neg (by rwa [h_j_admits, bit_eq_one] at hc), Lean.Grind.Semiring.add_zero]
  · vc
    rw [← inv.2, val_nat inv.1]
theorem alg_nu {R : Type} [Lean.Grind.Field R] {m s b l c : R} (hc : c ≠ 0) (h : m * c = (1 + s - b) * (c * l)) : c * m = l * (1 + (s + -b)) * c := by grind
theorem alg_nu' {R : Type} [Lean.Grind.Field R] {m s b l c : R} (hc : c ≠ 0) (h : m * c = (1 + s + b) * (c * l)) : c * m = l * (1 + (s + b)) * c := by grind
theorem lsum_succ (n : Nat) (f : Nat → FP) : lsum (List.range (n + 1)) f = lsum (List.range n) f + f n := by
  rw [List.range_succ, lsum_append]; simp only [lsum]; grind
theorem sides_len (ts : List Nat) : (sides ts).length = 2 * ts.length := length_rows _ 2 (fun _ => rfl) ts
theorem sides_get : ∀ (ts : List Nat) (k s : Nat), k < ts.length → s < 2 → (sides ts)[2 * k + s]? = some (2 * ts.getD k 0 + s)
  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | t :: ts, 0, s, _, hs => by
    have : s = 0 ∨ s = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  | t :: ts, k + 1, s, h, hs => by
    have := sides_get ts k s (by simpa using h) hs
    rw [show 2 * (k + 1) + s = 2 * k + s + 1 + 1 by omega, List.getD_cons_succ, ← this]; rfl
theorem nu_even (B : List FP) (k : Nat) : nuOf B (2 * k) = lsum (List.range k) (fun j => 3 ^ (j + 1) * bOf B j) + - bOf B k := by
  rw [nuOf, if_pos (by omega), show 2 * k / 2 = k by omega]
theorem nu_odd (B : List FP) (k : Nat) : nuOf B (2 * k + 1) = lsum (List.range k) (fun j => 3 ^ (j + 1) * bOf B j) + bOf B k := by
  rw [nuOf, if_neg (by omega), show (2 * k + 1) / 2 = k by omega]
theorem nat_three {k : Nat} (h : k < 2) : (nat (if k = 0 then 3 else 9) : FP) = 3 ^ (k + 1) := by
  have : k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl <;> decide +kernel
theorem side_get {ts : List Nat} {vs : List FP} {k s : Nat} (hk : k < ts.length) (hs : s < 2) (hv : vs.length = 2 * ts.length) :
    (((sides ts).zip vs).map (bShare P.out)).getD (2 * k + s) 0 = bShare P.out (2 * ts.getD k 0 + s, vs.getD (2 * k + s) 0) := by
  have l : 2 * k + s < vs.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.zip, List.getElem?_zipWith, sides_get ts k s hk hs, List.getD_eq_getElem?_getD (l := vs),
    List.getElem?_eq_getElem l]
  rfl
/-- nu holds lambda (1 + nu_g) times the scale. -/
theorem nu_spec {nu a : Vec} {vs : List FP} (c : HCtx U P hd sx) (h : Ent U P V I pub e) (hn : nu.size = 6) (ht : ∀ u ∈ kitsOf V I, NonceKit U P u sx 0)
    (ha : a.size = 10 ∧ vs.length = 2 * (nonces I).length ∧ ∀ n, n < vs.length → rd a n = (vs.getD n 0).val) :
    j_nu.Does O [e] [nu, sx, pub, hd, a] fun _ out => IsV (out 0) 6 fun j =>
      lag ptP (P.at U).G P.i 0 * (1 + nuOf (((sides (kitsOf V I)).zip vs).map (bShare P.out)) j) * sc Fields.P := by
  obtain ⟨r0, r3, bs⟩ := c.room
  obtain ⟨h0, h1, sp, bp⟩ := h.at'
  obtain ⟨h2, -, -, -, s28⟩ := h.set
  obtain ⟨-, n1, n4, nt, -⟩ := h.shape
  obtain ⟨a1, a2, a3⟩ := ha
  obtain ⟨hK, eT, eU, eX, eE, -⟩ := batch_places c.ok c.batch.1
  obtain ⟨-, -, -, n7, -, -, m7, -, -, -, -, eG, eS⟩ := c.nums
  have fp : FermatPrime 16291530649 := inferInstanceAs (FermatPrime Fields.P)
  have mp : Md 16291530649 := Md.P
  have sh := c.par.size
  have bh := c.par.bnd
  obtain ⟨B, hB⟩ : ∃ B, B = ((sides (kitsOf V I)).zip vs).map (bShare P.out) := ⟨_, rfl⟩
  have lB : B.length = vs.length := by rw [hB, List.length_map, List.length_zip, sides_len]; omega
  have sf := side_facts' c
  rw [← hB, eG]
  have wt := wt_spec O Md.P (n := rd hd 7) c.par (by rw [n7]; exact sf.1) sf.2.1 sf.2.2.1 (by rw [n7, eS]; exact sf.2.2.2)
  rw [n7, eS, if_pos c.batch.2, ← n7] at wt
  vc_start
  vc_call wt
  have w7 : w < 16291530649 := by rw [h_j_wt]; exact valP_lt _
  vc
  vc_for s < 16291530649 ∧ (k < 3 → (nat s : FP) = 1 + lsum (List.range k) fun j => 3 ^ (j + 1) * bOf B j) ∧
    ∀ j, j < 2 * k → rd nu j = (lag ptP (U.par P.hd).S P.i 0 * (1 + nuOf B j) * sc Fields.P).val
  · refine ⟨by omega, fun _ => ?_, fun j hj => by omega⟩
    rw [nat_one]; simp only [List.range_zero, lsum]; grind
  · obtain ⟨i1, i2, i3⟩ := inv
    replace i2 := i2 (by omega)
    vc_step 1
    vc_cut b = (bOf B k).val
    · vc_split
      · have lk : k < (kitsOf V I).length := by omega
        have p6 : rd pub (e + 28 + k) = (kitsOf V I)[k] := has_at s28 lk
        have p7 : (kitsOf V I).getD k 0 = rd pub (e + 28 + k) := by rw [p6, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lk]; rfl
        have uk : rd pub (e + 28 + k) < (U.par P.hd).T := p6 ▸ h.small.2.1 _ (List.getElem_mem _)
        have tk := ht _ (p6 ▸ List.getElem_mem _ : rd pub (e + 28 + k) ∈ kitsOf V I)
        have g0 := side_get (P := P) (vs := vs) lk (show 0 < 2 by decide) (by omega)
        have g1 := side_get (P := P) (vs := vs) lk (show 1 < 2 by decide) (by omega)
        rw [← hB, p7] at g0 g1
        vc_call kitat_spec O c
        vc_step 1
        vc_call Does.args' O (cellsum_spec O (s := 0) (v := vs.getD (2 * k + 0) 0) ⟨bs, r3⟩ tk (by decide) rfl) _ (by rw [a3 (2 * k) (by omega), hy, h_j_kitat]; rfl)
        have c0 := h_j_cellsum
        vc_call Does.args' O (cellsum_spec O (s := 1) (v := vs.getD (2 * k + 1) 0) ⟨bs, r3⟩ tk (by decide) rfl) _ (by rw [a3 (2 * k + 1) (by omega), hy, h_j_kitat])
        have c1 := h_j_cellsum
        rw [← g0] at c0
        rw [← g1] at c1
        vc_call j_sub.spec O (p := Fields.P) _ _ Md.P (c0 ▸ valP_lt _) (c1 ▸ valP_lt _)
        vc
        rw [← val_nat h_j_sub.1, h_j_sub.2, c0, c1, nat_val, nat_val]; rfl
      · vc
        rw [bOf, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
        exact (congrArg Zp.val (show (0 : FP) - 0 = 0 by grind)).symm
    have bb : b < 16291530649 := by rw [hcut]; exact valP_lt _
    vc_call j_sub.spec O (p := Fields.P) _ _ Md.P i1 bb
    have u1 := h_j_sub
    vc_call j_montp.spec O _ _ (Nat.lt_trans u1.1 (by decide)) w7
    have u2 := h_j_montp
    vc_call j_up.spec O (p := Fields.P) _ Md.P u2.1
    have u3 := h_j_up
    vc_step 1
    vc_call j_add.spec O (p := Fields.P) _ _ Md.P i1 bb
    have v1 := h_j_add
    vc_call j_montp.spec O _ _ (Nat.lt_trans v1.1 (by decide)) w7
    have v2 := h_j_montp
    vc_call j_up.spec O (p := Fields.P) _ Md.P v2.1
    have v3 := h_j_up
    vc_step 1
    vc_call j_mul.spec O (p := Fields.P) _ _ Md.P bb (by show _ < 16291530649; split <;> omega)
    have x1 := h_j_mul
    vc_call j_add.spec O (p := Fields.P) _ _ Md.P i1 x1.1
    have x2 := h_j_add
    vc
    have m1 := u2.2
    rw [u1.2, i2, hcut, nat_val, h_j_wt, nat_val] at m1
    have m2 := v2.2
    rw [v1.2, i2, hcut, nat_val, h_j_wt, nat_val] at m2
    refine ⟨x2.1, fun k3 => ?_, fun j hj => ?_⟩
    · rw [x2.2, i2, x1.2, nat_three (by omega), hcut, nat_val, lsum_succ]; grind
    · rw [rd_wr]; split
      · next q => rw [q.1, ← val_nat v3.1, v3.2, nu_odd, alg_nu' (sc_ne Md.P) m2]
      · next q1 =>
        rw [size_wr] at q1
        rw [rd_wr]; split
        · next q => rw [q.1, ← val_nat u3.1, u3.2, nu_even, alg_nu (sc_ne Md.P) m1]
        · exact i3 j (by omega)
  · vc
    exact ⟨sz_nu, inv.2.2⟩
set_option maxRecDepth 8000 in
theorem keys_raw (T : Tied O o) {xi : Vec} {n : Nat} (c : HCtx U P hd sx) (hk : ks.size = 75040 ∧ Bnd ks 256) (hr : Has hd 480 (bytesOf rid))
    (pk : ∀ j ∈ (U.par P.hd).S, j ≠ P.i → pkAt ks j = P.pk j) (hx : xi.size = 60) (hn : n < 32) :
    j_keys.Does O [n] [xi, hd, ks] fun _ out => IsV (out 0) 60 fun e => keyAmong (lateOf o P rid) (U.par P.hd).S P.i (8192 * n + 7680 + e) := by
  obtain ⟨sk, bk⟩ := hk
  obtain ⟨n2, -, -, n7, -, -, m7, -, -, -, -, -, eS⟩ := c.nums
  have hh := c.par
  have s1 := hh.size; have b1 := hh.bnd
  have lr : (bytesOf rid).length = 64 := by simp [bytesOf]
  have fp : FermatPrime 16291530649 := inferInstanceAs (FermatPrime Fields.P)
  have mp : Md 16291530649 := Md.P
  have sf := side_facts' c
  obtain ⟨R, hR⟩ : ∃ R, R = U.par P.hd := ⟨_, rfl⟩
  rw [← hR] at n7 eS hh pk sf ⊢
  vc_start
  vc_step 3
  vc_for (∀ z, z < 64 → rd t z = (bytesOf rid).getD z 0) ∧ rd t 66 = 0 ∧
    IsV xi 60 fun z => keyAmong (lateOf o P rid) (R.S.take k) P.i (8192 * n + 7680 + z)
  · refine ⟨fun z hz => ?_, by rw [rd_splice_out (by rw [size_slice (by omega)]; omega)]; exact rd_zeros, ?_⟩
    · rw [rd_splice, if_pos (by rw [size_slice (by omega)]; simp; omega), rd_slice, if_pos (by omega), ← hr.get (by omega)]; rfl
    · rw [hx]; exact IsV.zeros.congr fun z _ => by simp only [List.take_zero, keyAmong, lsum]
  · obtain ⟨i1, i2, i3⟩ := inv
    vc_split
    · have kn : k < R.S.length := by rw [← n7]; simpa using hc
      obtain ⟨g, eg⟩ : ∃ g : Place, g = R.S[k] := ⟨_, rfl⟩
      have mg : g ∈ R.S := eg ▸ List.getElem_mem _
      have rj : rd hd (16 + k) = g.val := by
        rw [hh.places.get (by simp; omega), eg]; simp [List.getD_eq_getElem?_getD, Par.places, List.getElem?_append_left, kn]
      have tk : ∀ z, keyAmong (lateOf o P rid) (R.S.take (k + 1)) P.i z = keyAmong (lateOf o P rid) (R.S.take k) P.i z +
          if P.i < g then lateOf o P rid .late P.i g (262144 + z) else if g < P.i then lateOf o P rid .late g P.i (524288 + z) else 0 := fun z => by
        rw [List.take_add_one, List.getElem?_eq_getElem kn, ← eg]
        simp only [keyAmong, Option.toList, lsum_append, lsum]; grind
      have gl := g.isLt
      vc_step 1
      vc_split
      · have ne : g ≠ P.i := fun e => by rw [e] at rj; omega
        have elo : (if me < j then me else j) = (lo P.i g).val := by
          rw [hme, hj, n2, rj, lo]; exact (apply_ite Fin.val ..).symm
        have ehi : (if me < j then j else me) = (hi P.i g).val := by
          rw [hme, hj, n2, rj, hi]; exact (apply_ite Fin.val ..).symm
        have ec : (slice ks (1312 + 64 * g.val) 64).toList = pkAt ks g := toList_slice
        have oc : Octs 64 (pkAt ks g) := ec ▸ ⟨by rw [length_toList', size_slice (by omega)], fun y hy => bk.slice.mem hy⟩
        have hs : Src (p := Fields.P) o (pkAt ks g) (.late rid (lo P.i g) (hi P.i g) false) (valP o (pkAt ks g) (.late rid (lo P.i g) (hi P.i g) false)) :=
          ⟨oc, rfl, fun _ => by rw [if_neg (by decide)]⟩
        vc_step 2
        rw [elo, ehi]
        vc_call draw_spec O T Md.P (c := .late rid (lo P.i g) (hi P.i g) false) (st := valP o (pkAt ks g) (.late rid (lo P.i g) (hi P.i g) false))
        · vc_call vadd_spec O Md.P i3 (h_j_draw.slice (o := 0) (m := 60) (by omega))
          vc
          refine ⟨fun z hz => by rw [rd_wr_ne (by omega), rd_wr_ne (by omega)]; exact i1 z hz, by rw [rd_wr_ne (by omega), rd_wr_ne (by omega)]; exact i2,
            h_j_vadd.congr fun z _ => ?_⟩
          rw [tk, pk g mg ne]
          by_cases c1 : P.i < g
          · have c2 : me < j := by have : P.i.val < g.val := c1; omega
            rw [if_pos c1, if_pos c2, lo, hi, if_pos c1, if_pos c1, lateOf, if_pos rfl]
            refine congrArg (fun y => keyAmong (lateOf o P rid) (R.S.take k) P.i (8192 * n + 7680 + z) + valP o (P.pk g) (.late rid P.i g false) y) ?_
            omega
          · have c2 : ¬ me < j := by have : ¬ P.i.val < g.val := c1; omega
            have c3 : g < P.i := by have : ¬ P.i.val < g.val := c1; have : g.val ≠ P.i.val := fun e => ne (Fin.ext e); show g.val < P.i.val; omega
            rw [if_neg c1, if_pos c3, if_neg c2, lo, hi, if_neg c1, if_neg c1, lateOf, if_neg ne]
            refine congrArg (fun y => keyAmong (lateOf o P rid) (R.S.take k) P.i (8192 * n + 7680 + z) + valP o (P.pk g) (.late rid g P.i false) y) ?_
            omega
        · rw [toList_slice, hj, rj]; exact hs
        · refine Prod.ext rfl (show bytesOf rid ++ [(lo P.i g).val, (hi P.i g).val, false.toNat] = _ from ?_)
          dsimp only
          apply List.ext_getElem (by simp [lr, sz_t])
          intro z h1 h2
          refine Eq.trans ?_ ((Array.getElem_toList _).trans (rd_of_lt (by simpa using h2)).symm).symm
          rw [rd_wr, rd_wr]
          simp only [size_wr, sz_t]
          by_cases c1 : z < 64
          · rw [List.getElem_append_left (by omega), if_neg (by omega), if_neg (by omega), i1 z c1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl
          · have : z = 64 ∨ z = 65 ∨ z = 66 := by simp [lr] at h1; omega
            rw [List.getElem_append_right (by omega)]
            rcases this with rfl | rfl | rfl <;> simp [lr, i2]
      · vc
        have eg' : g = P.i := Fin.ext (by omega)
        exact ⟨i1, i2, i3.congr fun z _ => by rw [tk, eg', if_neg (Fin.lt_irrefl _), if_neg (Fin.lt_irrefl _)]; grind⟩
    · vc
      refine ⟨i1, i2, ?_⟩
      rwa [List.take_of_length_le (l := R.S) (by simp at hc; omega), ← List.take_of_length_le (l := R.S) (i := k) (by simp at hc; omega)]
  · vc
    rw [List.take_of_length_le (l := R.S) (by omega)] at inv
    exact inv.2.2
theorem keys_spec (T : Tied O o) {xi : Vec} {n : Nat} (c : FCtx o U P rid hd sx ks x) (hx : xi.size = 60) (hn : n < 32) :
    j_keys.Does O [n] [xi, hd, ks] fun _ out => IsV (out 0) 60 fun e => P.out.p (pv + 8192 * n + 7680 + e) :=
  (keys_raw O T c.toHCtx c.ks_ok c.late.1 c.pk hx hn).mono fun _ _ h => h.congr fun z hz => by
    have := c.late.2 (8192 * n + 7680 + z) (by omega)
    rw [if_neg (by omega), ← Nat.add_assoc, ← Nat.add_assoc] at this
    exact this.symm
end Threshold.JPf
