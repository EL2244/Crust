import MoulinProg.SSealA
/-! The seal. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)
open Seal

/-- The sealed message stands from x on. -/
theorem j_seal.spec {o : Ops} (T : Tied O o) (R : Par) (P : SP) (y : Y) (w : Wt) (hh : Bool) (m : Inner) (keys : List Bytes) (sx sk ks hd th : Vec) (a n x : Nat)
    (h : Params R P.i hd) (ha : a + n ≤ R.places.length) (hn : n ≤ 256) (hk : ks.size = 75040 ∧ Bnd ks 256) (hs : sk.size = 48) (ht : th.toList = bytesOf y)
    (bs : Bnd sx 256) (sz : sx.size < 2 ^ 40) (pk : ∀ j ∈ span R a n, j ≠ P.i → pkAt ks j = P.pk j)
    (text : Has sx (x + (48 + 64 * hh.toNat) * ((span R a n).filter (· ≠ P.i)).length) (plain m keys) ∧ (plain m keys).length ≤ 2 ^ 25) :
    j_seal.Does O [a, n, ((span R a n).filter (· ≠ P.i)).length, wtByte w, hh.toNat, x, (plain m keys).length] [sx, sk, ks, hd, th] fun _ out =>
      let G := (span R a n).filter (· ≠ P.i); let s := outOf (sealed o P y w G (if hh then G else []) m keys)
      (out 0).size = sx.size ∧ Bnd (out 0) 256 ∧ Has (out 0) x s ∧ s.length = (48 + 64 * hh.toNat) * G.length + (plain m keys).length ∧
      (∀ k, k < x ∨ x + s.length ≤ k → rd (out 0) k = rd sx k) ∧ (out 1).toList = sumKey o P y w G ∧ (out 1).size = 48 ∧ Bnd (out 1) 256 := by
  obtain ⟨G, hG⟩ : ∃ G : Nat → List Place, G = fun k => (span R a k).filter (· ≠ P.i) := ⟨_, rfl⟩
  obtain ⟨VT, hVT⟩ : ∃ f : Place → Bytes, f = fun j => derive o (P.pk j) (.vtag P.i j y w) := ⟨_, rfl⟩
  obtain ⟨EX, hEX⟩ : ∃ f : Place → Bytes, f = fun j => derive o (P.pk j) (.vtag j P.i y w) := ⟨_, rfl⟩
  obtain ⟨TH, hTH⟩ : ∃ f : Place → Bytes, f = fun j => (o.ro (.key (EX j) (.thash y j P.i))).take 64 := ⟨_, rfl⟩
  have lVT : ∀ j, (VT j).length = 48 := fun j => by rw [hVT]; exact len_take ..
  have lTH : ∀ j, (TH j).length = 64 := fun j => by rw [hTH]; exact len_take ..
  have eG : (span R a n).filter (· ≠ P.i) = G n := by rw [hG]
  have eS : outOf (sealed o P y w (G n) (if hh then G n else []) m keys) = (G n).flatMap VT ++ (if hh then (G n).flatMap TH else []) ++
      xorB (plain m keys) ((o.ro (.key (sumOf ((G n).map EX)) (.stream y P.i w))).take (plain m keys).length) := by
    rw [hTH, hVT, hEX]
    cases hh <;> simp [outOf, sealed, Spec.tagHashes, sumKey, List.flatMap_def, Function.comp_def]
  have eK : sumKey o P y w (G n) = sumOf ((G n).map EX) := by rw [hEX]; rfl
  dsimp only
  rw [eG] at text ⊢
  rw [eS, eK]
  have gle : ∀ k, k ≤ n → (G k).length ≤ (G n).length := fun k hk => by rw [hG]; exact span_len R P.i a hk
  have gn : (G n).length ≤ n := by rw [hG]; exact Nat.le_trans (List.length_filter_le ..) (List.length_take_le ..)
  have hb : hh.toNat ≤ 1 := Bool.toNat_le hh
  have hw : wtByte w ≤ 2 := wtByte_le w
  have st := size_y ht
  have sh := h.size
  have bh := h.bnd
  have me : rd hd 2 = P.i.val := h.par.2.1
  have sks := hk.1
  have bks := hk.2
  have pl : R.places.length ≤ 592 := by have := h.places.1; simp at this; omega
  have tx := text.1.1
  have tl := text.2
  obtain ⟨g, hg⟩ : ∃ g, g = (G n).length := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = (48 + 64 * hh.toNat) * g := ⟨_, rfl⟩
  have eX : X = 48 * g + if hh then 64 * g else 0 := by rw [hX]; cases hh <;> simp <;> omega
  have eX' : X ≤ 112 * g ∧ 48 * g ≤ X := by rw [eX]; split <;> omega
  obtain ⟨I, hI⟩ : ∃ I, I = P.i.val := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = hh := ⟨_, rfl⟩
  obtain ⟨x0, hx0⟩ : ∃ x0, x0 = x := ⟨_, rfl⟩
  rw [← hg] at text tx gle gn ⊢
  vc_start
  vc
  vc_for rd h 0 = 83 ∧ rd h 1 = 0 ∧ rd h 2 = 0 ∧ rd h 4 = I ∧ Bnd h 256 ∧ Bnd sx 256 ∧ Bnd sk 256 ∧ c = (G (min k n)).length ∧
    Has sx x0 ((G (min k n)).flatMap VT) ∧ (B = true → Has sx (x0 + 48 * g) ((G (min k n)).flatMap TH)) ∧
    sk.toList = sumOf ((G (min k n)).map EX) ∧ ∀ p, p < x0 ∨ x0 + X ≤ p → rd sx p = rd sx₀ p
  · have g0 : G (min 0 n) = [] := by rw [hG]; simp [span]
    rw [g0]
    refine ⟨by simp [rd_wr], by simp [rd_wr], by simp [rd_wr], by simp [rd_wr, hI, me], ((Bnd.zeros (by decide)).wr (by decide)).wr (bh 2), bs,
      Bnd.zeros (by decide), rfl, ⟨by simp; omega, by simp [cut]⟩, fun _ => ⟨by simp; omega, by simp [cut]⟩, ?_, fun _ _ => rfl⟩
    rw [toList_zeros, hs]; rfl
  · obtain ⟨i0, i1, i2, i4, bH, bS, bK, ic, iv, iu, ik, ifr⟩ := inv
    vc_split
    · rw [Nat.min_eq_left (by omega)] at ic iv iu ik
      have lt : a + k < R.places.length := by omega
      have at' : rd hd (16 + a + k) = (R.places[a + k]).val := by rw [Nat.add_assoc]; exact h_0.at lt
      obtain ⟨J, hJ⟩ : ∃ J, J = R.places[a + k] := ⟨_, rfl⟩
      have sp : span R a (k + 1) = span R a k ++ [J] := hJ ▸ span_succ R lt
      have mem : J ∈ span R a n := (List.take_sublist_take_left (show k + 1 ≤ n by omega)).subset (by
        show J ∈ span R a (k + 1); rw [sp]; simp)
      rw [← hJ] at at'
      have jl := J.isLt
      vc_step 1
      have ej : j = J.val := hj.trans at'
      vc_split
      · have ne : J ≠ P.i := fun e => hc (by rw [ej, me, e])
        have g1 : G (k + 1) = G k ++ [J] := by rw [hG]; simp [sp, ne]
        have gl : c + 1 ≤ g := by have := gle (k + 1) (by omega); rw [g1] at this; simp at this; omega
        have kk : (slice ks (1312 + 64 * j) 64).toList = P.pk J := by rw [← pk J mem ne, toList_slice, ej]; rfl
        have lv := len_flat (G k) VT 48 lVT
        have lu := len_flat (G k) TH 64 lTH
        vc_call (vtag_run O T y P.i J w _ _ _ _ _ _ me ej rfl sz_t (size_slice (by omega)) bks.slice ht)
        vc_step 1
        have e1 := h_j_vtag.1
        vc_call (vtag_run O T y J P.i w _ _ _ _ _ _ ej me rfl (by assumption) (size_slice (by omega)) bks.slice ht)
        have e2 := h_j_vtag.1
        have b2 := h_j_vtag.2
        rw [kk] at e1 e2
        vc_for Bnd sk 256 ∧ Fill sk sk₀ (fun i => rd sk₀ i ^^^ rd t i) i
        · exact ⟨bK, Fill.start⟩
        · obtain ⟨j1, j2⟩ := inv
          have b3 := xor_lt (j1 i) (b2 i)
          vc
          exact ⟨j1.wr b3, j2.wr (by omega) (by rw [j2.here])⟩
        have ek : sk.toList = sumOf ((G (k + 1)).map EX) := by
          rw [g1, List.map_append, List.map_singleton, sumOf_snoc, ← ik, hEX]
          show _ = xorB _ (derive o (P.pk J) _)
          rw [← e2, (inv.2.is sz_sk).toList, toList_eq_map (a := sk_1) (n := 48) (by omega), toList_eq_map sz_t, xorB, List.zipWith_map,
            List.zipWith_self]
        rw [hx0] at iv iu ifr
        have v1 : Has (splice sx (x + 48 * c) t_1) x ((G (k + 1)).flatMap VT) := by
          rw [g1, List.flatMap_append, List.flatMap_singleton, hVT]
          show Has _ _ (_ ++ derive o (P.pk J) _)
          rw [← e1, ← hVT]
          exact grow iv (by omega) (by omega)
        have b1 := bS.splice (o := x + 48 * c) h_j_vtag_0.2
        have lv1 := len_flat (G (k + 1)) VT 48 lVT
        have gk : (G (k + 1)).length = c + 1 := by rw [g1, ic]; simp
        vc_split
        · have ht1 : hh = true := by cases hh <;> simp_all
          rw [if_pos ht1] at eX
          vc
          have eu : u.toList = TH J := by
            rw [xof_u, hTH, hEX]
            show _ = (o.ro (.key (derive o (P.pk J) (.vtag J P.i y w)) _)).take 64
            rw [← e2, ← Tied.take T (c := .key t.toList (.thash y J P.i)) (octs_of sz_t b2) rfl (by decide), slice3 (by simp [sz_h]),
              slice2 (by simp [sz_h]), ht]
            congr 1
            simp [rd_wr, sz_h, input, encKeyed, le2, i0, i1, i2, i4, hI, ej]
          rw [Nat.min_eq_left (by omega), hx0]
          refine ⟨by simp [rd_wr, i0], by simp [rd_wr, i1], by simp [rd_wr, i2], by simp [rd_wr, i4], bH.wr (by omega), b1.splice bnd_u, inv.1,
            by omega, v1.keep size_splice fun _ _ _ => rd_splice_out (by omega), fun _ => ?_, ek, fun p hp => ?_⟩
          · rw [g1, List.flatMap_append, List.flatMap_singleton, ← eu]
            exact grow ((iu (hB.trans ht1)).keep size_splice fun _ _ _ => rd_splice_out (by omega)) (by omega) (by rw [size_splice]; omega)
          · rw [rd_splice_out (by omega), rd_splice_out (by omega), ifr p hp]
        · have ht1 : hh = false := by cases hh <;> simp_all
          vc
          rw [Nat.min_eq_left (by omega), hx0]
          refine ⟨i0, i1, i2, i4, bH, b1, inv.1, by omega, v1, fun e => ?_, ek, fun p hp => ?_⟩
          · rw [hB, ht1] at e; cases e
          · rw [rd_splice_out (by omega), ifr p hp]
      · vc
        have g1 : G (k + 1) = G k := by
          have e : J = P.i := Fin.ext (by have := Classical.not_not.1 hc; omega)
          rw [hG]; simp [sp, e]
        rw [Nat.min_eq_left (by omega), g1]
        exact ⟨i0, i1, i2, i4, bH, bS, bK, ic, iv, iu, ik, ifr⟩
    · vc
      rw [Nat.min_eq_right (by omega)] at ic iv iu ik ⊢
      exact ⟨i0, i1, i2, i4, bH, bS, bK, ic, iv, iu, ik, ifr⟩
  · obtain ⟨i0, i1, i2, i4, bH, bS, bK, ic, iv, iu, ik, ifr⟩ := inv
    rw [Nat.min_eq_right hn] at ic iv iu ik
    rw [hx0] at iv iu ifr
    rw [← hX] at tx text
    have lv := len_flat (G n) VT 48 lVT
    have lu := len_flat (G n) TH 64 lTH
    have t1 : Has sx (x + X) (plain m keys) := text.1.keep sz_sx fun p _ _ => ifr p (by omega)
    vc_call (fun (p : Nat) (e : p = x + X) => cover_run O T y P.i w (plain m keys) sx sk th _ _ p _ me rfl rfl (by omega) bK ht (e ▸ t1) tl bS (by omega))
    vc
    obtain ⟨c1, c2, c3, c4⟩ := h_j_cover
    rw [← hX] at c3 c4 ⊢
    rw [ik] at c3
    have lz : (xorB (plain m keys) ((o.ro (.key (sumOf ((G n).map EX)) (.stream y P.i w))).take (plain m keys).length)).length =
      (plain m keys).length := by simp [xorB, len_take]
    have lh : ((G n).flatMap VT ++ if hh = true then (G n).flatMap TH else []).length = X := by
      rw [List.length_append, eX, lv, hg]; split <;> simp [lu]
    have ls := (List.length_append ..).trans (congr (congrArg HAdd.hAdd lh) lz)
    refine ⟨by omega, c2, Has.append.2 ⟨Has.append.2 ⟨iv.keep c1 fun p _ _ => c4 p (by omega), ?_⟩, lh ▸ c3⟩, ls, fun p hp => ?_, ik, by omega, bK⟩
    · split
      · next e =>
        rw [if_pos e] at eX
        rw [lv, ← hg]
        exact (iu (hB.trans e)).keep c1 fun p _ _ => c4 p (by omega)
      · exact ⟨by rw [lv]; simp; omega, by simp [cut]⟩
    · rw [ls] at hp
      rw [c4 p (by omega), ifr p (by omega)]
theorem j_cover.spec {o : Ops} (T : Tied O o) (y : Y) (i : Place) (w : Wt) (text : Bytes) (sx sk th : Vec) (x : Nat)
    (hk : sk.size = 48 ∧ Bnd sk 256) (hh : th.toList = bytesOf y) (ht : Has sx x text ∧ text.length ≤ 2 ^ 25) (bs : Bnd sx 256) (hs : sx.size < 2 ^ 40) :
    j_cover.Does O [i.val, wtByte w, x, text.length] [sx, sk, th] fun _ out => (out 0).size = sx.size ∧ Bnd (out 0) 256 ∧
      Has (out 0) x (xorB text ((o.ro (.key sk.toList (.stream y i w))).take text.length)) ∧ ∀ k, k < x ∨ x + text.length ≤ k → rd (out 0) k = rd sx k :=
  cover_run O T y i w text sx sk th _ _ x _ rfl rfl rfl hk.1 hk.2 hh ht.1 ht.2 bs hs
end Threshold.JPf
