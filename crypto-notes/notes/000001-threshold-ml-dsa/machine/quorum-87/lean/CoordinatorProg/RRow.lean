import CoordinatorProg.RRowA
import CoordinatorProg.RSeal
/-! Keys and key polynomials. -/
namespace Threshold.RPf
open E2E hiding Vec Head PartySlot
open MM hiding upd
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.JPf Threshold.JCode Threshold.Code Classical
open Threshold.Pf (Coefs IsA IsC Tern)
variable (O : Oracle) {o : Ops} {s : Sheet} {D : PhaseCoord} {h : PartySlot} {pub sec hd st cb pc ks sig a b m x out : Vec} {i u j k l : Nat}
variable (T : Tied O o) (H : Hd o s hd)
include T H
theorem opens_spec {v : Place} {F : List FP} (g : Sat s v h a) (e : h.keys.length = j ∧ j < 2) (b0 : (val D (2 + j) 0).headD 0 = 0)
    (hx : IsV x 10 fun e => (h.keys.getLastD []).getD e 0 + F.getD e 0) : r_opens.Does O [j] [a, hd, x] fun r out =>
      r = (tryKey o s D h j F).isSome.toNat ∧ Sat s v ((tryKey o s D h j F).getD h) (out 0) := by
  obtain ⟨-, z1, z2, -, z3, -⟩ := H.sizes
  have z4 := z3 (j + 1) (by omega)
  have sh := H.size
  have sa := g.data.size
  have ba := g.bnd
  have j2 := e.2
  have kx := rr_isv hx
  have sx := hx.size
  unfold tryKey
  rw [if_pos b0]
  dsimp only
  generalize tab 10 _ = κ at kx ⊢
  vc_start
  vc_call part_spec O H
  vc_call j_lenp.spec O c (by omega)
  vc_call partat_spec O H (j := j + 1) (by omega)
  subst h_r_part h_j_lenp h_r_partat
  vc_step 2
  have m3 := g.data.m3.slab (c := s.partAt (j + 1)) (e := 64 + lenP s.part) (by omega) (by omega)
  rw [← hy] at m3
  have sz : (slice a y (64 + lenP s.part)).size = 64 + lenP s.part := size_slice (by omega)
  vc_call shut_spec O T (s := slice a y (64 + lenP s.part)) (a := 248 - 2 * j) ⟨by omega, ba.slice⟩ kx (by omega)
  obtain ⟨-, bt, et⟩ := h_j_shut
  have eu : t'.toList = under o (partPt (j + 1) κ) (slab h.m3 (s.partAt (j + 1)) (64 + lenP s.part)) := by
    rw [et, ← m3, under, length_toList', show 248 - 2 * j = 250 - 2 * (j + 1) by omega]; rfl
  have e1 : (slice t' 64 (lenP s.part)).toList = t'.toList.drop 64 := by
    rw [toList_slice, List.take_of_length_le (by rw [List.length_drop, length_toList']; omega)]
  have s1 : (slice t' 64 (lenP s.part)).size = lenZ Fields.P s.part := by rw [lenZ_P]; exact size_slice (by omega)
  clear et
  vc_call nil_spec O (a := slice t' 0 64) bt.slice
  rw [size_slice (by omega), toList_slice_zero] at h_r_nil
  vc_split
  · have z := bit_eq_one.1 (h_r_nil ▸ hc)
    vc_call fun z h => st_spec O Md.P (s := z) kx.2 h (by decide)
    have g1 := rr_key H g ⟨e.1, by omega⟩ kx.1 h_j_st
    vc_step 1
    vc_call valid_spec O Md.P s1 bt.slice (by omega)
    vc_split
    · obtain ⟨γ, q1, q2⟩ := bit_eq_one.1 (h_j_valid ▸ hc)
      vc_call fun z h b => unpackw_spec O Md.P (a := z) (l := γ) h b s1 (by omega) (q2 ▸ List.prefix_refl _) (by omega)
      vc
      rw [e1, encZ_P] at q2
      rw [← eu, if_neg (not_not_intro z), ← q2, rr_vals q1]
      exact ⟨hc_0, rr_part H g1 j2 q1 h_j_unpackw⟩
    · vc
      have q : valsRead s.part (t'.toList.drop 64) = none := dif_neg fun ⟨γ, q1, q2⟩ => hc (h_j_valid.trans (bit_pos ⟨γ, q1, by rw [e1, encZ_P, q2]⟩))
      rw [← eu, if_neg (not_not_intro z), q]
      exact ⟨hc_0, g1.name H⟩
  · vc
    have z : t'.toList.take 64 ≠ Out.zeros 64 := fun z => hc (h_r_nil.trans (bit_pos z))
    rw [← eu, if_pos z]
    exact ⟨h_r_nil.trans (bit_neg z), g⟩
theorem turns_spec {v : Place} {F : List FP} (g : Sat s v h a) (e : h.keys.length = j ∧ j < 3) (b0 : (val D (2 + j) 0).headD 0 ≠ 0)
    (hg : k = D.chalIx ∧ k ≤ 8) (hx : IsV x 10 fun e => (h.keys.getLastD []).getD e 0 + F.getD e 0) : r_turns.Does O [j, k] [a, hd, x] fun r out =>
      r = (tryKey o s D h j F).isSome.toNat ∧ Sat s v ((tryKey o s D h j F).getD h) (out 0) := by
  obtain ⟨-, -, -, -, -, z3⟩ := H.sizes
  obtain ⟨rfl, g8⟩ := hg
  have l6 := g.ok.lk
  have z4 := (z3 _ _ l6 g8).2
  have sh := H.size
  have sa := g.data.size
  have ba := g.bnd
  have j3 := e.2
  have e3 := g.flags.nums.2.2.2.1
  have kx := rr_isv hx
  have sx := hx.size
  unfold tryKey
  rw [if_neg b0]
  generalize tab 10 _ = κ at kx ⊢
  have la := lockat_spec O H l6 g8
  vc_start
  vc_step 1
  rw [e3] at hlk
  subst hlk
  vc_call la
  subst h_r_lockat
  vc_step 2
  have m3 := g.data.m3.slab (c := s.encRespAt h.lk D.chalIx) (e := 64) (by omega) (by omega)
  have m4 := g.data.m3.slab (c := s.encRespAt h.lk D.chalIx) (e := 5440) (by omega) (by omega)
  rw [← hy] at m3 m4
  have sz : (slice a y 64).size = 64 := size_slice (by omega)
  vc_call shut_spec O T (s := slice a y 64) (a := 254 - D.chalIx) ⟨by omega, ba.slice⟩ kx (by omega)
  obtain ⟨-, bt, et⟩ := h_j_shut
  vc_call nil_spec O bt
  have eu : t'.toList = under o (encRespPt D.chalIx κ) (slab h.m3 (s.encRespAt h.lk D.chalIx) 64) := by
    rw [et, ← m3, under, length_toList', sz]; rfl
  rw [sz_t'] at h_r_nil
  have tb : h.lk.testBit D.chalIx = true ↔ h.lk / 2 ^ D.chalIx % 2 = 1 := by rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
  clear et
  vc_split
  · have z := bit_eq_one.1 (h_r_nil ▸ hc)
    vc_call fun z h => st_spec O Md.P (s := z) kx.2 h (by decide)
    have g1 := rr_key H g e kx.1 h_j_st
    vc_step 1
    vc_split
    · vc_step 1
      vc_call content_spec O H T (D := D) (x := slice a y 5440) g1 ⟨size_slice (by omega), ba.slice⟩ ⟨rfl, g8⟩
      vc
      rw [← eu, if_neg (not_not_intro z), if_pos (tb.2 hc), ← m4]
      exact ⟨hc_0, h_r_content⟩
    · vc
      rw [← eu, if_neg (not_not_intro z), if_neg fun q => hc (tb.1 q)]
      exact ⟨hc_0, g1⟩
  · vc
    have z : t'.toList ≠ Out.zeros 64 := fun z => hc (h_r_nil.trans (bit_pos z))
    rw [← eu, if_pos z]
    exact ⟨h_r_nil.trans (bit_neg z), g⟩
variable (S : PartySlots s D sec) (L : Lists s D cb) (hl : l < s.S.length) (hj : j < 3 ∧ ((val D (2 + j) 0).headD 0 = 0 → j < 2)) (hg : k = D.chalIx ∧ k ≤ 8)
include S L hl hj hg
theorem go_spec {X : List Place} {P : Place → Prop} {lim need : Nat} (hm : m.size = 128) (M : Mk s m 0 P) (e : X = (s.S.filter (P ·)).take lim)
    (c : (D.partySlot (s.at l)).keys.length = j) : r_go.Does O [l, j, lim, need, k] [sec, cb, hd, m] fun r out =>
      let y := (decode ptP (2 * s.f) need 10 X (point s D (s.at l) j)).bind fun c => tryKey o s D (D.partySlot (s.at l)) j (c 0)
      r = y.isSome.toNat ∧ PartySlots s (D.put (s.at l) (y.getD (D.partySlot (s.at l)))) (out 0) := by
  have sh := H.size
  have w := H.ok.2.2.1
  have ss := S.1
  have bs := S.2.1
  have sc := L.1
  have bc := L.2.1
  have j3 := hj.1
  have g := S.2.2 l hl
  have ky := g.key.1
  rw [c, ← partySlot_slice (by omega), ← Nat.add_assoc] at ky
  have hv := L.head H j3 (u := 0) (Nat.zero_le _)
  rw [ptAt, if_pos rfl, Nat.mul_zero, Nat.add_zero] at hv
  dsimp only
  vc_start
  vc_call fun z h => cand_spec O H S hl j3 L (x := z) (need := need) h hm M e
  cases hd' : decode ptP (2 * s.f) need 10 X (point s D (s.at l) j) with
  | none =>
    rw [hd'] at h_r_cand
    vc_split
    · omega
    · vc
      exact ⟨h_r_cand, by rw [Option.bind_none, Option.getD_none, put_same]; exact S⟩
  | some γ =>
    rw [hd'] at h_r_cand
    obtain ⟨r1, r2⟩ := h_r_cand
    vc_split
    · vc_call fun z h => ld_spec O Md.P (a := z) h ky bs.slice (by decide)
      vc_call vadd_spec O Md.P h_j_ld r2
      have hx : IsV x 10 fun e => ((D.partySlot (s.at l)).keys.getLastD []).getD e 0 + (γ 0).getD e 0 :=
        h_j_vadd.congr fun t ht => by rw [PartySlot.key, rp_tab _ _ ht]
      vc_step 1
      rw [hv] at h_load64
      vc_split
      · have b0 : (val D (2 + j) 0).headD 0 = 0 := val_inj (by rw [← h_load64.1, hc, Zp.val_zero])
        have key := opens_spec O T H g ⟨c, hj.2 b0⟩ b0 hx
        unfold partySlotOf at key
        vc_call key
        vc
        exact ⟨h_r_opens.1, S.splice H hl h_r_opens.2⟩
      · have b0 : (val D (2 + j) 0).headD 0 ≠ 0 := fun z => hc (by rw [h_load64.1, z, Zp.val_zero])
        have key := turns_spec O T H g ⟨c, j3⟩ b0 hg hx
        unfold partySlotOf at key
        vc_call key
        vc
        exact ⟨h_r_turns.1, S.splice H hl h_r_turns.2⟩
    · omega
theorem row_spec : r_row.Does O [j, l, k] [sec, cb, hd] fun _ out => PartySlots s (row o s D j (s.at l)) (out 0) := by
  have sh := H.size
  have bh := H.bnd
  have e2 := H.nums.2.2.1
  obtain ⟨-, f2, w, -⟩ := H.ok
  have ss := S.1
  have bs := S.2.1
  have sc := L.1
  have j3 := hj.1
  have e11 : rd sec (262144 * l + 11) = (D.partySlot (s.at l)).keys.length := (partySlot_rd (by decide)).trans (S.2.2 l hl).flags.nums.2.2.2.2.2
  have fl : ∀ (p : Place → Bool) (P : Place → Prop) (n : Nat), (∀ u, p u = true ↔ P u) → (s.S.filter p).take n = (s.S.filter (P ·)).take n :=
    fun p P n e => by rw [List.filter_congr fun u _ => Bool.eq_iff_iff.2 ((e u).trans decide_eq_true_iff.symm)]
  have all : ∀ p : Place → Bool, s.S.filter p = (s.S.filter p).take 128 := fun p =>
    (List.take_of_length_le (Nat.le_trans (List.length_filter_le ..) w)).symm
  unfold row
  dsimp only
  generalize hZ : (s.S.filter fun u => u = s.at l ∨ (D.partySlot (s.at l)).pass j u = true) = Z
  vc_start
  vc_step 1
  have ed : d = 2 * s.f := by omega
  vc_call has_spec O H S (k := 2 + j) (by omega) hl
  vc_split
  · have c1 := bit_eq_one.1 (h_r_has ▸ hc.1)
    have c2 := e11.symm.trans hc.2
    vc_call points_spec O H S hl j3 (m := Lang.zeros 128) (k := 0) ⟨size_zeros, Bnd.zeros (by decide)⟩ (by decide)
    obtain ⟨b1, m1, n1⟩ := h_r_points
    have z1 : c = Z.length := by rw [n1, ← hZ]; exact congrArg _ (List.filter_congr fun u _ => by simp)
    vc_split
    · vc_call go_spec O T H S L hl hj hg (X := Z) (lim := 128) (need := c) sz_m m1 (by rw [← hZ, all]; exact fl _ _ _ fun u => by simp) c2
      obtain ⟨r1, r2⟩ := h_r_go
      rw [z1] at r1 r2
      generalize hy : Option.bind _ _ = y at r1 r2
      vc_split
      · vc
        rw [if_neg (not_not_intro ⟨c1, c2⟩), if_pos (by omega)]
        cases y with
        | none => rw [Option.getD_none, put_same] at r2; exact r2.name H hl
        | some y => rw [hc] at r1; cases r1
      · vc
        rw [if_neg (not_not_intro ⟨c1, c2⟩), if_pos (by omega)]
        cases y with
        | none => exact absurd r1 hc
        | some y => exact r2
    · have nz : ¬ 2 * s.f < Z.length := by omega
      vc_call points_spec O H S hl j3 (k := 1) ⟨sz_m, b1⟩ (by decide)
      obtain ⟨b2, m2, -⟩ := h_r_points
      vc_call go_spec O T H S L hl hj hg (X := (points s D (s.at l) j).take (d + 1)) (lim := d + 1) (need := 0) sz_m m2 (fl _ _ _ fun u => by simp) c2
      obtain ⟨r1, r2⟩ := h_r_go
      rw [ed] at r1 r2
      generalize hy : Option.bind _ _ = y at r1 r2
      vc_split
      · cases y with
        | some y => rw [hc] at r1; cases r1
        | none =>
          rw [Option.getD_none, put_same] at r2
          vc_call go_spec O T H r2 L hl hj hg (X := points s_0 D (s_0.at l) j) (lim := 128) (need := 0) sz_m m2 (by rw [points, all]; exact fl _ _ _ fun u => by simp) c2
          vc
          rw [if_neg (not_not_intro ⟨c1, c2⟩), if_neg nz, Option.none_or]
          exact h_r_go.2
      · vc
        rw [if_neg (not_not_intro ⟨c1, c2⟩), if_neg nz]
        cases y with
        | none => exact absurd r1 hc
        | some y => exact r2
  · vc
    rw [if_pos fun z => hc ⟨h_r_has.trans (bit_pos z.1), e11.trans z.2⟩]
    exact S
end Threshold.RPf
