import CoordinatorProg.RSealB
/-! Seals and encrypted shares of the response. -/
namespace Threshold.RPf
open E2E hiding Vec Head PartySlot
open MM hiding upd
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.JPf Threshold.JCode Threshold.Code Classical
open Threshold.Pf (Coefs IsA IsC Tern)
variable (O : Oracle) {o : Ops} {s : Sheet} {D : PhaseCoord} {h : PartySlot} {pub sec hd st cb pc ks sig a b m x out : Vec} {i u j k l : Nat}

variable (H : Hd o s hd)
include H
open Seal in
theorem unlock_spec (T : Tied O o) (g : Sat s (s.at i) h a) (hx : x.size = 64 ∧ Bnd x 256) (hi : i < s.S.length) :
    r_unlock.Does O [i] [a, hd, x] fun r out => r = (unlock o s h (s.at i) x.toList).isSome.toNat ∧
      Sat s (s.at i) ((unlock o s h (s.at i) x.toList).getD h) (out 0) := by
  obtain ⟨-, -, -, -, n4, -, -⟩ := H.nums
  have sh := H.size
  have bh := H.bnd
  have w := H.ok
  have sa := g.data.size
  have ba := g.bnd
  have sx := hx.1
  have f9 := g.flags.have'.1
  obtain ⟨F, hF⟩ : ∃ F, F = (o.ro (.key x.toList (.stream (s.th1 o) (s.at i) none))).byte := ⟨_, rfl⟩
  have blk : ∀ b n, b < 2 → n ≤ 4096 → stream O .cshake ([82, b, 0] ++ (x.toList ++ ((slice hd 128 64).toList ++ [rd hd (384 + i), 2]))) n =
      tab n fun t => F (4096 * b + t) := fun b n hb hn => by
    rw [hF, ← Tied.block T (c := .key x.toList (.stream (s.th1 o) (s.at i) none)) (octs_of sx hx.2) rfl (by omega) hn, H.ys.2.1, H.place i hi]
    congr 1
    simp [input, encKeyed, le2 (show b < 8192 by omega), wtByte]
    omega
  vc_start
  vc
  vc_split
  · vc
    obtain ⟨c, ec⟩ : ∃ c, h.m1 = some c := by cases c : h.m1 <;> simp_all
    have lc := g_0.ok.m1 c ec
    have e3 : (slice (wr (wr (wr (Lang.zeros 5) 0 82) 3 (rd hd (384 + i))) 4 2) 3 2).toList = [rd hd (384 + i), 2] := by
      rw [slice2 (by simp)]; simp [rd_wr]
    rw [e3, show (slice (wr (Lang.zeros 5) 0 82) 0 3).toList = [82, 0, 0] by rw [slice3 (by simp)]; simp [rd_wr], blk 0 _ (by decide) (by decide)] at xof_z'_0
    rw [e3, show (slice (wr (wr (wr (wr (Lang.zeros 5) 0 82) 3 (rd hd (384 + i))) 4 2) 1 1) 0 3).toList = [82, 1, 0] by
      rw [slice3 (by simp)]; simp [rd_wr], blk 1 _ (by decide) (by decide)] at xof_z'
    have z0 : ∀ t, t < 4224 → rd (splice (splice (Lang.zeros 4224) 0 z'_0) 4096 z') t = F t := fun t ht => by
      by_cases c : t < 4096
      · rw [rd_splice_out (by omega), rd_splice_in (by omega) (by omega) (by rw [size_zeros]; omega), rd_of_toList xof_z'_0, getD_tab _ (by omega)]
        exact congrArg F (by omega)
      · rw [rd_splice_in (by omega) (by omega) (by rw [size_splice, size_zeros]; omega), rd_of_toList xof_z', getD_tab _ (by omega)]
        exact congrArg F (by omega)
    have zb : Bnd (splice (splice (Lang.zeros 4224) 0 z'_0) 4096 z') 256 := ((Bnd.zeros (by decide)).splice bnd_z'_0).splice bnd_z'
    have zs : (splice (splice (Lang.zeros 4224) 0 z'_0) 4096 z').size = 4224 := by rw [size_splice, size_splice, size_zeros]
    generalize splice (splice (Lang.zeros 4224) 0 z'_0) 4096 z' = Z at z0 zb zs ⊢
    clear xof_z' xof_z'_0 blk e3
    vc_for Bnd z 256 ∧ Fill z z₀ (fun t => rd z₀ t ^^^ rd a (118784 + 64 * g + t)) k
    · exact ⟨zb, Fill.start⟩
    · obtain ⟨j1, j2⟩ := inv
      have b3 := xor_lt (j1 k) (ba (118784 + 64 * g + k))
      vc
      exact ⟨j1.wr b3, j2.wr (by omega) (by rw [j2.here])⟩
    obtain ⟨bz, fz⟩ := inv
    have eg : s.S.length - 1 = g := by omega
    have et : xorB (c.drop (64 * g)) ((o.ro (.key x.toList (.stream (s.th1 o) (s.at i) none))).take (c.drop (64 * g)).length) =
        (slice z 0 (32 * g + 109)).toList := by
      have l : (c.drop (64 * g)).length = 32 * g + 109 := by rw [List.length_drop]; omega
      have e : c.drop (64 * g) = (List.range (32 * g + 109)).map fun t => rd a (118784 + 64 * g + t) := by
        refine List.ext_getElem (by simp [l]) fun t h1 h2 => ?_
        have p := g_0.data.m1 (64 * g + t) (by omega)
        rw [ec, Option.getD_some, ← Nat.add_assoc] at p
        rw [List.getElem_map, List.getElem_range, p, List.getElem_drop, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl
      rw [l, toList_slice_map (by omega), e, Big.take, ← hF, xorB, tab, List.zipWith_map, List.zipWith_self]
      refine List.map_congr_left fun t ht => ?_
      have := List.mem_range.1 ht
      rw [Nat.zero_add, fz.on this, z0 t (by omega), Nat.xor_comm]
    have c1 : (slice z 0 (32 * g + 109)).toList.take 64 = (slice z 0 64).toList := by rw [← toList_slice_zero, slice_slice (by omega)]
    have c2 : cut (slice z 0 (32 * g + 109)).toList 64 45 = (slice z 64 45).toList := by rw [cut, ← toList_slice, slice_slice (by omega)]
    have c3 : (slice z 0 (32 * g + 109)).toList.drop 109 = (slice z 109 (32 * g)).toList := by
      rw [Nat.add_comm, toList_slice_add, List.drop_left' (by rw [length_toList', size_slice (by omega)])]
    have s48 : (slice z 0 64).size = 64 := size_slice (by omega)
    have u : unlock o s h (s.at i) x.toList = if (slice z 0 64).toList ≠ Out.zeros 64 then none else some (match valsRead 10 (slice z 64 45).toList with
        | some e => { h with sum := some x.toList, ent := upd h.ent 0 (some e), tags := upd h.tags 0 (slice z 109 (32 * g)).toList }
        | none => { h with sum := some x.toList, named := true }) := by
      unfold unlock
      dsimp only
      rw [show h.m1.getD [] = c by rw [ec]; rfl, eg, et, c1, c2, c3]
      rfl
    rw [u]
    clear u et c1 c2 c3 fz z0
    vc_call nil_spec O bz.slice
    rw [s48] at h_r_nil
    vc_split
    · have p := sl_sum H g_0 hx
      have nz := bit_eq_one.1 (h_r_nil ▸ hc)
      vc_step 2
      vc_call sl_validP O (a := slice z 64 45) 10 (size_slice (by omega)) bz.slice (by decide)
      cases ev : valsRead 10 (slice z 64 45).toList with
      | none =>
        have := bit_neg (sl_none ev)
        vc_split
        · omega
        · vc
          rw [if_neg (not_not_intro nz)]
          exact ⟨(by omega : _ = 1), p.name H⟩
      | some e =>
        obtain ⟨v1, v2⟩ := sl_vals ev
        have : bit (∃ l : List FP, l.length = 10 ∧ encZ l = (slice z 64 45).toList) = 1 := bit_pos ⟨e, v1, (encZ_P e).trans v2⟩
        vc_split
        · vc_call sl_unpackP O (a := slice a 2560 80) ⟨v1, v2⟩ (size_slice (by omega)) ba.slice (by decide)
          vc
          rw [if_neg (not_not_intro nz)]
          exact ⟨(by omega : _ = 1), sl_seed H p v1 h_j_unpackw ⟨by rw [size_slice (by omega), eg], bz.slice⟩⟩
        · omega
    · vc
      have nz : (slice z 0 64).toList ≠ Out.zeros 64 := fun c => hc (h_r_nil.trans (bit_pos c))
      rw [if_pos nz]
      exact ⟨h_r_nil.trans (bit_neg nz), g_0⟩
  · vc
    have e : h.m1 = none := by cases c : h.m1 <;> simp_all
    have u : unlock o s h (s.at i) x.toList = none := by unfold unlock; rw [e]; exact if_pos (by simp [xorB, Out.zeros])
    rw [u]
    exact ⟨rfl, g⟩
theorem content_spec (T : Tied O o) {v : Place} (g : Sat s v h a) (hx : x.size = 5440 ∧ Bnd x 256) (hg : k = D.chalIx ∧ k ≤ 8) :
    r_content.Does O [k] [a, x] fun _ out => Sat s v (content o D h x.toList) (out 0) := by
  have sa := g.data.size
  have ba := g.bnd
  have sx := hx.1
  have f := g.flags.nums.2.2.2.2.2
  have k3 := g.ok.keys.1
  have ky := g.key
  rw [← f] at ky k3
  vc_start
  vc_call ld_spec O Md.P size_zeros ky.1 ba.slice (by decide)
  vc_call shut_spec O T ⟨by omega, hx.2⟩ ⟨ky.2, h_j_ld⟩ (by omega)
  obtain ⟨-, bt, et⟩ := h_j_shut
  have u : (under o (encRespPt D.chalIx h.key) x.toList).drop 64 = (slice t 64 5376).toList := by
    have : under o (encRespPt D.chalIx h.key) x.toList = t.toList := by
      rw [et, under, xorB, length_toList', sx, tab, tab]
      refine congrArg (fun l => List.zipWith _ _ (List.flatMap _ l)) (List.map_congr_left fun c hc => ?_)
      have : c < 85 := List.mem_range.1 hc
      rw [encRespPt, ← hg.1, show c / 256 = 0 by omega, show c % 256 = c by omega]; rfl
    rw [this, toList_slice, List.take_of_length_le (by rw [List.length_drop, length_toList']; omega)]
  unfold content
  rw [u]
  clear u et
  vc_call sl_validQ O (a := slice t 64 5376) 1792 (size_slice (by omega)) bt.slice (by decide)
  unfold Out.readQ
  vc_split
  · obtain ⟨y, y1, y2⟩ := bit_eq_one.1 (h_j_valid ▸ hc)
    have ex : ∃ y : List Fq, y.length = 1792 ∧ encQ y = (slice t 64 5376).toList := ⟨y, y1, (encZ_Q y).symm.trans y2⟩
    rw [dif_pos ex]
    obtain ⟨v1, v2⟩ := choose_spec ex
    generalize choose ex = e at v1 v2
    vc_call sl_unpackQ O (a := slice a 131584 14336) ⟨v1, v2⟩ (size_slice (by omega)) ba.slice (by decide)
    vc
    exact sl_z H g v1 h_j_unpackw
  · rw [dif_neg fun ⟨y, y1, y2⟩ => hc (h_j_valid.trans (bit_pos ⟨y, y1, (encZ_Q y).trans y2⟩))]
    vc
    exact g.name H
theorem peel_spec (T : Tied O o) (S : PartySlots s D sec) (hi : i < s.S.length) :
    r_peel.Does O [i] [sec, hd] fun _ out => PartySlots s (peel o s D (s.at i)) (out 0) := by
  have sh := H.size
  have w := H.ok.2.2.1
  have ss := S.1
  have bs := S.2.1
  have g := S.2.2 i hi
  have f : rd sec (262144 * i + 9) = 1 ∧ rd sec (262144 * i + 10) = 0 ∧ rd sec (262144 * i + 5) = 0 ↔
      (D.partySlot (s.at i)).m1.isSome ∧ (D.partySlot (s.at i)).sum = none ∧ ¬ (D.partySlot (s.at i)).named := by
    rw [partySlot_rd (by decide), partySlot_rd (by decide), partySlot_rd (by decide), g.flags.have'.1, g.flags.have'.2.1, g.flags.bits.1]
    cases (D.partySlot (s.at i)).m1 <;> cases (D.partySlot (s.at i)).sum <;> cases (D.partySlot (s.at i)).named <;> simp
  unfold peel
  dsimp only
  vc_start
  vc_split
  · have c := f.1 ⟨hc.1.1, hc.1.2, hc.2⟩
    vc_call sumu_spec O H S size_zeros hi
    obtain ⟨u1, u2, u3, u4⟩ := h_r_sumu
    vc_split
    · vc_call unlock_spec O H T (a := slice sec (262144 * i) 262144) g ⟨u1, u2⟩ hi
      vc
      rw [if_pos ⟨c.1, c.2.1, c.2.2, bit_eq_one.1 (u4 ▸ hc)⟩, ← u3]
      exact S.splice H hi h_r_unlock.2
    · vc
      rw [if_neg fun c => hc (u4.trans (bit_pos c.2.2.2))]
      exact S
  · vc
    rw [if_neg fun c => hc (let y := f.2 ⟨c.1, c.2.1, c.2.2.1⟩; ⟨⟨y.1, y.2.1⟩, y.2.2⟩)]
    exact S
end Threshold.RPf
