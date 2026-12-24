import CoordinatorProg.RUnsealA
/-! The answer to unseal. -/
namespace Threshold.RPf
open E2E hiding Vec Head PartySlot
open MM hiding upd
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.JPf Threshold.JCode Threshold.Code Classical
open Threshold.Pf (Coefs IsA IsC Tern)
variable (O : Oracle) {o : Ops} {s : Sheet} {D : PhaseCoord} {h : PartySlot} {pub sec hd st cb pc ks sig a b m x out : Vec} {i u j k l : Nat}

variable (H : Hd o s hd)
include H
theorem unsealed_spec (T : Tied O o) (g : Sat s (s.at i) h a) (bb : Bnd b 256) (hx : x.size = 64 ∧ Bnd x 256 ∧ x.toList = sumU s D (s.at i))
    (hi : i < s.S.length) : r_unsealed.Does O [i] [a, hd, b, x] fun _ out => Sat s (s.at i) (unsealed o s D h (s.at i) b.toList) (out 0) := by
  obtain ⟨-, -, -, -, n4, -, -⟩ := H.nums
  have sh := H.size
  have bh := H.bnd
  have w := H.ok.2.2.1
  have sa := g.data.size
  have ba := g.bnd
  obtain ⟨sx, bx, ex⟩ := hx
  obtain ⟨V, hV⟩ : ∃ V, V = inMask b.toList 0 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : Prop, C = ((b.size = 16 ∨ b.size = 80) ∧ V ⊆ s.peers (s.at i) ∧ (b.size = 80 ↔ s.Wide (s.at i) (· ∈ V))) := ⟨_, rfl⟩
  have u : unsealed o s D h (s.at i) b.toList = if ¬ C then h.name else if b.size = 16 then un_deny V h.gave h
      else if (∀ j ∈ s.bound (s.at i), j ∈ V ∧ h.gave j = true) ∧ b.toList.drop 16 ≠ x.toList then h.name else match h.sum with
        | some y => if b.toList.drop 16 = y then un_deny V h.gave h else h.name
        | none => ((unlock o s h (s.at i) (b.toList.drop 16)).map (un_deny V h.gave)).getD h.name := by
    rw [← (un_unlock ..).1, hC, hV, ex, ← length_toList']
    unfold unsealed
    dsimp only
    congr
  generalize unsealed o s D h (s.at i) b.toList = R at u ⊢
  generalize eh : h = h0 at g u
  clear eh
  vc_start; vc
  vc_cut go = bit C ∧ v.size = 128 ∧ (C → Mk s v 0 (· ∈ V))
  · vc_split
    · have e : inMask (slice b 0 16).toList 0 = V := by
        rw [hV]
        exact mask_slice (a := b) (y := 0) (z := 0) ⟨by rw [length_toList']; omega, by rw [cut, List.drop_zero, List.take_length]⟩
          (by rw [length_toList']; omega)
      vc_call marked_spec O H rfl ⟨size_slice (by omega), bb.slice⟩ hi
      rw [e] at h_r_marked
      obtain ⟨m1, m2, m3, m4⟩ := h_r_marked
      vc_call wide_spec O H m1 m3 hi
      vc
      refine ⟨?_, m1, fun _ => m3⟩
      rw [hgo, m4, h_r_wide, @mk_and _ _ _ _ (propDecidable _), hC]
      refine un_same ⟨fun c => ⟨hc, c.1, ?_⟩, fun c => ⟨c.2.1, bit_congr c.2.2.symm⟩⟩
      exact ⟨fun z => bit_eq_one.1 (c.2.trans (bit_pos z)), fun z => bit_eq_one.1 (c.2.symm.trans (bit_pos z))⟩
    · vc
      exact ⟨(bit_neg fun c => hc (hC ▸ c).1).symm, size_zeros, fun c => absurd (hC ▸ c).1 hc⟩
  obtain ⟨c1, c2, c3⟩ := hcut
  vc_cut ∃ y, Sat s (s.at i) y h ∧ (go = 1 → C ∧ R = un_deny V y.gave y) ∧ (go ≠ 1 → R = y.name)
  · vc_split
    · have c := bit_eq_one.1 (c1 ▸ hc.1)
      have s64 := hc.2
      have eb : b.toList.drop 16 = (slice b 16 64).toList := by
        rw [toList_slice, List.take_of_length_le (by rw [List.length_drop, length_toList']; omega)]
      have sb : (slice b 16 64).size = 64 := size_slice (by omega)
      rw [if_neg (not_not_intro c), if_neg (by omega), eb] at u
      vc_call covers_spec O H (G := (h0.gave · = true)) (x := slice a 128 128) ⟨c2, size_slice (by omega)⟩ (c3 c)
        (fun u hu => by rw [Nat.zero_add, rd_slice_lt (by omega)]; exact g.data.gave u hu) hi
      vc_call same.spec O _ _ (sb.trans sx.symm) bb.slice bx
      vc_split
      · vc
        refine ⟨h0, g, nofun, fun _ => ?_⟩
        rw [u, if_pos ⟨(un_one h_r_covers).1 hc.1, fun z => by
          have := h_same.trans (bit_pos (Array.toList_inj.1 z)); omega⟩]
      · rw [if_neg fun z => hc ⟨(un_one h_r_covers).2 (And.left z), h_same.trans (bit_neg fun e => absurd (congrArg Array.toList e) (And.right z))⟩] at u
        have f := g.flags.have'.2.1
        cases es : h0.sum with
        | some y =>
          rw [es] at u f
          have ey : (slice a 2048 64).toList = y := by
            have l := g.ok.sum y es
            have p := g.data.sum
            rw [es] at p
            exact toList_of_rd (by rw [size_slice (by omega), l]) fun t ht => by
              rw [size_slice (by omega)] at ht; rw [rd_slice_lt ht]; exact p t ht
          vc_split
          · vc_call same.spec O _ (slice a 2048 64) (sb.trans (size_slice (by omega)).symm) bb.slice ba.slice
            vc
            refine ⟨h0, g, fun e => ⟨c, ?_⟩, fun e => ?_⟩
            · exact u.trans (if_pos (by rw [← ey, (un_one h_same).1 e]))
            · exact u.trans (if_neg fun z => e (h_same.trans (bit_pos (Array.toList_inj.1 (z.trans ey.symm)))))
          · exact absurd f hc
        | none =>
          rw [es] at u f
          vc_split
          · exact absurd (f.symm.trans hc) (by decide)
          · vc_call unlock_spec O H T g ⟨sb, bb.slice⟩ hi
            obtain ⟨r1, r2⟩ := h_r_unlock
            have k := (un_unlock (o := o) (s := s) (h := h0) V h0.gave (s.at i) (slice b 16 64).toList).2
            vc
            cases eu : unlock o s h0 (s.at i) (slice b 16 64).toList with
            | none =>
              rw [eu] at u r1 r2
              exact ⟨h0, r2, fun e => absurd (r1.symm.trans e) (by decide), fun _ => u⟩
            | some y =>
              rw [eu] at u r1 r2
              exact ⟨y, r2, fun _ => ⟨c, by rw [k y eu]; exact u⟩, fun e => absurd r1 e⟩
    · vc
      refine ⟨h0, g, fun e => ?_, fun e => ?_⟩
      · have c := bit_eq_one.1 (c1 ▸ e)
        rw [u, if_neg (not_not_intro c), if_pos ((hC ▸ c).1.resolve_right fun z => hc ⟨e, z⟩)]
        exact ⟨c, rfl⟩
      · rw [u, if_pos fun c => e (c1.trans (bit_pos c))]
  obtain ⟨y, y1, y2, y3⟩ := hcut
  vc_split
  · obtain ⟨c, e⟩ := y2 hc
    have mv := c3 c
    have y0 := y1
    generalize eh : h = A at y0
    have sA := y0.data.size
    clear u hC
    vc_for Bnd h 256 ∧ (∀ z, z < 256 ∨ 256 + k ≤ z → rd h z = rd A z) ∧
      ∀ u, u < k → rd h (256 + u) = bit ((un_deny V y.gave y).said 0 (s.at u) = true)
    · exact ⟨y0.bnd, fun _ _ => rfl, nofun⟩
    · obtain ⟨j1, j2, j3⟩ := inv
      have hk : k < s.S.length := by omega
      have q : rd h (256 + k) ||| (rd h (128 + k) &&& (rd v k ^^^ 1)) = bit ((un_deny V y.gave y).said 0 (s.at k) = true) := by
        have m := mv k hk
        rw [Nat.zero_add] at m
        rw [j2 _ (by omega), j2 _ (by omega), y0.data.said 0 (by decide) k hk, y0.data.gave k hk, m]
        show _ = bit ((y.said 0 (s.at k) || (y.gave (s.at k) && decide (s.at k ∉ V))) = true)
        by_cases z : s.at k ∈ V <;> by_cases z1 : y.said 0 (s.at k) = true <;> by_cases z2 : y.gave (s.at k) = true <;> simp [bit, z, z1, z2]
      have b1 := bit_le (p := (un_deny V y.gave y).said 0 (s.at k) = true)
      vc
      rw [q]
      refine ⟨j1.wr (by omega), fun z hz => (rd_wr_ne (by omega)).trans (j2 z (by omega)), fun u hu => ?_⟩
      rw [rd_wr]; split
      · next c => rw [show u = k by omega]
      · exact j3 u (by omega)
    · obtain ⟨j1, j2, j3⟩ := inv
      vc
      rw [e]
      have f := y0.flags.keep (b := h) fun z hz => j2 z (by omega)
      refine ⟨j1, ⟨f.1, f.2, f.3, f.4⟩, ?_, { y0.ok with }⟩
      refine Data.change H y0.data y0.ok.keys.1 (fun z => 256 ≤ z ∧ z < 384) (by rw [y0.data.size]; omega) (fun z c => j2 z (by omega))
        (.inl ⟨rfl, by omega⟩) (fun k _ => ?_) (fun _ _ => .inl ⟨rfl, by omega⟩) (.inl ⟨rfl, by omega⟩) (.inl ⟨rfl, by omega⟩)
        (fun k _ => .inl ⟨rfl, fun z c => .inl (by unfold entAt; split <;> omega)⟩) (fun _ _ => .inl ⟨rfl, by omega⟩) (fun _ _ => .inl ⟨rfl, by omega⟩)
        (.inl ⟨rfl, by omega⟩) (.inl ⟨rfl, by omega⟩) (.inl ⟨rfl, by omega⟩)
      by_cases z : k = 0
      · subst z; exact .inr fun u hu => (j3 u (by omega)).trans (un_same Iff.rfl)
      · exact .inl ⟨sl_upd _ _ z, by omega⟩
  · vc
    rw [y3 hc]
    exact y1.name H
end Threshold.RPf
