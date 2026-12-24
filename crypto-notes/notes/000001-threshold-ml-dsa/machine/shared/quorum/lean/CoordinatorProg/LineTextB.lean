import CoordinatorProg.LineText
/-! The verdict on a message. -/
namespace Threshold.JPf.Ln
open E2E hiding Vec Head PartySlot
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.Moulin.Out.L Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle) {o : Ops} {c : Lot} {B : Ledger} {i : Place}
open Seal

theorem fc_size (n : Nat) : c.size n i = 64 * (c.form n i).keys + fcLen (c.parts n i) + 32 * (c.form n i).to.length := rfl
theorem text_spec (T : Tied O o) {sx hd h0 a tags binds : Vec} (f : Fine c) (g : HeadOf c B i hd) (k : Params c.R (c.R.S.headD 0) h0)
    (k9 : rd h0 9 = B.round) (hm : 2 ≤ B.round ∧ B.round ≤ 20) (hs : 18 < B.round → i ∈ c.R.S) (la : 1 < a.size)
    (ss : sx.size = 33554432) (bs : Bnd sx 256) (ba : Bnd a 256) (bt : Bnd tags 256) (bb : Bnd binds 256) :
    l_text.Does O [] [sx, hd, h0, a, tags, binds] fun r _ => r = bit (Unformed o c B i false a.toList tags.toList binds.toList) := by
  have hp := g.par
  have sh := hp.size; have bh := hp.bnd; have sk := k.size; have me := hp.par.2.1
  obtain ⟨r1, r2⟩ := g.round
  obtain ⟨y1, -, y3⟩ := g.ids
  have ey : (slice hd 544 64).toList = bytesOf (B.ths B.round) := by have := y3.slice; rwa [Fm.length_bytesOf] at this
  have ne : a.toList ≠ [] := fun e => by have := congrArg List.length e; rw [length_toList'] at this; exact absurd this (by show ¬ _ = 0; omega)
  obtain ⟨V, hV⟩ : ∃ V : Prop, V ↔ Unformed o c B i false a.toList tags.toList binds.toList := ⟨_, Iff.rfl⟩
  suffices l_text.Does O [] [sx, hd, h0, a, tags, binds] fun r _ => r = bit V from this.mono fun _ _ e => e.trans (Fm.bc hV)
  unfold Unformed at hV
  dsimp only at hV
  generalize B.round = m at *
  have ps := fc_listed (i := i) f m
  have go := fc_others f.sorted hp.me
  generalize peers c.U c.hd i m = G at ps hV
  have pe := fun to ht => peers_at O (to := to) (n := m) f hp ht (by omega)
  rw [(fc_listed f m).2, ← ps.2] at pe
  simp only [length_toList', hp.me, ne, ne_eq, not_false_eq_true, true_and, Bool.false_eq_true, if_false, show ¬ a.size = 1 by omega,
    show ¬ m = 1 by omega, show ¬ (m = 21 ∨ 18 < m ∧ ¬ i ∈ c.R.S) from fun z => z.elim (by omega) fun z => z.2 (hs z.1)] at hV
  vc_start
  vc_step 1
  vc_call lens_spec O f hp k rfl ⟨r1, k9, r2⟩ hm hs
  vc_call pe _ (by simp)
  obtain ⟨-, p2, p3, p4⟩ := h_j_peers
  vc_call size_spec O h_l_lens
  have sb := h_l_lens.sum.2
  have se := fc_size (c := c) (i := i) m
  have k8 := h_l_lens.keys.1
  have l8 := h_l_lens.le.2.2.2.2.2.2.2.2.1
  have b3 : rd to 3 ≤ 1 := p4 ▸ fc_bit
  have eh : (64 + 64 * rd to 3) * rd to 2 = (if m = 18 ∧ ¬ i ∈ c.R.S then 128 else 64) * G.length := by rw [p4, p2, bit]; split <;> rfl
  have bh' : (64 + 64 * rd to 3) * rd to 2 ≤ 128 * 255 := Nat.mul_le_mul (by omega) p3
  vc_step 1
  rw [← eh, ← hh, ← h_l_size, ← k8] at hV
  vc_split
  · have m2 : m = 2 := by omega
    subst m2
    rw [if_pos rfl] at hV
    vc_call j_nseeds.spec O hd hp f.ok.1
    obtain ⟨n1, n2⟩ := h_j_nseeds
    rw [fc_seeds f] at n1
    vc_split
    · vc_call vals_spec O h_l_lens ba (by omega) (by omega)
      have := Nat.le_trans (Nat.le_of_eq h_l_vals) fc_bit
      vc
      rw [hv, h_l_vals, bnot]
      refine Fm.bc ?_
      rw [hV, valsAt_iff (b := a.toList) ⟨by simp, by rw [cut, List.drop_zero, List.take_length]⟩ (by rw [length_toList']; omega)]
      exact ⟨.inr, fun z => z.resolve_left (by omega)⟩
    · vc
      exact (bit_pos (hV.2 (.inl (by omega)))).symm
  rw [if_neg (by omega)] at hV
  vc_split
  rotate_left
  · vc; exact (bit_pos (hV.2 (.inl (by omega)))).symm
  vc_step 1
  vc_split
  rotate_left
  · vc; exact (bit_neg fun z => (hV.1 z).elim (by omega) fun z => by omega).symm
  vc_call xor_spec O (by simp) ⟨hc, bt⟩ (by omega)
  obtain ⟨x1, x2, x3⟩ := h_l_xor
  vc_step 1
  have ea : (slice a h (64 + l)).toList = a.toList.drop h := by rw [toList_slice, List.take_of_length_le (by simp; omega)]
  have t0 : Has (splice sx 0 (slice a h (64 + l))) 0 (a.toList.drop h) := ea ▸ Has.splice (by rw [size_slice (by omega)]; omega)
  have lt : 64 + l = (a.toList.drop h).length := by simp; omega
  vc_call cover_run O T (B.ths m) i false (a.toList.drop h) _ x _ _ 0 _ _ me rfl lt x2 x3 ey t0 (by omega) (bs.splice ba.slice) (by rw [size_splice]; omega)
  obtain ⟨c1, c2, c3, -⟩ := h_j_cover
  rw [x1, p2] at c3
  change Has _ 0 (strip o (tagSum G.length tags.toList) (B.ths m) i false (a.toList.drop h)) at c3
  have tl : (strip o (tagSum G.length tags.toList) (B.ths m) i false (a.toList.drop h)).length = 64 + l := by simp [strip, xorB, len_take]; omega
  generalize strip o (tagSum G.length tags.toList) (B.ths m) i false (a.toList.drop h) = t at c3 tl hV
  rw [size_splice] at c1
  have z48 : slice sx 0 64 = Lang.zeros 64 ↔ t.take 64 = Out.zeros 64 := by
    have := fc_in (x := 0) (n := 64) c3 (by omega)
    rw [cut, ← toList_slice, cut, List.drop_zero] at this
    rw [← Array.toList_inj, this, toList_zeros]; rfl
  vc_call same.spec O _ _ (by rw [size_slice (by omega)]; simp) c2.slice (Bnd.zeros (by decide))
  vc_split
  · have q : ¬ t.take 64 = Out.zeros 64 := fun e => by rw [h_same, bit_pos (z48.2 e)] at hc; cases hc
    rw [if_pos q] at hV
    vc_split
    · have last : m = 18 ∧ ¬ i ∈ c.R.S := bit_eq_one.1 (p4.symm.trans hc)
      have eG : G = c.R.places.filter (· ≠ i) := by rw [ps.2, ps.1, if_neg (by omega)]
      rw [← eG] at go
      have e2 : rd to 2 = c.R.places.length - 1 := by omega
      have h112 : h = 128 * rd to 2 := by rw [hh, hc]
      vc_call meets_spec O T (a := a.toList) f hp ey ⟨by omega, bt⟩ ⟨by rw [size_slice (by omega)]; omega, ba.slice⟩ (by rw [toList_slice, e2]; rfl)
      vc
      rw [h_l_meets, ← eG]
      exact Fm.bc ⟨fun z => hV.2 (.inr ⟨by omega, last, z⟩), fun z => ((hV.1 z).resolve_left (by omega)).2.2⟩
    · vc
      exact (bit_neg fun z => hc (p4.trans (bit_pos ((hV.1 z).resolve_left (by omega)).2.1))).symm
  have q : t.take 64 = Out.zeros 64 := Classical.byContradiction fun e => hc (h_same.trans (bit_neg fun z => e (z48.1 z)))
  rw [if_neg (not_not_intro q)] at hV
  vc_call vals_spec O h_l_lens c2 (by omega) (by omega)
  have := Nat.le_trans (Nat.le_of_eq h_l_vals) fc_bit
  have vi := valsAt_iff (M := c.parts m i) (fc_has (x := 64 + 64 * rd L 8) c3 (by omega)) (by rw [List.length_drop]; omega)
  vc_step 1
  rw [h_l_vals, bnot] at hv
  have : v ≤ 1 := hv ▸ fc_bit
  vc_split
  · vc_call seeds_spec O T sh me y1 (size_slice (by omega)) c2.slice (size_slice (by omega)) bb.slice l8
    have : u ≤ 1 := h_l_seeds ▸ fc_bit
    vc
    rw [hv, hv_0, h_l_seeds, bnot, bor]
    have e1 : ∀ s, s < rd L 8 → cut (slice sx 64 512).toList (64 * s) 64 = cut t (64 + 64 * s) 64 := fun s h => by
      rw [toList_slice, ← fc_in c3 (by omega)]; exact fc_cut _ (by omega)
    have e2 : ∀ u, u < 40 → cut (slice binds 0 7680).toList (192 * u) 192 = cut binds.toList (192 * u) 192 := fun u h => by
      rw [toList_slice]; exact (fc_cut _ (by omega)).trans (by rw [Nat.zero_add])
    refine Fm.bc ⟨fun z => hV.2 (.inr ⟨by omega, z.imp (mt vi.2) fun z => ⟨hc, ?_⟩⟩),
      fun z => ((hV.1 z).resolve_left (by omega)).2.imp (mt vi.1) fun ⟨_, s, h, w⟩ y => ?_⟩
    · refine Classical.byContradiction fun n => z fun s h => Classical.byContradiction fun y => n ⟨s, h, fun u hu e => y ⟨u, hu, ?_⟩⟩
      rw [e1 s h, e2 u hu]; exact e
    · obtain ⟨u, hu, e⟩ := y s h
      rw [e1 s h, e2 u hu] at e
      exact w u hu e
  · vc
    exact hv.trans (Fm.bc ⟨fun z => hV.2 (.inr ⟨by omega, .inl (mt vi.2 z)⟩),
      fun z => mt vi.1 (((hV.1 z).resolve_left (by omega)).2.resolve_right fun y => hc y.1)⟩)
end Threshold.JPf.Ln
