import CoordinatorProg.RList
import CoordinatorProg.RRow
import CoordinatorProg.RGather
import CoordinatorProg.RThinkA
/-! All that follows from what has come. -/
namespace Threshold.RPf
open E2E hiding Vec Head PartySlot
open MM hiding upd
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.JPf Threshold.JCode Threshold.Code Classical
open Threshold.Pf (Coefs IsA IsC Tern)
variable (O : Oracle) {o : Ops} {s : Sheet} {D : PhaseCoord} {pub sec hd st cb pc ks sig a b m x out : Vec} {i u j k l : Nat}
attribute [local irreducible] Out.sift Out.row Out.peel Out.pick Out.gather

theorem level_spec (T : Tied O o) (H : Hd o s hd) (S : PartySlots s D sec) (L : Lists s D cb) (G : St s D st) (hj : j < 3) :
    r_level.Does O [j] [sec, cb, st, hd] fun _ out => PartySlots s (level o s D j) (out 0) ∧ Lists s (level o s D j) (out 1) ∧ St s (level o s D j) (out 2) := by
  obtain ⟨-, -, -, -, p4, p5, -⟩ := H.nums
  have ok := H.ok
  have ss := S.1
  have sh := H.size
  have bh := H.bnd
  have sc := L.1
  have bc := L.2.1
  have sg := G.size
  have v2 := (tw_bool G.nums.2.2.1).1
  have k1 := (tw_bool (G.known.1 (1 + j) (by omega))).2
  rw [show 8 + (1 + j) = 9 + j by omega] at k1
  vc_start
  vc_step 1
  have ea := h_load64.1
  unfold Out.level
  vc_split
  · have c1 := k1.1 hc.1.2
    rw [if_neg (not_or.2 ⟨v2.1 hc.1.1.1, not_not_intro ⟨p5 ▸ hc.1.1.2, c1, (tw_zero H L hj c1).1 (ea ▸ hc.2)⟩⟩)]
    have jn : j < s.n := p5 ▸ hc.1.1.2
    vc_call list_spec O H S (k := 2 + j) (by omega) L G
    obtain ⟨S', L', G'⟩ := h_r_list
    dsimp only
    generalize sift s D (2 + j) = E at *
    have bc' := L'.2.1
    have bg' := G'.bnd
    have k2 := (tw_bool (G'.known.1 (2 + j) (by omega))).2
    rw [show 8 + (2 + j) = 10 + j by omega] at k2
    vc_step 1
    have eb := L'.head H hj (Nat.zero_le _)
    rw [Nat.mul_zero, Nat.add_zero, show ptAt s 0 = 0 from rfl, ← h_load64.1] at eb
    have tv := tw_val ((val E (2 + j) 0).headD 0)
    rw [← eb] at tv
    generalize hB : (val E (2 + j) 0).headD 0 = B at *
    obtain ⟨t0, t1, t2⟩ := tv
    vc_split
    · rw [if_neg (Option.isSome_iff_ne_none.1 (k2.1 hc))]
      vc_split
      · rw [if_pos ⟨fun z => by have := t0.2 z; omega, fun z => by have := t1.2 z; omega, fun z => hc.2 (t2.2 z)⟩]
        vc
        exact ⟨S'.congr fun _ _ => rfl, L'.of rfl, G'.chalIxs (by simp [sz_st]) (bg'.wr (by omega)) ((rd_wr_ne (by omega)).trans G'.nums.1)
          ((rd_wr_ne (by omega)).trans G'.nums.2.1) (rd_wr_same (by omega)) G'.chalIx fun t ht => rd_wr_ne (by omega)⟩
      · rw [if_neg fun z => hc ⟨by have := mt t0.1 z.1; have := mt t1.1 z.2.1; omega, mt t2.1 z.2.2⟩]
        vc_split
        · rw [if_pos ⟨t0.1 hc.1, p5 ▸ hc.2⟩]
          vc
          exact ⟨S'.congr fun _ _ => rfl, L'.of rfl, G'.chalIxs (by simp [sz_st]) ((bg'.wr (by omega)).wr (by omega))
            ((rd_wr_ne (by omega)).trans (rd_wr_same (by omega))) (rd_wr_same (by simp [sz_st]))
            ((rd_wr_ne (by omega)).trans ((rd_wr_ne (by omega)).trans G'.nums.2.2.1)) (by omega)
            fun t ht => (rd_wr_ne (by omega)).trans (rd_wr_ne (by omega))⟩
        · rw [if_neg fun z => hc ⟨t0.2 z.1, p5 ▸ z.2⟩]
          have j2 : B = 0 → j < 2 := fun z => by have := t0.2 z; omega
          obtain ⟨E', hE⟩ : ∃ E', E' = if B = 0 then E else { E with chalIx := 2 * j + if B = 1 then 0 else 1 } := ⟨_, rfl⟩
          have e1 : E'.partySlot = E.partySlot ∧ E'.C = E.C := by rw [hE]; split <;> exact ⟨rfl, rfl⟩
          rw [← hE]
          vc_cut St s E' st
          · vc_split
            · have e : bit (b ≠ 1) = if B = 1 then 0 else 1 := by
                split
                · next z => exact bit_neg (not_not_intro (t1.2 z))
                · next z => exact bit_pos (mt t1.1 z)
              have := bit_le (p := b ≠ 1)
              vc
              rw [hE, if_neg (mt t0.2 hc), ← e]
              exact G'.chalIxs (by simp [sz_st]) (bg'.wr (by omega)) (rd_wr_same (by omega)) ((rd_wr_ne (by omega)).trans G'.nums.2.1)
                ((rd_wr_ne (by omega)).trans G'.nums.2.2.1) (by omega) fun t ht => rd_wr_ne (by omega)
            · vc
              rw [hE, if_pos (t0.1 (by omega))]; exact G'
          · have bg2 := hcut.bnd
            vc_for PartySlots s ((s.S.take l).foldl (fun D l => row o s D j l) E') sec
            · exact S'.congr fun _ _ => congrFun e1.1 _
            · vc_split
              · have hl : l < s.S.length := by omega
                rw [(tw_step H _).1 hl]
                obtain ⟨g, e⟩ := tw_fold (tw_row (o := o) (s := s) (j := j)) (s.S.take l) E'
                generalize (s.S.take l).foldl (fun D l => row o s D j l) E' = X at *
                have c : X.C = E.C := by rw [e]; exact e1.2
                vc_call row_spec O T H inv (L'.of c) hl ⟨hj, fun z => j2 (by rw [val, c] at z; exact hB.symm.trans z)⟩
                  (k := rd st 0) ⟨by rw [e]; exact hcut.nums.1, hcut.nums.1 ▸ hcut.chalIx.1⟩
                vc
                exact h_r_row
              · vc
                rw [(tw_step H _).2 (by omega)]; exact inv
            · vc
              rw [List.take_of_length_le (by omega)] at inv
              obtain ⟨g, e⟩ := tw_fold (tw_row (o := o) (s := s) (j := j)) s.S E'
              refine ⟨inv, L'.of (by rw [e]; exact e1.2), ?_⟩
              rw [e]; exact hcut.partySlot g
    · rw [if_pos (Option.not_isSome_iff_eq_none.1 (mt k2.2 hc))]
      vc
      exact ⟨S', L', G'⟩
  · rw [if_pos (Classical.byContradiction fun z => by
      have ⟨z1, z2⟩ := not_or.1 z
      have z2 := Classical.not_not.1 z2
      exact hc ⟨⟨⟨v2.2 z1, p5 ▸ z2.1⟩, k1.2 z2.2.1⟩, ea ▸ (tw_zero H L hj z2.2.1).2 z2.2.2⟩)]
    vc
    exact ⟨S, L, G⟩
attribute [local irreducible] Out.level in
theorem think_spec (T : Tied O o) (F : Fix o s pub) (S : PartySlots s D sec) (G : St s D st) (L : Lists s D cb) (P : Picks D pc) (K : Cached o s D ks)
    (Z : Sg D sig) : r_think.Does O [] [sec, st, cb, pc, ks, sig, pub] fun _ out => let E := think o s D
      PartySlots s E (out 0) ∧ St s E (out 1) ∧ Lists s E (out 2) ∧ Picks E (out 3) ∧ Cached o s E (out 4) ∧ Sg E (out 5) := by
  have H := F.hd
  have p4 : rd pub 4 = s.S.length := (F.rd (by omega)).trans H.nums.2.2.2.2.1
  have ok := H.ok
  have ss := S.1
  have sp := F.size
  have sz := Z.1
  have sg := G.size
  have sc := L.1
  have s1 := P.1
  have s2 := K.1
  have k0 := (tw_bool (G.known.1 0 (by omega))).2
  vc_start
  vc_step 1
  vc_for PartySlots s ((s.S.take i).foldl (peel o s) D) sec
  · exact S
  · vc_split
    · have hi : i < s.S.length := by omega
      vc_call peel_spec O H T inv hi
      vc
      rw [(tw_step H _).1 hi]; exact h_r_peel
    · vc
      rw [(tw_step H _).2 (by omega)]; exact inv
  · rw [List.take_of_length_le (by omega)] at inv
    obtain ⟨g, e⟩ := tw_fold (tw_peel (o := o) (s := s)) s.S D
    unfold think
    dsimp only
    rw [e] at inv ⊢
    vc_call list_spec O H inv (k := 0) (by omega) (L.of rfl) (G.partySlot g)
    obtain ⟨S0, L0, G0⟩ := h_r_list
    obtain ⟨a1, a2, a3⟩ := tw_sift (s := s) (D := { D with partySlot := g }) (k := 0)
    generalize sift s { D with partySlot := g } 0 = E at *
    have g6 : rd st 6 = 0 ↔ E.picks = [] := by rw [G0.nums.2.2.2.2.2.2.1]; exact List.length_eq_zero_iff
    vc_split
    · have n0 := Option.isSome_iff_ne_none.1 (k0.1 (hold ▸ hc))
      have a4 : E.C 0 = D.C 0 := (a3 (.inr n0)).1
      have c0 : (E.C 0).isSome := a4 ▸ k0.1 (hold ▸ hc)
      rw [if_neg n0]
      obtain ⟨E1, hE⟩ : ∃ E1, E1 = if E.picks = [] then pick o s E else E := ⟨_, rfl⟩
      have e1 : E1.C = E.C ∧ E1.partySlot = E.partySlot ∧ E1.sig = E.sig := by
        rw [hE]; split
        · exact tw_pick
        · exact ⟨rfl, rfl, rfl⟩
      rw [← hE]
      vc_cut Picks E1 pc ∧ Offs o s E1 ks ∧ St s E1 st
      · vc_split
        · vc_call rpick_spec O T F L0 c0 (P.of a1) ⟨K.1, K.2.1⟩ G0
          vc
          rw [hE, if_pos (g6.1 hc)]; exact h_r_pick
        · vc
          rw [hE, if_neg (mt g6.2 hc)]; exact ⟨P.of a1, ((K.of a4 a1).2.2 (mt g6.2 hc)).2, G0⟩
      · obtain ⟨P1, K1, G1⟩ := hcut
        vc_call list_spec O H (S0.congr fun _ _ => congrFun e1.2.1 _) (k := 1) (by omega) (L0.of e1.1) G1
        have b1 := (tw_sift (s := s) (D := E1) (k := 1)).2.2 (.inl (by omega))
        generalize sift s E1 1 = E2 at *
        vc_for PartySlots s ((List.range j).foldl (level o s) E2) sec ∧ Lists s ((List.range j).foldl (level o s) E2) cb ∧
          St s ((List.range j).foldl (level o s) E2) st
        · exact h_r_list
        · vc_call level_spec O T H inv.1 inv.2.1 inv.2.2 hi_j
          vc
          rw [foldl_range_succ]; exact h_r_level
        · have b2 := b1.trans (tw_levels (o := o) (s := s) (List.range 3) E2)
          generalize (List.range 3).foldl (level o s) E2 = E3 at *
          obtain ⟨S3, L3, G3⟩ := inv
          have Z3 : Sg E3 sig := Z.of (b2.2.2.trans (e1.2.2.trans a2))
          have n1 := (tw_bool G3.nums.2.1).1
          have n2 := (tw_bool G3.nums.2.2.1).1
          have n0 := G3.nums.1
          have tg := tw_gather (o := o) (s := s) (D := E3)
          have K2 := (K1.cached (e1.1 ▸ c0)).of b2.1 b2.2.1
          vc_split
          · vc_call gather_spec O T F S3 Z3 G3 L3 (P1.of b2.2.1) (K1.of b2.1) (by rw [b2.1, e1.1]; exact c0)
              fun z => z.elim (by omega) fun z => z.elim (n1.1 hc.1.2) (n2.1 hc.2)
            vc
            exact ⟨h_r_gather.1, h_r_gather.2.2, L3.of tg.1, P1.of (tg.2.trans b2.2.1), K2.of (congrFun tg.1 0) tg.2, h_r_gather.2.1⟩
          · have e3 : gather o s E3 = E3 := by
              unfold gather
              exact if_pos (Classical.byContradiction fun z => by
                have ⟨z1, z2⟩ := not_or.1 z
                exact hc ⟨⟨by omega, n1.2 (not_or.1 z2).1⟩, n2.2 (not_or.1 z2).2⟩)
            vc
            rw [e3]; exact ⟨S3, G3, L3, P1.of b2.2.1, K2, Z3⟩
    · have c0 : ¬ (D.C 0).isSome := fun z => hc (hold.trans (k0.2 z))
      rw [if_pos (Option.not_isSome_iff_eq_none.1 c0)]
      vc
      exact ⟨S0, G0, L0, P.of a1, ⟨K.1, K.2.1, fun z => absurd (K.2.2 (a1 ▸ z)).1 c0⟩, Z.of a2⟩
end Threshold.RPf
