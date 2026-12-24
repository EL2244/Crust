import MoulinProg.SPartsA
import MoulinProg.SStepCode
/-! The procedures that count places. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)
variable {R : Par} {i : Place}
open Pl

theorem j_k.spec (hd : Vec) (h : Params R i hd) (ok : R.Ok) : j_k.Does O [] [hd] fun r _ => r = R.k ∧ r ≤ 15 := by
  have sz := h.size
  have bd := h.bnd
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p10⟩ := h.par
  have c := kind_iff R
  have e := k_num R
  clear c
  vc_start
  vc
  all_goals try vc_split
  all_goals try vc
  all_goals try vc_split
  all_goals try vc
  all_goals try vc_split
  all_goals try vc
  all_goals first | omega | grind [bit]
theorem j_dealers.spec (hd : Vec) (h : Params R i hd) (ok : R.Ok) : j_dealers.Does O [] [hd] fun r _ =>
    r = R.D.length ∧ r ≤ R.S.length ∧ R.D = span R 0 r := by
  have sz := h.size
  have bd := h.bnd
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p10⟩ := h.par
  have c := kind_iff R
  have d := D_eq ok
  have e : R.D.length = if kindOf R = 3 then R.S.length else 2 * R.f + 1 := by simp only [d.1, c.2.1]
  suffices j_dealers.Does O [] [hd] fun r _ => r = R.D.length from this.mono fun r _ e => by rw [e]; exact ⟨rfl, d.2⟩
  clear c d
  vc_start
  vc
  all_goals try vc_split
  all_goals try vc
  all_goals try vc_split
  all_goals try vc
  all_goals try vc_split
  all_goals try vc
  all_goals first | omega | grind [bit]
theorem j_stop.spec (hd : Vec) (h : Params R i hd) (ok : R.Ok) : j_stop.Does O [] [hd] fun r _ => r = R.stop i ∧ r ≤ 22 := by
  have sz := h.size
  have bd := h.bnd
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p10⟩ := h.par
  have c := kind_iff R
  have m := mem_S h.me
  have e : R.stop i = if kindOf R = 3 then (if R.places.idxOf i < R.S.length then 4 else 5) else
      if R.S.length ≤ R.places.idxOf i then 16 else R.k + 7 := by
    unfold Par.stop
    simp only [c.2.1, ← m]
    split
    · rfl
    · next nr =>
      by_cases s : i ∈ R.S
      · rw [if_neg fun x => x.2 s, if_neg (by have := m.1 s; omega)]
      · have p : R.pk := Classical.byContradiction fun p => s (by have := h.me; rwa [Par.places, ok.N_nil nr p, List.append_nil] at this)
        rw [if_pos ⟨p, s⟩, if_pos (by have := mt m.2 s; omega), Par.k, if_pos p]
  clear c m
  vc_start
  vc
  all_goals try (vc_call (j_k.spec O hd h ok))
  all_goals try vc
  all_goals try vc_split
  all_goals try vc
  all_goals try (vc_call (j_k.spec O hd h ok))
  all_goals try vc
  all_goals try vc_split
  all_goals try vc
  all_goals try (vc_call (j_k.spec O hd h ok))
  all_goals try vc
  all_goals try vc_split
  all_goals try vc
  all_goals first | omega | grind [bit]
theorem j_nseeds.spec (hd : Vec) (h : Params R i hd) (ok : R.Ok) : j_nseeds.Does O [] [hd] fun r _ =>
    r = (if R.kind = .batch ∧ i ∈ R.D then nPairs R else 0) ∧ r ≤ 64 := by
  have sz := h.size
  have bd := h.bnd
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p10⟩ := h.par
  have c := kind_iff R
  have m := mem_D h.me ok
  have e : (if R.kind = .batch ∧ i ∈ R.D then nPairs R else 0) = if kindOf R % 2 = 0 ∧ R.places.idxOf i < R.D.length then
      (if kindOf R = 2 then 2 * R.K else if 16 < R.K then R.K + R.K / 4 else R.K + 4) else 0 := by
    simp only [c.2.2.2.2.1, ← m]
    split
    · next y => exact (nPairs_eq ok y.1).1
    · rfl
  have b : kindOf R % 2 = 0 → R.K ≤ 32 := fun x => (nPairs_eq ok (c.2.2.2.2.1.1 x)).2
  rw [e]
  clear c m e
  vc_start
  vc
  all_goals try (vc_call ((j_dealers.spec O hd h ok).mono fun _ _ x => x.1))
  all_goals try vc
  all_goals try vc_split
  all_goals try vc
  all_goals try (vc_call ((j_dealers.spec O hd h ok).mono fun _ _ x => x.1))
  all_goals try vc
  all_goals try vc_split
  all_goals try vc
  all_goals try (vc_call ((j_dealers.spec O hd h ok).mono fun _ _ x => x.1))
  all_goals try vc
  all_goals try vc_split
  all_goals try vc
  all_goals first | omega | grind [bit]
theorem j_npartners.spec (hd : Vec) (h : Params R i hd) (ok : R.Ok) : j_npartners.Does O [] [hd] fun r _ =>
    r ≤ R.places.length ∧ partners R i = (span R 0 r).filter (· ≠ i) := by
  have sz := h.size
  have bd := h.bnd
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p10⟩ := h.par
  have c := kind_iff R
  have m := mem_D h.me ok
  have l := length_places R
  have d := D_eq ok
  suffices j_npartners.Does O [] [hd] fun r _ => r = if R.places.idxOf i < R.D.length ∨ kindOf R = 4 then R.S.length + R.N.length else R.D.length from
    this.mono fun r _ e => by
      simp only [← m, c.2.2.1] at e
      unfold partners
      by_cases y : i ∈ R.D ∨ R.pk
      · rw [if_pos y] at e ⊢; rw [e, span_all]; exact ⟨by omega, rfl⟩
      · rw [if_neg y] at e ⊢; rw [e, ← d.2.2]; exact ⟨by omega, rfl⟩
  clear c m d
  vc_start
  vc
  all_goals try (vc_call ((j_dealers.spec O hd h ok).mono fun _ _ x => x.1))
  all_goals try vc
  all_goals try vc_split
  all_goals try vc
  all_goals try (vc_call ((j_dealers.spec O hd h ok).mono fun _ _ x => x.1))
  all_goals try vc
  all_goals try vc_split
  all_goals try vc
  all_goals try (vc_call ((j_dealers.spec O hd h ok).mono fun _ _ x => x.1))
  all_goals try vc
  all_goals try vc_split
  all_goals try vc
  all_goals first | omega | grind [bit]
theorem j_listed.spec (U : Setup) (t : E2E.Head) (hd : Vec) (round : Nat) (h : Params (U.par t) i hd) (ok : (U.par t).Ok) :
    j_listed.Does O [round] [hd] fun r _ => r = (RO.listed U t round).length ∧ r ≤ (U.par t).places.length ∧ RO.listed U t round = span (U.par t) 0 r := by
  have sz := h.size
  have bd := h.bnd
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p10⟩ := h.par
  have c := kind_iff (U.par t)
  have l := length_places (U.par t)
  suffices j_listed.Does O [round] [hd] fun r _ => r = if kindOf (U.par t) % 2 = 0 ∧ (U.par t).k + 8 < round then (U.par t).S.length
      else (U.par t).S.length + (U.par t).N.length from this.mono fun r _ e => by
    have b : r ≤ (U.par t).places.length := by split at e <;> omega
    rw [listed_eq, ← e, length_span (by omega)]
    exact ⟨rfl, b, rfl⟩
  clear c
  vc_start
  vc
  all_goals try (vc_call (j_k.spec O hd h ok))
  all_goals try vc
  all_goals try vc_split
  all_goals try vc
  all_goals try (vc_call (j_k.spec O hd h ok))
  all_goals try vc
  all_goals try vc_split
  all_goals try vc
  all_goals try (vc_call (j_k.spec O hd h ok))
  all_goals try vc
  all_goals try vc_split
  all_goals try vc
  all_goals first | omega | grind [bit]
/-- to names the peers of this round, and whether the message is the last one. -/
theorem peers_run (U : Setup) (P : SP) (to hd : Vec) (round : Nat) (ht : to.size = 4) (h : Params (U.par P.hd) P.i hd) (ok : (U.par P.hd).Ok)
    (hs : (U.par P.hd).places.Pairwise (· < ·)) :
    j_peers.Does O [round] [to, hd] fun _ out => (P.hd.kind ≠ .reshare → rd (out 0) 0 = 0) ∧ (out 0).size = 4 ∧ rd (out 0) 0 + rd (out 0) 1 ≤ (U.par P.hd).places.length ∧
      peers U P.hd P.i round = (span (U.par P.hd) (rd (out 0) 0) (rd (out 0) 1)).filter (· ≠ P.i) ∧
      rd (out 0) 2 = (peers U P.hd P.i round).length ∧ rd (out 0) 2 ≤ 255 ∧ (round = P.round + 1 → rd (out 0) 3 = bit (Leaves U P)) ∧ rd (out 0) 3 ≤ 1 := by
  have sz := h.size
  have bd := h.bnd
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p10⟩ := h.par
  have c := kind_iff (U.par P.hd)
  have l := length_places (U.par P.hd)
  have m := mem_S h.me
  have kb : (U.par P.hd).kind = P.hd.kind := rfl
  have lv : Leaves U P ↔ (kindOf (U.par P.hd) = 3 ∧ P.round = 5 ∧ (U.par P.hd).places.idxOf P.i < (U.par P.hd).S.length) ∨
      (kindOf (U.par P.hd) % 2 = 0 ∧ P.round = (U.par P.hd).k + 7 ∧ (U.par P.hd).S.length ≤ (U.par P.hd).places.idxOf P.i) := by
    simp only [Spec.Leaves, c.2.1, c.2.2.2.2.1, m, kb, Nat.not_lt]
  suffices j_peers.Does O [round] [to, hd] fun _ out => (out 0).size = 4 ∧
      (if kindOf (U.par P.hd) = 3 ∧ round = 7 then rd (out 0) 0 = (U.par P.hd).S.length ∧ rd (out 0) 1 = (U.par P.hd).N.length
        else rd (out 0) 0 = 0 ∧ rd (out 0) 1 = (RO.listed U P.hd round).length) ∧
      rd (out 0) 2 = rd (out 0) 1 - bit (rd (out 0) 0 ≤ (U.par P.hd).places.idxOf P.i ∧ (U.par P.hd).places.idxOf P.i < rd (out 0) 0 + rd (out 0) 1) ∧
      rd (out 0) 3 = bit ((kindOf (U.par P.hd) = 3 ∧ round = 6 ∧ (U.par P.hd).places.idxOf P.i < (U.par P.hd).S.length) ∨
      (kindOf (U.par P.hd) % 2 = 0 ∧ round = (U.par P.hd).k + 8 ∧ (U.par P.hd).S.length ≤ (U.par P.hd).places.idxOf P.i)) from
    this.mono fun _ out ⟨e0, e1, e2, e3⟩ => by
      have k : rd (out 0) 0 + rd (out 0) 1 ≤ (U.par P.hd).places.length ∧
          peers U P.hd P.i round = (span (U.par P.hd) (rd (out 0) 0) (rd (out 0) 1)).filter (· ≠ P.i) := by
        unfold peers
        simp only [c.2.1, kb] at e1
        split at e1
        · next y => rw [if_pos y, e1.1, e1.2, span_N]; exact ⟨by omega, rfl⟩
        · next y =>
          have b : (if kindOf (U.par P.hd) % 2 = 0 ∧ (U.par P.hd).k + 8 < round then (U.par P.hd).S.length
            else (U.par P.hd).S.length + (U.par P.hd).N.length) ≤ (U.par P.hd).places.length := by split <;> omega
          rw [if_neg y, e1.1, e1.2, listed_eq, length_span (by omega)]
          exact ⟨by omega, rfl⟩
      have z := length_others h.me hs k.1
      refine ⟨fun x => by rw [if_neg fun y => x (kb ▸ c.2.1.1 y.1)] at e1; exact e1.1, e0, k.1, k.2, by rw [k.2, z.1, e2], by rw [e2, ← z.1]; exact z.2, fun r => ?_, e3 ▸ bit_le⟩
      rw [e3]; exact bit_congr (by rw [lv]; omega)
  clear c m lv
  vc_start
  vc
  all_goals try (vc_call (j_listed.spec O U P.hd hd round h ok))
  all_goals try vc
  all_goals try (vc_call (j_k.spec O hd h ok))
  all_goals try vc
  all_goals try vc_split
  all_goals try vc
  all_goals try (vc_call (j_listed.spec O U P.hd hd round h ok))
  all_goals try vc
  all_goals try (vc_call (j_k.spec O hd h ok))
  all_goals try vc
  all_goals try vc_split
  all_goals try vc
  all_goals try (vc_call (j_listed.spec O U P.hd hd round h ok))
  all_goals try vc
  all_goals try (vc_call (j_k.spec O hd h ok))
  all_goals try vc
  all_goals try vc_split
  all_goals try vc
  all_goals try simp only [rd_wr, size_wr] at *
  all_goals first | omega | grind [bit]
theorem j_peers.spec (U : Setup) (P : SP) (to hd : Vec) (round : Nat) (ht : to.size = 4) (h : Params (U.par P.hd) P.i hd) (ok : (U.par P.hd).Ok)
    (hs : (U.par P.hd).places.Pairwise (· < ·)) :
    j_peers.Does O [round] [to, hd] fun _ out => (out 0).size = 4 ∧ rd (out 0) 0 + rd (out 0) 1 ≤ (U.par P.hd).places.length ∧
      peers U P.hd P.i round = (span (U.par P.hd) (rd (out 0) 0) (rd (out 0) 1)).filter (· ≠ P.i) ∧
      rd (out 0) 2 = (peers U P.hd P.i round).length ∧ rd (out 0) 2 ≤ 255 ∧ (round = P.round + 1 → rd (out 0) 3 = bit (Leaves U P)) ∧ rd (out 0) 3 ≤ 1 :=
  (peers_run O U P to hd round ht h ok hs).mono fun _ _ x => x.2
end Threshold.JPf
