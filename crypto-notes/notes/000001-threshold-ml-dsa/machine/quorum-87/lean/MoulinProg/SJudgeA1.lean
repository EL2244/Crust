import MoulinProg.SRun
import MoulinProg.SFrame
/-! Lists, rounds and the own entry in a run before its outputs. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)
variable {U : Setup} {P : SP}

theorem lst_facts {R : Par} {r : Nat} {L : Lst} (h : R.lst r = some L) :
    L.snd.Sublist R.places ∧ ∀ j, (L.len j).1 ≤ 84 ∧ (L.len j).2 ≤ 32 := by
  have s : R.S.Sublist R.places := List.sublist_append_left ..
  have d : R.D.Sublist R.places := by
    unfold Par.D; split
    · exact s
    · exact (List.take_sublist ..).trans s
  unfold Par.lst Par.lstP at h
  repeat' split at h
  all_goals cases h
  all_goals refine ⟨by first | exact s | exact d | exact .refl _, fun j => ?_⟩
  all_goals (dsimp only; first | decide | (split <;> decide))
theorem senders_facts (hs : (U.par P.hd).places.Pairwise (· < ·)) :
    (sendersOf U P).Pairwise (· < ·) ∧ ∀ j ∈ sendersOf U P, j ∈ (U.par P.hd).places ∧ j ≠ P.i := by
  unfold sendersOf
  split
  · next e =>
    have a := (lst_facts e).1
    split
    · exact ⟨(hs.sublist a).filter _, fun j hj => ⟨a.subset (List.mem_filter.1 hj).1, by simpa using (List.mem_filter.1 hj).2⟩⟩
    · exact ⟨.nil, nofun⟩
  · exact ⟨.nil, nofun⟩
theorem stop_facts (R : Par) (i : Place) : R.stop i ≤ 22 ∧ (R.kind = .batch → R.stop i ≤ R.k + 7) ∧ (R.kind = .reshare → R.keeps i → R.stop i = 5) := by
  have b : Pg.keygenShape.length = 14 := rfl
  have k : R.k ≤ 15 := by
    unfold Par.k Par.lens
    split
    · omega
    · split
      · rw [List.length_replicate]; omega
      · rw [List.length_map]; omega
  unfold Par.stop Par.keeps
  refine ⟨?_, fun h => ?_, fun h g => ?_⟩
  · repeat' split
    all_goals omega
  · rw [if_neg (by rw [h]; decide)]; split <;> omega
  · rw [if_pos h, if_neg (g.1.resolve_left fun c => c h)]
theorem me_listed (me : P.i ∈ (U.par P.hd).places) {r : Nat} (h : P.round = r + 2 ∧ r < (U.par P.hd).stop P.i) : P.i ∈ RO.listed U P.hd P.round := by
  unfold RO.listed
  rw [if_neg fun c => by have := (stop_facts (U.par P.hd) P.i).2.1 c.1; omega]
  exact me
theorem ent_small {R : Par} {i : Place} {r rc : Nat} (j : Place) : ((runPlan R i r rc).ent j).1 ≤ 84 ∧ ((runPlan R i r rc).ent j).2 ≤ 32 := by
  unfold runPlan on
  dsimp only
  split
  · next e => split
              · exact (lst_facts e).2 j
              · decide
  · decide
/-- The test of the own entry: lengths, then bytes. -/
theorem own_iff {J : Join} {y : Got} {rc a b x : Nat} {sec inp : Vec} (hy : (runPlan (U.par P.hd) P.i (P.t.tr P.i).length rc).Fits y)
    (hi : HasV inp x (y.1.x.com.ents P.i)) {v : E2E.Vec}
    (hv : v = ((U.par P.hd).send (view (alone (U.par P.hd) P.i).C P.ω P.i J) P.share P.i (P.t.tr P.i)).ent)
    (hs : Has sec 85672 (body v) ∧ a = v.p.length ∧ b = v.q.length) :
    ((∀ L, (U.par P.hd).lst (P.t.tr P.i).length = some L → P.i ∈ L.snd → (a, b) = (runPlan (U.par P.hd) P.i (P.t.tr P.i).length rc).ent P.i) ∧
      slice sec 85672 (body (y.1.x.com.ents P.i)).length = slice inp x (body (y.1.x.com.ents P.i)).length) ↔ OwnRun U P J y := by
  have l := (hy.2.2.2.2.1 P.i).1
  have e := hi.body.slice
  unfold OwnRun
  rw [← hv]
  refine ⟨fun ⟨f, g⟩ L hL hi => ?_, fun f => ⟨fun L hL hi => ?_, ?_⟩⟩
  · have m : v.Len ((runPlan (U.par P.hd) P.i (P.t.tr P.i).length rc).ent P.i) := by
      rw [← f L hL hi]; exact ⟨hs.2.1.symm, hs.2.2.symm⟩
    have n : (body (y.1.x.com.ents P.i)).length = (body v).length := by rw [length_body, length_body, l.1, l.2, m.1, m.2]
    refine body_inj l m ?_
    rw [← e, ← g, n, hs.1.slice]
  · rw [f L hL hi] at l
    rw [hs.2.1, hs.2.2, l.1, l.2]
  · by_cases c : ∃ L, (U.par P.hd).lst (P.t.tr P.i).length = some L ∧ P.i ∈ L.snd
    · obtain ⟨L, hL, hi⟩ := c
      rw [← Array.toList_inj, e, f L hL hi, hs.1.slice]
    · have z : (runPlan (U.par P.hd) P.i (P.t.tr P.i).length rc).ent P.i = (0, 0) := by
        unfold runPlan on
        dsimp only
        split
        · next L e => rw [if_neg fun h => c ⟨L, e, h⟩]
        · rfl
      rw [z] at l
      rw [length_body, l.1, l.2]
      exact slice_zero.trans slice_zero.symm
/-- No tag is awaited. -/
theorem checks_none {p : Plan} (ks t nm inp ix pl : Vec) (me sym : Nat) (hk : ks.size = 85672) (ht : t.size = 64) (hx : ix.size = 1288)
    (hp : IsPlan p pl) (h : ∀ j, ¬ p.tag j) : j_checks.Does O [me, sym] [ks, t, nm, inp, ix, pl] fun r _ => r = 256 := by
  have s := hp.1.1
  have z : ∀ j, j < 256 → rd pl (2064 + j) = 0 := fun j hj => ((hp.2.1.2.2.2 ⟨j, hj⟩).2.2).trans (bit_neg (h _))
  vc_start
  vc
  vc_for r = 256
  · rfl
  · vc_split
    · exact absurd (z j hi_j) hc
    · vc; exact inv
  · vc; exact inv
theorem short_of_body {v : E2E.Vec} (h : (body v).length ≤ 110592) : v.p.length < 2 ^ 32 ∧ v.q.length < 2 ^ 32 := by
  rw [length_body, lenP] at h; omega
theorem passes_iff (ok : (U.par P.hd).Ok) (me : P.i ∈ (U.par P.hd).places) {r : Nat} (h : P.round = r + 2 ∧ r < (U.par P.hd).stop P.i) :
    Passes U P 2 ↔ r + 1 = (U.par P.hd).stop P.i ∧ (U.par P.hd).keeps P.i := by
  unfold Passes
  rw [leaves_iff U P ok me h.1 h.2]
  exact ⟨fun ⟨_, a, b⟩ => ⟨by omega, Classical.byContradiction fun c => b ⟨by omega, c⟩⟩, fun ⟨a, b⟩ => ⟨rfl, by omega, fun c => c.2 b⟩⟩
end Threshold.JPf
