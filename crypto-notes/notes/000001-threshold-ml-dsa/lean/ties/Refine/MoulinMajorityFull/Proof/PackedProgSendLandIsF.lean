import Refine.MoulinMajorityFull.Proof.PackedProgSendLandClear
import Refine.MoulinMajorityFull.Proof.PackedProgSendLandIsC
import Refine.MoulinMajorityFull.Proof.PackedProgSendLandIsE
open Common MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V V' : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c c' : packed.program.Packed}
  {to_s to_w clear : Slice field.Fp} {reads : Slice (alloc.vec.Vec field.Fp)}
  {c0 : packed.program.Packed} {ms0 : Prog} {r : packed.program.Packed} {p : program.Program}
  {vals : List field.Fp} {latV : alloc.vec.Vec (packed.program.Ends × Usize × Usize × Usize)}
  {clV rdV : alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp)}
  {x : alloc.vec.Vec (Usize × packed.reveal.Reveal × packed.program.Ends)} {i2 : Usize}
  {v5 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))}

theorem LandCtx.clearNew (H : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5) :
    ∀ j ≤ c.in_transit.val.length,
      (clearOf t.slots to_s.val clear.val (reads.val.map (·.val)) (c.clear.val.map (fun e => (e.1.val, e.2.val)),
        c.reads.val.map (fun e => (e.1.val, e.2.val)), 0, 0, 0, 0, [], []) (sendOf c.in_transit.val) j).map (fun z => (z.1, z.2.map fpOf)) =
      ((placed (placesTo t n) ((c.in_transit.val.map (·.2.1)).take j)).filter (·.2.kind = .Good)).map
        fun e => (e.1, outsOf t V' γ .Good 11 (e.1 - placesTo t 11) e.2.covers.val.length) := by
  intro j hj
  induction j with
  | zero => simp [clearOf, placed]
  | succ j ih =>
    have I := H.hI0
    have ht := I.okT
    have h3 := I.round.1
    have hn := H.hn
    have hj' : j < c.in_transit.val.length := by omega
    have ih' := ih (by omega)
    have hF : (sendOf c.in_transit.val).getD j (0, 0, .Receives) =
        ((c.in_transit.val[j]).1.val, (c.in_transit.val[j]).2.1.covers.val.length, (c.in_transit.val[j]).2.2) := by
      simp [sendOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
    have hcS : clearOf t.slots to_s.val clear.val (reads.val.map (·.val)) (c.clear.val.map (fun e => (e.1.val, e.2.val)),
        c.reads.val.map (fun e => (e.1.val, e.2.val)), 0, 0, 0, 0, [], []) (sendOf c.in_transit.val) (j + 1) =
        clearOf t.slots to_s.val clear.val (reads.val.map (·.val)) (c.clear.val.map (fun e => (e.1.val, e.2.val)),
          c.reads.val.map (fun e => (e.1.val, e.2.val)), 0, 0, 0, 0, [], []) (sendOf c.in_transit.val) j ++
        (if (c.in_transit.val[j]).2.2 = .Bits then [((c.in_transit.val[j]).1.val, (clear.val.drop (lfold t.slots to_s.val clear.val
          (reads.val.map (·.val)) (c.clear.val.map (fun e => (e.1.val, e.2.val)), c.reads.val.map (fun e => (e.1.val, e.2.val)),
          0, 0, 0, 0, [], []) (sendOf c.in_transit.val) j).2.2.2.2.1).take (t.slots * (c.in_transit.val[j]).2.1.covers.val.length))] else []) := by
      unfold clearOf; rw [List.range_succ, List.filterMap_append]
      congr 1
      simp only [List.filterMap_cons, List.filterMap_nil, hF]
      split_ifs <;> rfl
    have hjl : j < (c.in_transit.val.map (·.2.1)).length := by simpa using hj'
    rw [hcS, placed_succ_take _ _ hjl, List.filter_append, List.map_append, List.map_append, ih']
    congr 1
    have hEj := H.hE _ (List.getElem_mem hj')
    simp only [List.getElem_map]
    by_cases hg : (c.in_transit.val[j]).2.1.kind = .Good
    · have hb : (c.in_transit.val[j]).2.2 = .Bits := by
        rcases hEj with hf | ⟨hh, _⟩ | ⟨_, hh⟩
        · revert hf; rw [hg]; cases (c.in_transit.val[j]).2.2 <;> simp [EndsFit]
        · rw [hg] at hh; cases hh
        · exact hh
      rw [if_pos hb, List.filter_singleton]
      simp only [hg, decide_true, cond_true, List.map_cons, List.map_nil, List.cons.injEq, and_true]
      set P := (flat ((c.in_transit.val.map (·.2.1)).take j)).length with hPd
      set L := (c.in_transit.val[j]).2.1.covers.val.length with hLd
      have hpos := H.hpos _ (List.getElem_mem hj')
      have hky := fun y (hy : y < L) => kind_of_show (l := c.in_transit.val.map (·.2.1)) H.hflat hjl (y := y) (by simpa using hy)
      simp only [List.getElem_map] at hky
      have hPL : P + L ≤ openedIn t n := by
        have := flat_take_le (c.in_transit.val.map (·.2.1)) (j + 1)
        rw [flat_take_succ _ hjl, H.hflat, (sides_round ht (γ 3) h3 hn).2] at this
        simpa using this
      have hk0 : kindAt t (γ 3) n P = .Good := by have := hky 0 hpos; rw [Nat.add_zero] at this; rw [hPd, this]; exact hg
      have hkL : kindAt t (γ 3) n (P + (L - 1)) = .Good := by rw [hPd, hky (L - 1) (by omega)]; exact hg
      obtain ⟨rfl, -⟩ := good_range ht (γ 3) h3 hn (j := P) (by omega) hk0
      have hend := (good_range ht (γ 3) h3 hn (j := P + (L - 1)) (by omega) hkL).2
      have hpl := List.getElem_of_eq H.hplc (by simpa using hj')
      simp only [List.getElem_map] at hpl
      rw [placed_at _ _ hjl] at hpl
      have hcj : (lfold t.slots to_s.val clear.val (reads.val.map (·.val)) (c.clear.val.map (fun e => (e.1.val, e.2.val)),
          c.reads.val.map (fun e => (e.1.val, e.2.val)), 0, 0, 0, 0, [], []) (sendOf c.in_transit.val) j).2.2.2.2.1 = t.slots * P := by
        rw [(lfold_counts t.slots to_s.val clear.val (reads.val.map (·.val)) _ _ c.in_transit.val H.hE j (by omega)).2.2.1]
        have hpre : flat ((c.in_transit.val.map (·.2.1)).take j) = (opensIn t (γ 3) 11).take P := by
          rw [flat_take_prefix, H.hflat]
        rw [hpre]; exact side2_eleven ht (γ 3) (by omega)
      have hsh11 : 2 * attemptGroups t ≤ openedIn t 11 := by simp [openedIn, Packed.ahead, zeroed]
      have hc11 := H.hc; rw [if_pos rfl] at hc11
      refine Prod.ext (by simp only; rw [hpl]) ?_
      simp only
      rw [hcj, Nat.add_sub_cancel_left]
      exact clear_words V' γ clear.val (room_of_ok ht).2.2.1 hc11 (by omega) hsh11
    · have hb : (c.in_transit.val[j]).2.2 ≠ .Bits := fun hb => hg ((ends_kind hEj).2.2.1 hb)
      rw [if_neg hb, List.filter_singleton]
      simp [hg]

theorem shows_pos {c0 : packed.program.Packed} (I : Is c0 t seat keeps V vq cov γ n mw ms0) :
    ∀ s ∈ c0.reveals.val, 0 < s.covers.val.length := by
  intro s hs
  have h := I.records.2.2
  have hm : s.covers.val.length ∈ c0.reveals.val.map (·.covers.val.length) := List.mem_map_of_mem hs
  rw [← h] at hm
  obtain ⟨r, hr, e⟩ := List.mem_map.1 hm
  rw [← e]; exact I.records.1 r (List.mem_of_mem_take hr)

theorem LandCtx.isClear (H : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5) :
    c'.clear.val.map (fun e => (e.1.val, wordsP e.2)) = ((placed 0 c'.reveals.val).filter (·.2.kind = .Good)).map
      fun e => (e.1, outsOf t V' γ .Good 11 (e.1 - placesTo t 11) e.2.covers.val.length) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, fCl, -, -, -, -, -, -, -, -, cS, -, -, -, cCl, -, -, -, -, -, rS, -, -⟩ := H.fields
  have I := H.hI0
  have hng := no_good_before I.okT (γ 3) H.hn c0.reveals.val I.shows (shows_pos I)
  have hold : (placed 0 c0.reveals.val).filter (·.2.kind = .Good) = [] := by
    rw [List.filter_eq_nil_iff]
    intro q hq
    have : q.2 ∈ c0.reveals.val := by
      have := List.mem_map_of_mem (f := Prod.snd) hq; rwa [placed_snd_w] at this
    simpa using hng _ this
  have hc0 : c0.clear.val = [] := by
    have := I.clear; rw [hold] at this; simpa using this
  have hsh : (flat c0.reveals.val).length = placesTo t n := by rw [I.shows, roundsTo_length]
  rw [fCl, H.shows, rS, cS, placed_append, List.filter_append, hold, List.nil_append, Nat.zero_add, hsh]
  have hcl := H.clr
  unfold landFold at hcl
  have hkk0 : c.layout.k.val = t.slots := by have := H.hcs; rw [this]; exact I.layout.k
  rw [lfold_cl, cCl, hc0, hkk0] at hcl
  simp only [List.map_nil, List.nil_append] at hcl
  have e1 : clV.val.map (fun e => (e.1.val, wordsP e.2)) =
      (clV.val.map (fun e => (e.1.val, e.2.val))).map (fun z => (z.1, z.2.map fpOf)) := by
    rw [List.map_map]; rfl
  have hnew := H.clearNew c.in_transit.val.length le_rfl
  rw [cCl, hc0, List.take_of_length_le (by simp)] at hnew
  simp only [List.map_nil] at hnew
  rw [e1, hcl, hnew]

theorem LandCtx.isOkClear (H : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5) :
    ∀ e ∈ c'.clear.val, OkP e.2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, fCl, -, -, -, -, -, -, -, -, -, -, -, -, cCl, -⟩ := H.fields
  have I := H.hI0
  have hcl := H.clr
  unfold landFold at hcl
  rw [lfold_cl] at hcl
  intro e he w hw
  rw [fCl] at he
  have hm : (e.1.val, e.2.val) ∈ clV.val.map (fun e => (e.1.val, e.2.val)) := List.mem_map_of_mem he
  rw [hcl] at hm
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨e', he', hq⟩ := List.mem_map.1 hm
    simp only [Prod.mk.injEq] at hq
    rw [cCl] at he'
    have h2 : e.2 = e'.2 := (alloc.vec.Vec.eq_iff _ _).mpr hq.2.symm
    rw [h2] at hw
    exact I.okClear e' he' w hw
  · unfold clearOf at hm
    obtain ⟨i, -, hi⟩ := List.mem_filterMap.1 hm
    dsimp only at hi
    split at hi
    · simp only [Option.some.injEq, Prod.mk.injEq] at hi
      have hw' : w ∈ e.2.val := hw
      rw [← hi.2] at hw'
      exact H.ho.2.2 w (List.mem_of_mem_drop (List.mem_of_mem_take hw'))
    · cases hi
end Refine.MoulinMajorityFull.Packed
