import MoulinProg.OBegin
import MoulinProg.OFree
/-! Byte 0 stays 4 at begin, assist and free. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

def Four (tr : Events) : Prop := ∃ s, stored tr = Option.some s ∧ s.1.head? = Option.some 4
theorem head_four {a : Vec} : a.toList.head? = Option.some 4 ↔ rd a 0 = 4 := by
  rw [← getD_toList]; cases a.toList <;> simp
theorem four_of (rv : List (List Nat)) {a : Vec} {b x y : Bytes} (h : rd a 0 = 4) : Four (rv.map .reveal ++ [.commit (a.toList, b), .reply x y]) :=
  ⟨_, (trace_facts rv x y).2.2.2.2, head_four.2 h⟩
theorem Did.four {os : Ops} {W : Num → Com} {U : Setup} {a : Moulin.Entry} {r : Spec.Res} {pub pub' sec' : Vec} {l : Nat} {ms : Events}
    (h : Did W U os a r pub pub' sec' l ms) (x : Bytes) : Four (ms ++ [.commit (pub'.toList, sec'.toList), .reply x []]) := by
  obtain ⟨⟨rv, rfl, -⟩, -, -, -, -, h6, -⟩ := h
  exact four_of rv h6
theorem begin_four {os : Ops} (T : Tied O os) {W : Num → Com} {U : Setup} {P : SP} {rid : Y} {pub sec inp msg priv coins : Vec}
    (up : Up W U os P rid pub sec) (bi : Bnd inp 256) (bm : Bnd msg 256) : j_begin.Gives O [pub, sec, inp, msg, priv, coins] Four := by
  obtain ⟨s4, lv, ky, rdy⟩ := id up
  have h4 := s4.four
  obtain ⟨k, nm, ek, en, hr, hpk⟩ := s4.key
  have s0 := s4.sizes
  unfold Sizes at s0
  have bp := s4.base.bnd.1
  have bs := s4.base.bnd.2
  obtain ⟨_, cs, k', ec, lc, ek', sh, hw, hx⟩ := rdy.batch
  cases ek.symm.trans ek'
  have N : j_takes.Does O [1] _ _ := takes_spec O (P := P) true (s4.pctx hr hw P.phases P.unused) sh (s4.hctx P.phases P.unused P.pk) h4 bi bm s4.heads
  have al := lv.alive.2
  clear hx hw sh
  vc_start
  vc_call N
  clear N
  vc_split
  · vc
    exact four_of [] h4
  rw [h_j_takes, bit_eq_zero, Classical.not_not] at hc
  have N := start_spec O T (a := .begin) (by simp) up ⟨ec, ek⟩ bi bm hc
  vc_step 1
  vc_split
  vc_split
  · exact absurd hc (by decide)
  vc_step 1
  vc_call N
  have D := h_j_start
  have A := D.four
  obtain ⟨-, d1, d2, -, -, -, d3, d4⟩ := D
  have d5 := d2.1
  have bq : Bnd pub 256 := did_bnd h_j_start
  have ew : Num.le (slice pub 6832 8).toList 0 8 = word pub_0 6832 := word_slice.trans d3
  vc_step 1
  have e8 := h_load64.1
  vc
  · first | exact A _ | simpa only [List.nil_append, List.cons_append, List.append_assoc] using A _
  all_goals first | omega | (have := h_load64.1; omega)
theorem assist_four {os : Ops} (T : Tied O os) {W : Num → Com} {U : Setup} {P : SP} {rid : Y} {pub sec inp msg priv coins : Vec}
    (up : Up W U os P rid pub sec) (bi : Bnd inp 256) (bm : Bnd msg 256) : j_assist.Gives O [pub, sec, inp, msg, priv, coins] Four := by
  obtain ⟨s4, lv, ky, rdy⟩ := id up
  have h4 := s4.four
  obtain ⟨k, nm, ek, en, hr, hpk⟩ := s4.key
  have s0 := s4.sizes
  unfold Sizes at s0
  have bp := s4.base.bnd.1
  have bs := s4.base.bnd.2
  obtain ⟨_, cs, k', ec, lc, ek', sh, hw, hx⟩ := rdy.batch
  cases ek.symm.trans ek'
  have N : j_takes.Does O [0] _ _ := takes_spec O (P := P) false (s4.pctx hr hw P.phases P.unused) sh (s4.hctx P.phases P.unused P.pk) h4 bi bm s4.heads
  have al := lv.alive.2
  clear hx hw sh
  vc_start
  vc_call N
  clear N
  vc_split
  · vc
    exact four_of [] h4
  rw [h_j_takes, bit_eq_zero, Classical.not_not] at hc
  have N := start_spec O T (a := .assist) (by simp) up ⟨ec, ek⟩ bi bm hc
  vc_step 1
  vc_split
  vc_split
  · exact absurd hc (by decide)
  vc_step 1
  vc_call N
  have D := h_j_start
  have A := D.four
  obtain ⟨-, d1, d2, -, -, -, d3, d4⟩ := D
  have d5 := d2.1
  have bq : Bnd pub 256 := did_bnd h_j_start
  have ew : Num.le (slice pub 6832 8).toList 0 8 = word pub_0 6832 := word_slice.trans d3
  vc_step 1
  have e8 := h_load64.1
  vc
  · first | exact A _ | simpa only [List.nil_append, List.cons_append, List.append_assoc] using A _
  all_goals first | omega | (have := h_load64.1; omega)
theorem free_four {o : Ops} (T : Tied O o) {W : Num → Com} {U : Setup} {P : SP} {rid : Y} {pub sec inp msg priv coins : Vec}
    (up : Up W U o P rid pub sec) (bi : Bnd inp 256) (al : (call o U P .free inp.toList msg.toList).2.1.dead = false) :
    j_free.Gives O [pub, sec, inp, msg, priv, coins] Four := by
  obtain ⟨s4, lv, ky, rdy⟩ := up
  have h4 := s4.four
  have sz := s4.sizes
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, -⟩ := id sz
  have bp := s4.base.bnd.1
  have bs := s4.base.bnd.2
  obtain ⟨_, cs, k, ec, lc, ek, sh, -⟩ := rdy.batch
  have f := find_spec O sh z1 ⟨by omega, bp⟩ h4 bi
  have ce : call o U P .free inp.toList msg.toList = match phaseAt P (inp.toList.headD 255), valsRead 10 (inp.toList.drop 3) with
      | Option.some y, Option.some x => if rd inp 2 ≤ 1 then Spec.free o P y.2 y.1 (rd inp 1) (rd inp 2 = 1) x else Spec.still P
      | _, _ => Spec.still P := by
    unfold call; dsimp only; rw [if_neg (by rw [lv.alive.1]; nofun), getD_toList, getD_toList]
    cases phaseAt P (inp.toList.headD 255) <;> cases valsRead 10 (inp.toList.drop 3) <;> rfl
  rw [ce] at al
  by_cases i48 : inp.size = 48
  case neg => exact free_idle O f (.inr i48) (four_of [] h4)
  rw [if_pos (by omega)] at f
  rw [show inp.toList.headD 255 = rd inp 0 from headD_drop (n := 0) (by omega)] at al
  cases e : phaseAt P (rd inp 0) with
  | none => rw [e] at f; exact free_idle O f (.inl rfl) (four_of [] h4)
  | some y =>
  rw [e] at f al
  obtain ⟨φ, t⟩ := y
  obtain ⟨hφ, ov⟩ : P.phases[t]? = Option.some φ ∧ φ.over = false := (phaseAt_some e).1
  refine free_core O T sh sz (s4.fctx lv ky rdy) bp bs bi ⟨hφ, ov⟩ (rdy.held (by omega) ec ⟨hφ, ov⟩).1 i48 f _ (fun _ => four_of [] h4)
    fun x hx b1 => ⟨fun pub' sec' _ a => four_of [] ((a.head 0 (by omega)).trans h4), fun z _ hj r3 ne => ?_,
      fun pub' sec' m rv _ _ _ _ _ a => four_of rv ((a.head 0 (by omega)).trans h4)⟩
  rw [hx] at al
  dsimp only at al
  rw [if_pos b1] at al
  unfold Spec.free at al
  dsimp only at al
  rw [if_neg (by omega), if_neg (not_not_intro r3), if_neg ne] at al
  cases al
end Threshold.JPf
