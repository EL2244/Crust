import MoulinProg.OStart
/-! The entries begin and assist. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem not_taken {os : Ops} {U : Setup} {P : SP} {cs : List Common} {k : Key} {own : Bool} {inp msg : Bytes} (h : ¬ Takes U P own inp msg) :
    (if inp.length % 2 = 0 ∧ msg ≠ [] then Spec.begin os U P cs k own (inp.take 32) (codesOf (inp.drop 32)) msg else Spec.still P) = Spec.still P := by
  split
  · next ev => unfold Spec.begin; exact if_pos fun g => h ⟨⟨ev.1, g.2.2.2.2.1, g.2.2.2.2.2.1⟩, g.2.2.2.2.2.2, g.2.1, head_some.2 ⟨ev.2, g.1⟩⟩
  · rfl
theorem did_bnd {os : Ops} {W : Num → Com} {U : Setup} {a : Moulin.Entry} {r : Spec.Res} {pub pub' sec' : Vec} {l : Nat} {ms : Events}
    (h : Did W U os a r pub pub' sec' l ms) : Bnd pub' 256 :=
  (State.four (show State eng W U os r.2.1 pub' sec' from h.2.2.2.2.2.2.2) h.2.2.2.2.2.1).1.base.bnd.1
theorem j_begin.none (o : Ops) (W : Num → Com) (U : Setup) (pub sec inp msg priv coins : Vec)
    (hr : Rep eng W U o Option.none (pub.toList, sec.toList)) :
    j_begin.Gives O [pub, sec, inp, msg, priv, coins] fun tr => Idle (Rep eng W U o) (pub.toList, sec.toList) tr := by
  have h : pub.toList.headD 0 = 0 := hr.1
  have h0 : rd pub 0 = 0 := by rw [← getD_toList]; cases e : pub.toList <;> simp_all
  have r := idle_of (Rp := Rep eng W U o) (s := (pub.toList, sec.toList)) h hr
  vc_start
  vc_call takes_other O (pub := pub) (by omega)
  vc_split
  · vc
    exact r
  · exact absurd h_j_takes hc
theorem j_begin.some {os : Ops} (T : Tied O os) (W : Num → Com) (U : Setup) (P : SP) (pub sec inp msg priv coins : Vec)
    (h : State eng W U os P pub sec) (bi : Bnd inp 256) (bm : Bnd msg 256) :
    j_begin.Gives O [pub, sec, inp, msg, priv, coins] fun tr =>
      Acts W (Rep eng W U os) .begin (pub.toList, sec.toList) (call os U P .begin inp.toList msg.toList) tr := by
  obtain ⟨rp, p0⟩ := state_rep h
  by_cases h4 : rd pub 0 = 4
  case neg =>
    rw [(h.idle h4 _ _).1.1]
    vc_start
    vc_call takes_other O h4
    vc_split
    · vc
      exact acts_still rp
    · exact absurd h_j_takes hc
  obtain ⟨s4, hs⟩ := h.four h4
  obtain ⟨k, nm, ek, en, hr, hpk⟩ := s4.key
  have s0 := s4.sizes
  unfold Sizes at s0
  have bp := s4.base.bnd.1
  have bs := s4.base.bnd.2
  rcases hs with ⟨lv, rid, ky, rdy⟩ | ⟨dd, al, ⟨w, hw⟩, V, un, sh⟩
  case inr =>
    have N : j_takes.Does O [1] _ _ := takes_spec O true (s4.pctx hr hw [] un) sh (s4.hctx [] un P.pk) h4 bi bm s4.heads
    rw [over_of_dead dd]
    vc_start
    vc_call N
    clear N sh
    vc_split
    · vc
      exact acts_still rp
    vc_step 1
    vc_split
    · vc
      exact acts_of [[0]] (List.prefix_refl _) rfl nofun (killed dd p0 fun n => rd_zeros) nofun
        fun pk c => absurd c (not_born (by rw [rd_wr_same p0]; decide) pk)
      exact absurd rfl hc
  obtain ⟨_, cs, k', ec, lc, ek', sh, hw, hx⟩ := rdy.batch
  cases ek.symm.trans ek'
  have N : j_takes.Does O [1] _ _ := takes_spec O (P := P) true (s4.pctx hr hw P.phases P.unused) sh (s4.hctx P.phases P.unused P.pk) h4 bi bm s4.heads
  have ce : call os U P .begin inp.toList msg.toList = if inp.toList.length % 2 = 0 ∧ msg.toList ≠ [] then
      Spec.begin os U P cs k true (inp.toList.take 32) (codesOf (inp.toList.drop 32)) msg.toList else Spec.still P := by
    unfold call; dsimp only; rw [if_neg (by rw [lv.alive.1]; nofun), ky.rid_eq.1, ec, ek]; rfl
  rw [ce]
  have al := lv.alive.2
  clear ce hx hw sh
  vc_start
  vc_call N
  clear N
  vc_split
  · rw [h_j_takes, bit_eq_zero] at hc
    rw [not_taken hc]
    vc
    exact acts_still rp
  rw [h_j_takes, bit_eq_zero, Classical.not_not] at hc
  have N := start_spec O T (a := .begin) (by simp) ⟨s4, lv, ky, rdy⟩ ⟨ec, ek⟩ bi bm hc
  rw [if_pos ⟨hc.1.1, (head_some.1 hc.2.2.2).1⟩]
  vc_step 1
  vc_split
  vc_split
  · exact absurd hc (by decide)
  vc_step 1
  vc_call N
  have D := h_j_start
  have A := D.acts (sec := sec_0)
  obtain ⟨-, d1, d2, -, -, -, d3, d4⟩ := D
  have d5 := d2.1
  have bq : Bnd pub 256 := did_bnd h_j_start
  have ew : Num.le (slice pub 9008 8).toList 0 8 = word pub_0 9008 := word_slice.trans d3
  vc_step 1
  have e8 := h_load64.1
  vc
  · rw [show w = 108800 + word pub_0 9008 by omega]
    first | exact A | simpa only [List.nil_append, List.cons_append, List.append_assoc] using A
  all_goals first | omega | (have := h_load64.1; omega)
theorem j_assist.none (o : Ops) (W : Num → Com) (U : Setup) (pub sec inp msg priv coins : Vec)
    (hr : Rep eng W U o Option.none (pub.toList, sec.toList)) :
    j_assist.Gives O [pub, sec, inp, msg, priv, coins] fun tr => Idle (Rep eng W U o) (pub.toList, sec.toList) tr := by
  have h : pub.toList.headD 0 = 0 := hr.1
  have h0 : rd pub 0 = 0 := by rw [← getD_toList]; cases e : pub.toList <;> simp_all
  have r := idle_of (Rp := Rep eng W U o) (s := (pub.toList, sec.toList)) h hr
  vc_start
  vc_call takes_other O (pub := pub) (by omega)
  vc_split
  · vc
    exact r
  · exact absurd h_j_takes hc
theorem j_assist.some {os : Ops} (T : Tied O os) (W : Num → Com) (U : Setup) (P : SP) (pub sec inp msg priv coins : Vec)
    (h : State eng W U os P pub sec) (bi : Bnd inp 256) (bm : Bnd msg 256) :
    j_assist.Gives O [pub, sec, inp, msg, priv, coins] fun tr =>
      Acts W (Rep eng W U os) .assist (pub.toList, sec.toList) (call os U P .assist inp.toList msg.toList) tr := by
  obtain ⟨rp, p0⟩ := state_rep h
  by_cases h4 : rd pub 0 = 4
  case neg =>
    rw [(h.idle h4 _ _).1.2]
    vc_start
    vc_call takes_other O h4
    vc_split
    · vc
      exact acts_still rp
    · exact absurd h_j_takes hc
  obtain ⟨s4, hs⟩ := h.four h4
  obtain ⟨k, nm, ek, en, hr, hpk⟩ := s4.key
  have s0 := s4.sizes
  unfold Sizes at s0
  have bp := s4.base.bnd.1
  have bs := s4.base.bnd.2
  rcases hs with ⟨lv, rid, ky, rdy⟩ | ⟨dd, al, ⟨w, hw⟩, V, un, sh⟩
  case inr =>
    have N : j_takes.Does O [0] _ _ := takes_spec O false (s4.pctx hr hw [] un) sh (s4.hctx [] un P.pk) h4 bi bm s4.heads
    rw [over_of_dead dd]
    vc_start
    vc_call N
    clear N sh
    vc_split
    · vc
      exact acts_still rp
    vc_step 1
    vc_split
    · vc
      exact acts_of [[0]] (List.prefix_refl _) rfl nofun (killed dd p0 fun n => rd_zeros) nofun
        fun pk c => absurd c (not_born (by rw [rd_wr_same p0]; decide) pk)
      exact absurd rfl hc
  obtain ⟨_, cs, k', ec, lc, ek', sh, hw, hx⟩ := rdy.batch
  cases ek.symm.trans ek'
  have N : j_takes.Does O [0] _ _ := takes_spec O (P := P) false (s4.pctx hr hw P.phases P.unused) sh (s4.hctx P.phases P.unused P.pk) h4 bi bm s4.heads
  have ce : call os U P .assist inp.toList msg.toList = if inp.toList.length % 2 = 0 ∧ msg.toList ≠ [] then
      Spec.begin os U P cs k false (inp.toList.take 32) (codesOf (inp.toList.drop 32)) msg.toList else Spec.still P := by
    unfold call; dsimp only; rw [if_neg (by rw [lv.alive.1]; nofun), ky.rid_eq.1, ec, ek]; rfl
  rw [ce]
  have al := lv.alive.2
  clear ce hx hw sh
  vc_start
  vc_call N
  clear N
  vc_split
  · rw [h_j_takes, bit_eq_zero] at hc
    rw [not_taken hc]
    vc
    exact acts_still rp
  rw [h_j_takes, bit_eq_zero, Classical.not_not] at hc
  have N := start_spec O T (a := .assist) (by simp) ⟨s4, lv, ky, rdy⟩ ⟨ec, ek⟩ bi bm hc
  rw [if_pos ⟨hc.1.1, (head_some.1 hc.2.2.2).1⟩]
  vc_step 1
  vc_split
  vc_split
  · exact absurd hc (by decide)
  vc_step 1
  vc_call N
  have D := h_j_start
  have A := D.acts (sec := sec_0)
  obtain ⟨-, d1, d2, -, -, -, d3, d4⟩ := D
  have d5 := d2.1
  have bq : Bnd pub 256 := did_bnd h_j_start
  have ew : Num.le (slice pub 9008 8).toList 0 8 = word pub_0 9008 := word_slice.trans d3
  vc_step 1
  have e8 := h_load64.1
  vc
  · rw [show w = 108800 + word pub_0 9008 by omega]
    first | exact A | simpa only [List.nil_append, List.cons_append, List.append_assoc] using A
  all_goals first | omega | (have := h_load64.1; omega)
end Threshold.JPf
