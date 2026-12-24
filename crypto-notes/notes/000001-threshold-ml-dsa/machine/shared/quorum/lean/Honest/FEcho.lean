import Honest.FPhDef
import Honest.BRead
/-! The counted opening with silent holders. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical
open MM.Share (groups)
open Sig.Assemble (toq matVec)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section
variable {o : Ops} {U : Setup} {hd : E2E.Head} {k : Key} {x : Nat → Int} {d : BatchDraw} {a : Sec} {rs : RS} {wh : List Fq}
  {P : Place → SP} {q : Req} {th : Y}

theorem echo_text (h : Ready o U hd k x d a rs wh P) {len : Nat} {v : Vec} {nm : Tn} {y : Place → Vec} {i : Place}
    (hi : i ∈ (U.par hd).S) (hv : v.Len (len, 0)) (r : Bytes) :
    (postForm (U.par hd).S (.echo, len, 0) i).read (Text.enc ⟨[], { ent := v }, tagsFor o U (P i) th nm y⟩ ++ r) =
      ⟨[], { ent := v }, tagsFor o U (P i) th nm y⟩ := by
  have tf := tagsFor_form o U h.team hi th nm y
  have z : Vec.nil.Len (0, 0) := ⟨rfl, rfl⟩
  exact Form.read_enc (F := { ent := (len, 0), to := (U.par hd).S.filter (· ≠ i) })
    ⟨rfl, fun _ m => absurd m List.not_mem_nil, z, hv, z, z, fun _ => ⟨z, z⟩, rfl, rfl, tf.1, tf.2⟩ r
/-- The reply to the texts of X is read as the true list e with enough valid tags, at a process Q with the keys of place j. -/
theorem echo_counted (h : Ready o U hd k x d a rs wh P) {X : List Place} (hX : X.Nodup ∧ X ⊆ (U.par hd).S ∧ 2 * (U.par hd).f < X.length)
    {len key : Nat} {b : Place → Bytes} {sum : Bytes} {e : Place → Vec} {v : List FP} {nm : Tn} (hl : len < 2 ^ 32) (hv : v.length = len)
    (he : ∀ i ∈ (U.par hd).S, (e i).Len (len, 0)) (fit : FitVec (U.par hd).f (U.par hd).S e ⟨v, []⟩)
    (hb : ∀ i ∈ X, ∃ r, b i = Text.enc ⟨[], { ent := e i }, tagsFor o U (P i) th nm fun _ => e i⟩ ++ r) (hs : Octs key sum) :
    let R := U.par hd; let c : Common := ⟨.nil, fun i => if i ∈ R.S then e i else .nil, .none, []⟩
    through' R X len b 0 = v ∧ (valV R.S c.ents (len, 0)).p = v ∧ ∀ j ∈ X, ∀ Q : SP, Q.hd = hd → Q.i = j → Q.pk = (P j).pk →
      ∃ y : RReply, (echoPlan U Q (len, 0) key 0).read (echoReply R X len b sum j) = some (y, sum, []) ∧ y.x.com = c ∧
        Counted R j (e j) len c (checks o Q th nm R.S c.ents y.tags) := by
  intro R c
  have g := h.grp
  have tx : ∀ i ∈ X, echoed R len b i = ⟨[], { ent := e i }, tagsFor o U (P i) th nm fun _ => e i⟩ := fun i hi => by
    obtain ⟨r, hr⟩ := hb i hi
    unfold echoed
    rw [hr]; exact echo_text h (hX.2.1 hi) (he i (hX.2.1 hi)) r
  have fs := fun t => fit_sub g.dp (X := X) ⟨hX.1, hX.2.1, by have := hX.2.2; omega⟩ (fit.1 t)
  have ip : ∀ t y, interp ptP X (fun i => (echoed R len b i).m.ent.p.getD t 0) y = interp ptP X (fun i => (e i).p.getD t 0) y :=
    fun t y => interp_congr (fun i hi => by rw [tx i hi]) y
  have t0 : through' R X len b 0 = v := by
    have u : through' R X len b 0 = tab len (v.getD · 0) := PB.Alg.tab_congr fun t _ => (ip t 0).trans (fs t).1
    have u' := fo_tab_self v 0
    rw [hv] at u'
    exact u.trans u'
  have t1 : ∀ i ∈ R.S, (⟨through' R X len b (ptP i), []⟩ : Vec) = e i := fun i hi => by
    have l := he i hi
    have l1 : (e i).p.length = len := l.1
    have l2 : (e i).q = [] := List.eq_nil_of_length_eq_zero l.2
    have u : through' R X len b (ptP i) = tab len ((e i).p.getD · 0) := PB.Alg.tab_congr fun t _ => (ip t _).trans ((fs t).2 i hi)
    have u' := fo_tab_self (e i).p 0
    rw [l1] at u'
    rw [u, u', ← l2]
  have en : (fun i => if i ∈ R.S then (⟨through' R X len b (ptP i), []⟩ : Vec) else .nil) = c.ents := by
    funext i
    show _ = if i ∈ R.S then e i else .nil
    by_cases m : i ∈ R.S
    · rw [if_pos m, if_pos m, t1 i m]
    · rw [if_neg m, if_neg m]
  have ce : ∀ i ∈ R.S, c.ents i = e i := fun i hi => if_pos hi
  have fc : FitVec R.f R.S c.ents ⟨v, []⟩ := fitVec_congr fit ce
  refine ⟨t0, by rw [fitVec_val g fc ⟨hv, rfl⟩], fun j hj Q q1 q2 q3 => ?_⟩
  have js := hX.2.1 hj
  let tg : Place → Bytes := fun i => if i ∈ R.S ∧ i ≠ j then (if i ∈ X then (echoed R len b i).tag j else List.replicate 32 0) else []
  have tv : ∀ i ∈ X, i ≠ j → tg i = tag o (P i) th nm i j j (e i) := fun i hi ne => by
    show (if i ∈ R.S ∧ i ≠ j then (if i ∈ X then (echoed R len b i).tag j else List.replicate 32 0) else []) = _
    rw [if_pos ⟨hX.2.1 hi, ne⟩, if_pos hi, tx i hi]
    show ((tagsFor o U (P i) th nm fun _ => e i).lookup j).getD [] = _
    rw [tagsFor_look o U h.team g.nodup (hX.2.1 hi), if_pos ⟨js, Ne.symm ne⟩]
  have G : (Q.at U).G = R.S := by
    have k : ¬ hd.kind = .reshare := by rw [h.ok.2.1]; decide
    show (if Q.hd.kind = .reshare then (U.par Q.hd).N else (U.par Q.hd).S) = _
    rw [q1, if_neg k]
  have z : Vec.nil.Len (0, 0) := ⟨rfl, rfl⟩
  refine ⟨⟨⟨c, noPriv⟩, tg⟩, ?_, rfl, fun i hi => if_neg hi, z, rfl, fun i hi => by rw [ce i hi]; exact he i hi, ce j js, ?_,
    (fitVec_open g fc _).1⟩
  · have w := wire_roots (pl := { rc := 0 }) (pl' := echoPlan U Q (len, 0) key 0) rfl (⟨⟨c, noPriv⟩, tg⟩, sum, [])
    have w0 : echoReply R X len b sum j = ({ rc := 0 } : Plan).wire (⟨⟨c, noPriv⟩, tg⟩, sum, []) := by
      unfold echoReply; rw [en]
    rw [w0, w]
    refine read_wire (small_echo U Q ⟨hl, by simp⟩ key 0) ?_
    refine ⟨z, fun u => absurd u Bool.false_ne_true, rfl, rfl, fun i => ⟨?_, z, z, z, rfl, ?_⟩, rfl, z, hs, rfl⟩
    · show Vec.Len (c.ents i) (on (Q.at U).G (len, 0) i)
      rw [G]; unfold on
      by_cases m : i ∈ R.S
      · rw [if_pos m, ce i m]; exact he i m
      · rw [if_neg m, show c.ents i = .nil from if_neg m]; exact z
    · have tq : (echoPlan U Q (len, 0) key 0).tag i ↔ i ∈ R.S ∧ i ≠ j := by
        show (i ∈ (Q.at U).G ∧ i ≠ Q.i) ↔ _
        rw [G, q2]
      by_cases m : i ∈ R.S ∧ i ≠ j
      · rw [if_pos (tq.2 m)]
        show Octs 32 (tg i)
        by_cases mx : i ∈ X
        · rw [tv i mx m.2]; exact octs_take _ _
        · rw [show tg i = List.replicate 32 0 from (if_pos m).trans (if_neg mx)]
          exact ⟨List.length_replicate .., fun u hu => by rw [List.eq_of_mem_replicate hu]; omega⟩
      · rw [if_neg fun u => m (tq.1 u)]
        exact if_neg m
  · have l := (hX.1.erase j).length_le_of_subset (l₂ := R.S.filter (checks o Q th nm R.S c.ents tg)) fun i hi => by
      obtain ⟨ne, mx⟩ := (hX.1.mem_erase_iff).1 hi
      have ms := hX.2.1 mx
      refine List.mem_filter.2 ⟨ms, ?_⟩
      unfold Spec.checks
      rw [decide_eq_true_eq, q2]
      refine ⟨ms, ne, (tv i mx ne).trans ?_⟩
      unfold tag
      rw [ce i ms, q3, h.team.pk i ms j js (Ne.symm ne)]
    rw [List.length_erase_of_mem hj] at l
    have := hX.2.2
    show 2 * (U.par hd).f ≤ (R.S.filter (checks o Q th nm R.S c.ents tg)).length
    omega
end
end Threshold.Moulin.Hon
