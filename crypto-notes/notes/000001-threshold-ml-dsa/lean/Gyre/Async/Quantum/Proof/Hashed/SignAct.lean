import Gyre.Async.Proof.Signing.AgreeDealNear
import Gyre.Async.Proof.Signing.SignsCorrupt
import Gyre.Async.Quantum.Proof.Hashed.SignFine
import Gyre.Async.Quantum.Proof.Hashed.SignInv
import Gyre.Async.Quantum.Proof.Hashed.Turn
open Gyre.Async.Hashed.Turn Gyre.Async.Rename
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Sign
open Gyre.Async Gyre.Async.Ctx Gyre.Async.Basic Gyre.Async.JoinRun Gyre.Async.JoinRun.Kg Gyre.Async.Dealing
open Gyre.Async.Rename.DA (forwarded actRebuild_eq)
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] {c : Ctx K A ℕ} {σ τ : State ℕ A}
  {x : Proc ℕ A} {au au' : ℕ → Signed ℕ A → Bool} {r : Res ℕ A} {D : Digs ℕ A}

def bare : Way A := ⟨fun _ _ => [], fun _ => [], fun _ => []⟩
variable {e : List (Leaf ℕ A) → List (Leaf ℕ A)} {W : Sid ℕ A → ℕ → Header ℕ A → Way A} (J : Dealing.Inv c τ)
  (C : Closes D c τ e W) (R : (flip e).Rel c c) {s : Sid ℕ A} {i : ℕ}
theorem place_lt {j : ℕ} (hj : j ∈ s.members) : s.members.idxOf j < 2 ^ Plan.lg s.m :=
  (List.idxOf_lt_length_of_mem hj).trans_le (Plan.le_two_pow_lg _)
include C R
theorem header_close {prev N ks sh} (d : Dealing.Dealt τ s i (c.mkHeader s i prev N ks sh)) :
    header D c s i prev N ks sh = (flip e).hd (c.mkHeader s i prev N ks sh) := by
  have e1 : (s.positions.map fun l => if l ∈ s.members ∧ l ≠ i then rootOn D s (prev.length + 1) i l
      (c.mkRoot s i prev N l (keyOf ks l) (c.mkItem s i prev N ks sh l)) else []) =
      (positionRoots c s i prev N ks sh).map (flip e).G := by
    rw [positionRoots, List.map_map]
    refine List.map_congr_left fun l _ => ?_
    simp only [Function.comp_apply]
    split_ifs with k
    · have := C.tree _ _ _ _ d k.1 k.2
      rw [rootOf_mkHeader k.1 k.2] at this
      exact this.symm
    · exact C.nil.symm
  have e2 : (positionRoots c s i prev N ks sh).map (flip e).G ++ [root s (prev.length + 1) i (sumName c s i prev N)
      (tree D (Plan.lg s.m) (totalDigs D (totals c (c.colW s i prev N (positionRoots c s i prev N ks sh)) s i prev N ks sh)))] =
      (c.mkHeader s i prev N ks sh).roots.map (flip e).G := by
    have := C.sum _ _ _ d
    rw [sumOn, sumsOf_mk] at this
    rw [roots_mkHeader, List.map_append, List.map_singleton]
    exact congrArg (_ ++ [·]) this.symm
  simp only [header, e1, R.colW, e2, R.masked, R.forms, R.coefW]
  rfl
variable {H : Header ℕ A} (d : Dealing.Dealt τ s i H) {l : ℕ}
include d
theorem rootOf_close (hl : l ∈ s.members) (hi : l ≠ i) : rootOf ((flip e).hd H) l = rootOn D s H.b i l (rootOf H l) :=
  (Turn.rootOf_hd R ..).trans (C.tree _ _ _ _ d hl hi)
theorem rooted_close {tot} (hl : l ∈ s.members) (ht : c.totalAt s i H l = some tot) :
    rooted D c (W s i H) s i ((flip e).hd H) l = true := by
  have k := ht
  unfold totalAt at k
  simp only [rooted, C.way _ _ _ d, wayOf, ht, Option.getD_some, Turn.hd_prev, Turn.hd_N, Turn.hd_b]
  split_ifs at k ⊢
  · exact decide_eq_true (Option.some.inj k).symm
  obtain ⟨z, h1, rfl⟩ := Option.map_eq_some_iff.1 k
  obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 h1
  obtain ⟨h2, h3⟩ := of_decide_eq_true h2
  obtain ⟨g1, g2, -⟩ := Play.path_spec D (Plan.lg s.m) (totalDigs D (sumsOf s H)) _ (place_lt hl)
  refine decide_eq_true ⟨h3, g1, ?_⟩
  have hz : ¬ z.l = 0 := by
    have := (members_bounds hl).1
    rw [h2, totLeaf]
    dsimp only
    omega
  rw [List.getD_eq_getElem?_getD, totalDigs, List.getElem?_map, show (sumsOf s H)[_]? = _ from h1, Option.map_some,
    Option.getD_some, if_neg hz] at g2
  rw [← h2, totalDigs, g2, ← totalDigs, ← sumOn, ← C.sum _ _ _ d, Turn.hd_roots, sumsOf, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_map]
  cases H.roots[s.n]? with
  | none => exact C.nil.symm
  | some _ => rfl
theorem scored_close {k} (ha : c.agree s i H l k = true) : scored c (W s i H) s i ((flip e).hd H) l k = true := by
  obtain ⟨-, tot, h1, h2⟩ := agree_spec ha
  simp only [scored, C.way _ _ _ d, wayOf, h1, Option.getD_some, Turn.score_eq R, Turn.weighs_eq R]
  exact decide_eq_true h2
include J
theorem agree_close {k h} (hl : l ∈ s.members) (hi : l ≠ i) (ha : c.agree s i H l k = true) :
    agree D c (W s i H) s i ((flip e).hd H) l h k = true := by
  simp only [agree, scored_close C R d ha, Bool.and_true, decide_eq_true_eq]
  have e1 : (rootOf H l).getLast? = some (keyLeaf s H.b i l k) := by
    rw [List.getLast?_eq_getElem?, (root_last J d hl hi).2]
    exact (agree_spec ha).1
  simp only [C.way _ _ _ d, wayOf, if_pos (And.intro hl hi), List.getLast?_concat, e1, Option.elim_some, Turn.hd_b]
theorem valid_close {h lf} (k : c.leafOk .none s i H l h lf = true) :
    valid D c (W s i H) s i ((flip e).hd H) l h lf = true := by
  obtain ⟨hl, hi, hh, at', n1, n2, n3, n4, rfl⟩ := leafOk_spec k
  obtain ⟨h1, tot, h2, h3⟩ := leafOk_total k
  obtain ⟨g1, g2, -⟩ := Play.path_spec D (Plan.lg s.m) ((rootOf H l).dropLast.map (leafDig D)) _ (place_lt hh)
  simp only [valid, leads, Bool.and_eq_true, decide_eq_true_eq, rooted_close C R d hl h2, Turn.weighs_eq R,
    rootOf_close C R d hl hi]
  simp only [C.way _ _ _ d, wayOf, if_pos (And.intro hl hi), h2, Option.getD_some]
  refine ⟨⟨⟨⟨trivial, ⟨⟨hl, hi, hh⟩, n1, by simpa [stub] using n2, n3, n4, rfl⟩,
    (List.length_append ..).trans (congrArg (· + 1) g1), ?_⟩, h1⟩, trivial⟩, h3⟩
  have lt := List.idxOf_lt_length_of_mem hh
  rw [leafAt, if_pos hh] at at'
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_dropLast,
    if_pos (by rw [(root_last J d hl hi).2]; exact lt), at', Option.map_some, Option.getD_some] at g2
  rw [rootOn, show (stub D lf).h = lf.h from rfl, Play.climb_append, g1, Nat.div_eq_of_lt (place_lt hh), if_pos rfl, ← g2]
  rfl
omit J in
theorem pass_close {key item} (p : c.pass s i H l key item = true) :
    pass D c (W s i H) s i ((flip e).hd H) l key item = true := by
  obtain ⟨h1, h2, h3⟩ := totalOk_spec (pass_total p).1
  obtain ⟨hi, hl, -, -, hr⟩ := pass_spec p
  simp only [Ctx.pass, Bool.and_eq_true, decide_eq_true_eq] at p
  simp only [pass, Bool.and_eq_true, decide_eq_true_eq, rooted_close C R d hl h1, scored_close C R d h3, Turn.weighs_eq R,
    rootOf_close C R d hl hi, hr, Turn.hd_roots, R.forms, Turn.ptFrom_eq R]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨by simp only [C.way _ _ _ d, wayOf, h1]; rfl, h2⟩, trivial⟩, trivial⟩, p.1.1.1.1.2⟩, p.1.1.1.2⟩, rfl⟩, p.1.2⟩, p.2⟩
omit d C
theorem act_close (hG : c.Good) (hc : ∀ q, c.cor q = false) (h0 : Kg.Steps c .none .init σ) (hm : x ∈ σ.procs)
    (later : ∀ s i H, Dealing.Dealt σ s i H → Dealing.Dealt τ s i H) {a} (hb : Changed (.deal a : Async.Local ℕ A))
    (h : c.actDealing .none au x a = some r) (ha : ∀ q y, au' q ((flip e).signed y) = au q y) (X : Positioned x)
    (new : ∀ s ks H y, .dealt s ks H ∈ r.facts → c.live x s = some y → Dealing.Dealt τ s y.1 H) :
    ∃ way, ∀ D, Closes D c τ e W →
      act D c .none au' ((flip e).proc x) way ((flip e).local x.party (.deal a)) = some ((flip e).res x.party r) := by
  have I := inv_reach hG h0.reach
  have T : Turn.Reads (flip e) c c au au' x := Turn.reads R ha
  have hO : OneHeld c := fun σ hσ => Top.oneDecision c hG σ hσ
  have inj := Keep.inj_of R
  cases a with
  | state | ask | help | helped => exact hb.elim
  | deal s b ks N =>
    simp only [Ctx.actDealing, Ctx.actDeal, Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, prev, hp, h⟩ := h
    obtain ⟨t, rfl⟩ := ite_some h
    have d := new s ks _ y (List.mem_append_left _ List.mem_cons_self) hy
    simp only [Turn.off, Bool.false_or, Bool.false_and, Bool.or_false] at t
    refine ⟨bare, fun D C => ?_⟩
    simp only [Opn.local, act, dealing, T.live, T.prevFor, hy, hp, Option.bind_some, T.dealtHd, T.fell, Option.isNone_map,
      header_close C R (show Dealing.Dealt τ s y.1 (c.mkHeader s y.1 prev N ks y.2) from d)]
    rw [if_pos t]
    simp only [Opn.res, List.map_append, List.map_cons, List.map_nil, List.map_map, Opn.fact, Function.comp_def, Opn.pay,
      Turn.off, Bool.false_eq_true, if_false]
    rfl
  | good s i H =>
    simp only [Ctx.actDealing, Ctx.actGood, Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, pay, hp, h⟩ := h
    split at h
    swap; · cases h
    rename_i H' key item
    obtain ⟨t, rfl⟩ := ite_some h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Turn.off, Bool.false_or] at t
    have f := got_first c σ (Corrupt.from_of_steps (σ0 := .init) ⟨rfl, rfl, fun _ h => nomatch h⟩ h0.old) x hm _ _ _ _ _ (frame_got hp)
    have p : c.pass s i H y.1 key item = true := (passLoose_none ..).symm.trans t.2
    have d : Dealing.Dealt τ s i H := by
      rcases t.1.1.1 with rfl | t
      · exact later _ _ _ (first_dealt hG hc h0 hm f)
      · exact here_pass hG hc h0 hm J later t p
    refine ⟨W s i H, fun D C => ?_⟩
    simp only [Opn.local, act, dealing, T.live, T.frame, Turn.hd_b, hy, hp, Option.bind_some, Option.map_some, Opn.pay,
      T.counted, T.goodOn, Turn.onHeld_eq R T, pass_close C R d p, t.1.1.2, t.1.2, Bool.and_true]
    rw [if_pos (decide_eq_true (t.1.1.1.imp (congrArg _) fun k => by rw [k]; rfl)), Turn.goodFacts_eq R x.party]
    rfl
  | answer s b k =>
    simp only [Ctx.actDealing, Ctx.actAnswer, Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, H, hH, pay, hp, h⟩ := h
    split at h
    swap; · cases h
    rename_i H' ls
    obtain ⟨t, rfl⟩ := ite_some h
    obtain ⟨⟨ks, _⟩, hd, rfl⟩ := Option.map_eq_some_iff.1 hH
    obtain ⟨-, j, sh, hj, hw⟩ := I.facts x hm _ (Turn.dealtAt_mem hd)
    obtain ⟨rfl, rfl⟩ := (I.once x hm).2 _ _ _ _ _ hj (live_joined hy)
    refine ⟨bare, fun D C => ?_⟩
    simp only [Opn.local, act, dealing, T.live, T.frame, hy, hp, Keep.dealtAt_proc, hd, Option.bind_some, Option.map_some,
      Opn.pay, (Turn.hd_inj R).eq_iff, T.goodCount, T.madeTo, T.firstGood, Option.isNone_map]
    rw [if_pos t]
    simp only [memberSet, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at t
    simp only [Opn.res, List.map_cons, List.map_nil, toPosition_fact (X s y (DA.live_joined hy)), Opn.pay, Opn.sts,
      List.map_filterMap, Option.map_map, Function.comp_def, Turn.off, Bool.false_eq_true, if_false]
    congr 5
    by_cases hh : k ∈ s.members
    swap
    · simp [leafAt, hh]
    simp only [hh, decide_true, Bool.and_true]
    rw [← List.filterMap_eq_map]
    refine List.filterMap_congr fun l hl => ?_
    have hl := (List.mem_filter.1 hl).1
    exact (leafAt_root hh (hw.rootOf (t.1.2.2 l hl) fun h0 => t.1.1.2.1 (h0 ▸ hl))).symm
  | forward s b i l =>
    simp only [Ctx.actDealing, Ctx.actForward, Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, H, hH, pay, hp, h⟩ := h
    split at h
    swap; · cases h
    rename_i n E lvs
    obtain ⟨lf, hf, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨t, rfl⟩ := ite_some h
    have ok := List.find?_some hf
    have e1 := (leafOk_spec ok).2.2.2.2.2.2.2.1
    have one := steps_tidy hG hc h0 x hm _ (frame_got hp)
    have e2 : lvs.find? (fun lf => decide (lf.l = l)) = some lf := by
      obtain ⟨lf', e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨lf, List.mem_of_find?_eq_some hf, decide_eq_true e1⟩ :
        (lvs.find? fun lf => decide (lf.l = l)).isSome)
      rw [e, one lf' (List.mem_of_find?_eq_some e) lf (List.mem_of_find?_eq_some hf)
        ((by simpa using List.find?_some e : lf'.l = l).trans e1.symm)]
    refine ⟨W s i H, fun D C => ?_⟩
    simp only [Opn.local, act, dealing, T.live, T.firstHd, T.frame, hy, hH, hp, Option.map_some, Option.bind_some, Opn.pay,
      e2, Option.filter_some, valid_close J C R (later _ _ _ (first_dealt hG hc h0 hm (firstHd_mem hH).1)) ok, if_true,
      T.madeTo]
    rw [if_pos t]
    simp only [Opn.res, List.map_cons, List.map_nil, toPosition_fact (X s y (DA.live_joined hy)), Opn.pay, Turn.off,
      Bool.false_eq_true, if_false]
  | rebuild s b i js =>
    have ef : forwarded ((flip e).proc x) s b i js = forwarded x s b i js := by
      refine List.filterMap_congr fun h _ => ?_
      rw [T.frame]
      cases x.frame s h (3, none, b, i) with
      | none => rfl
      | some p => cases p <;> rfl
    have er (D : Digs ℕ A) (x : Proc ℕ A) (way) : dealing D c au' x way (.rebuild s b i js) = (c.live x s).bind fun y =>
        (countedHere .none x s b i).bind fun H => (s.party i).bind fun q => let lvs := forwarded x s b i js
        if decide (y.1 ≠ i) && (x.ptsOn s i H).isNone && (c.prevFor .none x s b).isSome &&
            (placesOk .none s lvs && lvs.all fun lf => valid D c way s i H y.1 lf.h lf) &&
            !(s.members.any fun h => x.madeTo s y.1 h (5, none, b, i)) then
          if testHere D c x way s i H y.1 lvs then some { facts := [.keyed s i H ((c.keyFrom s lvs).headD 0),
            .pts s i H ((c.layout s H.prev).map (c.ptFrom s i H y.1 (c.keyFrom s lvs) (c.itemFrom s i H y.1 lvs)))] }
          else some { facts := .failed s b i q ::
            (s.members.filter fun h => decide (h ≠ i)).map fun h => toPosition s y.1 h (.complaint i b (lvs.map (stub D))) }
        else none := rfl
    rw [Ctx.actDealing, actRebuild_eq] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, H, hH, q, hq, h⟩ := h
    obtain ⟨t, h⟩ := Option.ite_none_right_eq_some.1 h
    simp only [Bool.and_eq_true] at t
    have d := here hG hc h0 hm later hH (mem_positions.1 (party_position hq)).1
    have p := t.1.2
    have k : c.testHere .none x s i H y.1 (forwarded x s b i js) = true := by
      by_contra k
      simpa [hc] using fail_corrupt h0.reach I hm hH hq t.1.1.2 (stubsOk_of_leavesOk p) (Bool.eq_false_iff.2 k) hO
    rw [if_pos k] at h
    refine ⟨W s i H, fun D C => ?_⟩
    simp only [Opn.local, act, er, ef, T.live, T.counted, hy, hH, hq, Option.map_some, Option.bind_some, T.ptsOn, T.prevFor,
      T.madeTo]
    rw [Ctx.testHere, Bool.and_eq_true] at k
    rw [Ctx.leavesOk, Bool.and_eq_true] at p
    rw [if_pos (by
      simp only [Bool.and_eq_true, List.all_eq_true]
      exact ⟨⟨t.1.1, p.1, fun lf hl => valid_close J C R d (List.all_eq_true.1 p.2 lf hl)⟩, t.2⟩), if_pos (by
      have lv := leavesOk_spec t.1.2
      obtain ⟨lf, hf⟩ := List.exists_mem_of_length_pos (lv.2.1.symm ▸ Nat.succ_pos s.f : 0 < (forwarded x s b i js).length)
      have sp := leafOk_spec (lv.2.2 lf hf)
      simp only [testHere, Turn.onHeld_eq R T, k.1, agree_close J C R d sp.1 sp.2.1 k.2, Bool.and_true]), ← Option.some.inj h]
    simp only [Opn.res, List.map_cons, List.map_nil, List.append_nil, Opn.fact, Turn.ptFrom_eq R, Turn.itemFrom_eq R,
      Turn.hd_prev]
  | confirm s b i l =>
    simp only [Ctx.actDealing, Ctx.actConfirm, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Bool.and_eq_true,
      Turn.off, Bool.false_or, Bool.not_eq_true', Bool.false_eq_true, if_false] at h
    obtain ⟨y, hy, H, hz, q, hq, lvs, -, ⟨⟨⟨hp, -⟩, hok⟩, hfail⟩, -⟩ := h
    simpa [hc] using fail_corrupt h0.reach I hm hz hq hp hok hfail hO
  | relay s b i l js =>
    simp only [Ctx.actDealing, Ctx.actRelay, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Bool.and_eq_true,
      Turn.off, Bool.false_or] at h
    obtain ⟨y, hy, H, hz, q, hq, t, -⟩ := h
    simpa [Ctx.honest, hq, hc] using failed_corrupt I hm t.1.1.1.1.1.1 hO
end Gyre.Async.Hashed.Sign
