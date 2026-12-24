import MoulinProg.SRead
import MoulinProg.SSeal
import MoulinProg.SEng
import MoulinProg.SParts
import MoulinProg.SFormA
import MoulinProg.OJudge
import MoulinProg.SCasesA
/-! A step of a run before its outputs, case by case. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (o : Ops) (U : Setup) (P : SP) (rid : Y) (J : Join) (y : Got)
noncomputable section

theorem over_dead {U : Setup} {P : SP} (h : P.dead = true) : Over U P := by
  intro o e inp msg
  unfold call
  exact if_pos h
theorem over_of {U : Setup} {P : SP} (hr : P.rid.isSome) (hc : P.cs = none) (hp : P.phases = [])
    (h1 : P.t.dead P.i = true ∨ (U.par P.hd).stop P.i ≤ (P.t.tr P.i).length)
    (h2 : ¬ (P.hd.kind = .batch ∧ ¬ P.t.dead P.i = true ∧ (P.t.tr P.i).length < (U.par P.hd).k + 6))
    (h3 : ¬ (P.hd.kind = .batch ∧ 3 ≤ P.round ∧ ¬ P.t.dead P.i = true ∧ (P.cs.getD []).length < (U.par P.hd).k + 9 ∧
      (P.i ∈ (U.par P.hd).S ∨ P.round < (U.par P.hd).k + 8))) : Over U P := by
  intro o e inp msg
  obtain ⟨rid, er⟩ := Option.isSome_iff_exists.1 hr
  have sp : stepPlan U P = none := by
    unfold stepPlan
    simp only [er, hc]
    exact if_pos h1
  unfold call
  dsimp only
  by_cases d : P.dead = true
  · exact if_pos d
  · rw [if_neg d]
    cases e
    case first => exact if_pos hr
    case step => simp only [sp, Option.bind_none]
    case begin => simp only [er, hc]
    case assist => simp only [er, hc]
    case phase => simp only [er, hc]
    case free => simp only [phaseAt, hp, List.zipIdx_nil, List.find?_nil]
    case close =>
      simp only [er, hc]
      split
      · exact if_pos h2
      · rfl
    case handed =>
      dsimp only
      split
      · exact if_pos h3
      · rfl
    all_goals rfl
theorem over_inner {U : Setup} {P : SP} (hr : P.rid.isSome) (hc : P.cs = none) (hp : P.phases = []) (h : P.t.dead P.i = true) : Over U P := by
  exact over_of hr hc hp (.inl h) (fun c => c.2.1 h) fun c => c.2.2.1 h
/-- A place that keeps nothing has sent its last message. -/
theorem over_left {U : Setup} {P : SP} (ok : (U.par P.hd).Ok) (hr : P.rid.isSome) (hc : P.cs = none) (hp : P.phases = []) (hk : ¬ (U.par P.hd).keeps P.i)
    (hl : (P.t.tr P.i).length = (U.par P.hd).stop P.i) (hn : P.round = (P.t.tr P.i).length + 2) : Over U P := by
  by_cases k : P.hd.kind = .batch
  · have p : (U.par P.hd).pk ∧ P.i ∉ (U.par P.hd).S := Classical.byContradiction fun c =>
      hk ⟨.inl (by show P.hd.kind ≠ _; rw [k]; decide), c⟩
    have s : (U.par P.hd).stop P.i = (U.par P.hd).k + 6 := by
      unfold Par.stop
      rw [if_neg (by show P.hd.kind ≠ _; rw [k]; decide), if_pos p]
    exact over_of hr hc hp (.inr (by omega)) (fun c => by omega) fun c => c.2.2.2.2.elim p.2 (by omega)
  · exact over_of hr hc hp (.inr (by omega)) (fun c => k c.1) fun c => k c.1
/-- The next th, the blocks for Gauss, the view, and the reply as the process keeps it. -/
def thOf : Y := pubH o (.view P.th { y.1.x.com with aux := [y.2.2] })
def omOf' : Om := newOm o P rid (thOf o P y) (P.t.tr P.i).length y.1.x.com.word
def viewOf : View := view (alone (U.par P.hd) P.i).C (omOf' o P rid y) P.i J
def innerOf : Reply :=
  let R := U.par P.hd; let r := (P.t.tr P.i).length; let c : Common := { y.1.x.com with aux := [y.2.2] }
  ⟨innerCom P r c (innerWord o R P rid r c.word), { y.1.x.prv with ok := runChecks o R P r y.1 }⟩
def OwnRun : Prop := ∀ L, (U.par P.hd).lst (P.t.tr P.i).length = some L → P.i ∈ L.snd →
  y.1.x.com.ents P.i = ((U.par P.hd).send (view (alone (U.par P.hd) P.i).C P.ω P.i J) P.share P.i (P.t.tr P.i)).ent
/-- The senders of tags by rising place, the name of the tags, and the places whose tag is false. -/
def sendersOf : List Place := match (U.par P.hd).lst (P.t.tr P.i).length with
  | some ⟨some _, snd, rcv, _⟩ => if P.i ∈ rcv then snd.filter (· ≠ P.i) else []
  | _ => []
def nameOf : Tn := (((U.par P.hd).lst (P.t.tr P.i).length).bind (·.nm)).getD .dealt
def badRun : List Place := (sendersOf U P).filter fun j => y.1.tags j ≠ tag o P P.th (nameOf U P) j P.i j (y.1.x.com.ents j)
/-- The tags that go with the message m on the replies tr. -/
def tagsOut (th : Y) (n : Nat) (m : Msg) : List (Place × Bytes) := match (U.par P.hd).lst n with
  | some ⟨some nm, snd, rcv, _⟩ => if P.i ∈ snd then mkTags o P th ((rcv.filter (· ≠ P.i)).map fun j => (nm, j, m.ent)) else []
  | _ => []
/-- t is the inner state after the reply x. -/
def After (t : RunSt) (x : Reply) : Prop := t.tr P.i = P.t.tr P.i ++ [x] ∧ t.join P.i = P.t.join P.i ∧ t.dead P.i = false
def Stops (r : Res) (a : RAns K) : Prop := r.1 = a ∧ r.2.2 = none ∧ Over U r.2.1

theorem om_zero (hω : P.ω.1 = zeroOm.1 ∧ P.ω.2.1 = zeroOm.2.1) :
    (omOf' o P rid y).1 = zeroOm.1 ∧ (omOf' o P rid y).2.1 = zeroOm.2.1 := by
  unfold omOf' Spec.newOm
  split
  · exact ⟨rfl, rfl⟩
  · split
    · split
      · exact ⟨rfl, rfl⟩
      · exact hω
    · exact hω
/-- What follows the inner step. -/
def finish (z : RunOut × RunSt) : Res :=
  match z.1 with
  | .msg m => emit o U { P with th := thOf o P y, ω := omOf' o P rid y, t := z.2 } ({ m with seeds := [] },
      mkTags o P (thOf o P y) ((z.2.tags.take (z.2.tags.length - P.t.tags.length)).map fun g : Tag => (g.nm, g.j, g.x)))
      (if m.seeds = [] then [] else (audOf (U.par P.hd) ((z.2.tr P.i).map Reply.com)).map fun c => P.seeds.getD c [])
  | .pass w cs u => passed o U { P with th := thOf o P y, t := z.2, cs := some cs, out := w } cs u
  | .complaint j => (.complaint j, { P with t := z.2 }, none)
  | _ => Spec.still { P with t := z.2 }
theorem finish_msg (m : Msg) (tr : List Reply) (g : List Tag) :
    finish o U P rid y (.msg m, { P.t with tr := E2E.upd P.t.tr P.i tr, tags := g ++ P.t.tags }) =
      emit o U { P with th := thOf o P y, ω := omOf' o P rid y, t := { P.t with tr := E2E.upd P.t.tr P.i tr, tags := g ++ P.t.tags } }
        ({ m with seeds := [] }, mkTags o P (thOf o P y) (g.map fun g : Tag => (g.nm, g.j, g.x)))
        (if m.seeds = [] then [] else (audOf (U.par P.hd) (tr.map Reply.com)).map fun c => P.seeds.getD c []) := by
  unfold finish
  dsimp only
  rw [List.length_append, Nat.add_sub_cancel, List.take_left, show E2E.upd P.t.tr P.i tr P.i = tr from if_pos rfl]
theorem nil_of_len {v : E2E.Vec} (h : v.Len (0, 0)) : v = .nil := by
  obtain ⟨a, b⟩ := v
  obtain ⟨h1, h2⟩ := h
  cases (List.eq_nil_of_length_eq_zero h1 : a = [])
  cases (List.eq_nil_of_length_eq_zero h2 : b = [])
  rfl
theorem run_eq (hr : P.rid = some rid) (hc : P.cs = none) (hd : P.t.dead P.i = false) (hl : (P.t.tr P.i).length < (U.par P.hd).stop P.i)
    {rc : Nat} (hy : (runPlan (U.par P.hd) P.i (P.t.tr P.i).length rc).Fits y) :
    reply o U P y.1 y.2.1 y.2.2 = if ¬ Received o U P y then refuse P
      else finish o U P rid y ((alone (U.par P.hd) P.i).step (omOf' o P rid y) P.t (.reply P.i (innerOf o U P rid y))) := by
  have w : Word.outer y.1.x.com.word = true := by
    have := hy.2.2.1
    generalize y.1.x.com.word = w at this
    cases w <;> first | rfl | exact this.elim
  have c : RO.Clean ((((U.par P.hd).lst (P.t.tr P.i).length).map (·.snd)).getD []) { y.1.x.com with aux := [y.2.2] } := fun j hj => by
    have := (hy.2.2.2.2.1 j).1
    refine nil_of_len ?_
    dsimp only [runPlan] at this
    generalize (U.par P.hd).lst (P.t.tr P.i).length = L at this hj
    cases L with
    | none => exact this
    | some L => exact (show on L.snd (L.len j) j = (0, 0) from if_neg hj) ▸ (show (y.1.x.com.ents j).Len (on L.snd (L.len j) j) from this)
  have e : reply o U P y.1 y.2.1 y.2.2 = run o U P rid y.1 y.2.1 y.2.2 := by
    unfold reply
    simp only [hr, hc]
  rw [e]
  unfold run
  dsimp only
  rw [if_neg (by rw [hd]; intro a; rcases a with a | a; exact nomatch a; omega)]
  unfold Spec.receive
  dsimp only
  by_cases a : Received o U P y
  · exact ((if_neg (not_not_intro a)).trans (if_neg (not_not_intro ⟨w, c⟩))).trans (if_neg (not_not_intro a)).symm
  · exact (if_pos a).trans (if_pos a).symm
theorem false_bad : Al.falseOf (U.par P.hd) P.i (P.t.tr P.i).length (innerOf o U P rid y) = badRun o U P y := by
  have hk : ∀ nm snd rcv len, (U.par P.hd).lst (P.t.tr P.i).length = some ⟨some nm, snd, rcv, len⟩ → P.i ∈ rcv →
      (innerOf o U P rid y).prv.ok = Spec.checks o P P.th nm snd y.1.x.com.ents y.1.tags := fun nm snd rcv len e c => by
    show Spec.runChecks o (U.par P.hd) P (P.t.tr P.i).length y.1 = _
    unfold Spec.runChecks
    rw [e]
    exact if_pos c
  generalize innerOf o U P rid y = x at hk
  unfold Al.falseOf badRun sendersOf nameOf
  generalize (U.par P.hd).lst (P.t.tr P.i).length = L at hk
  rcases L with _ | ⟨_ | nm, snd, rcv, len⟩
  · rfl
  · rfl
  · dsimp only
    by_cases c : P.i ∈ rcv
    · rw [if_pos c, if_pos c, hk _ _ _ _ rfl c, List.filter_filter]
      refine List.filter_congr fun j hj => ?_
      by_cases e : j = P.i <;> simp [Spec.checks, hj, e]
    · rw [if_neg c, if_neg c]
      rfl
theorem tags_out (th : Y) (tr : List Reply) (m : Msg) (hj : J.link = fun _ => true) {n : Nat} (hn : tr.length = n) :
    mkTags o P th (((U.par P.hd).newTags J P.i tr m).map fun g : Tag => (g.nm, g.j, g.x)) = tagsOut o U P th n m := by
  unfold Par.newTags tagsOut
  rw [hn, hj]
  generalize (U.par P.hd).lst n = L
  rcases L with _ | ⟨_ | nm, snd, rcv, len⟩
  · rfl
  · rfl
  · dsimp only
    split
    · simp only [and_true, List.map_map]
      rfl
    · rfl
theorem run_cases (ok : (U.par P.hd).Ok) (me : P.i ∈ (U.par P.hd).places) (hr : P.rid = some rid) (hc : P.cs = none) (hp : P.phases = []) (hd : P.t.dead P.i = false)
    (hj : P.t.join P.i = some J ∧ J.link = (fun _ => true) ∧ J.key = P.share) (hl : (P.t.tr P.i).length < (U.par P.hd).stop P.i)
    (hω : P.ω.1 = zeroOm.1 ∧ P.ω.2.1 = zeroOm.2.1) {rc : Nat} (hy : (runPlan (U.par P.hd) P.i (P.t.tr P.i).length rc).Fits y) :
    let R := U.par P.hd; let tr := P.t.tr P.i; let x := innerOf o U P rid y; let v := viewOf o U P rid J y; let th := thOf o P y
    let r := reply o U P y.1 y.2.1 y.2.2; let m := R.send v P.share P.i (tr ++ [x])
    v.s = (view (alone R P.i).C P.ω P.i J).s ∧
    (¬ (Received o U P y ∧ R.Form P.i tr.length x ∧ OwnRun U P J y) → Stops U r .quiet) ∧
    (Received o U P y → R.Form P.i tr.length x → OwnRun U P J y →
      (∀ j, (badRun o U P y).head? = some j → Stops U r (if P.hd.kind = .batch then .complaint j else .quiet)) ∧
      (badRun o U P y = [] → ¬ R.test (tr.map (·.com)) x.com → Stops U r .quiet) ∧
      (badRun o U P y = [] → R.test (tr.map (·.com)) x.com → ∃ t, After P t x ∧
        if tr.length + 1 = R.stop P.i ∧ R.keeps P.i then
          r = passed o U { P with th := th, t := t, cs := some ((tr ++ [x]).map (·.com)), out := R.out v P.i (tr ++ [x]) }
            ((tr ++ [x]).map (·.com)) (R.conv v P.i (R.out v P.i (tr ++ [x])))
        else r = emit o U { P with th := th, ω := omOf' o P rid y, t := t } ({ m with seeds := [] }, tagsOut o U P th (tr.length + 1) m)
          (if m.seeds = [] then [] else (audOf R ((tr ++ [x]).map (·.com))).map fun c => P.seeds.getD c []))) := by
  intro R tr x v th r m
  have ω' := om_zero o P rid y hω
  have es : v.s = (view (alone R P.i).C P.ω P.i J).s := by
    show Strm.mk _ _ = Strm.mk _ _
    rw [ω'.1, ω'.2, hω.1, hω.2]
  have own : (∀ L, R.lst tr.length = some L → P.i ∈ L.snd → x.com.ents P.i = (R.send v J.key P.i tr).ent) ↔ OwnRun U P J y := by
    rw [hj.2.2, Al.ent_view es]
    exact Iff.rfl
  have er : r = if ¬ Received o U P y then refuse P else finish o U P rid y ((alone R P.i).step (omOf' o P rid y) P.t (.reply P.i x)) :=
    run_eq o U P rid y hr hc hd hl hy
  have st := Al.step_reply (R := R) (omOf' o P rid y) P.t J x hj.1 hd hl
  rw [show Al.falseOf R P.i (P.t.tr P.i).length x = badRun o U P y from false_bad o U P rid y] at st
  have hs : P.rid.isSome := by rw [hr]; rfl
  have ov : Over U { P with t := { P.t with dead := E2E.upd P.t.dead P.i true } } := over_inner hs hc hp (if_pos rfl)
  have go : ∀ z, Received o U P y → (alone R P.i).step (omOf' o P rid y) P.t (.reply P.i x) = z → r = finish o U P rid y z :=
    fun z a e => (er.trans (if_neg (not_not_intro a))).trans (congrArg (finish o U P rid y) e)
  refine ⟨es, fun h => ?_, fun h1 h2 h3 => ?_⟩
  · by_cases a : Received o U P y
    · rw [go _ a (st.trans (if_pos fun c => h ⟨a, c.1, own.1 c.2⟩))]
      exact ⟨rfl, rfl, ov⟩
    · rw [er.trans (if_pos a)]
      exact ⟨rfl, rfl, over_dead rfl⟩
  replace st := st.trans (if_neg (not_not_intro ⟨h2, own.2 h3⟩))
  refine ⟨fun j e => ?_, fun e c => ?_, fun e c => ?_⟩
  · obtain ⟨l, el⟩ := List.head?_eq_some_iff.1 e
    rw [el] at st
    dsimp only at st
    by_cases k : P.hd.kind = .batch
    · rw [if_pos (show R.kind = .batch from k)] at st
      rw [if_pos k, go _ h1 st]
      exact ⟨rfl, rfl, ov⟩
    · rw [if_neg (show ¬ R.kind = .batch from k)] at st
      rw [if_neg k, go _ h1 st]
      exact ⟨rfl, rfl, ov⟩
  · rw [e] at st
    rw [go _ h1 (st.trans (if_neg c))]
    exact ⟨rfl, rfl, ov⟩
  · rw [e] at st
    replace st := (st.trans (if_pos c)).trans (Al.emit_eq ..)
    have n : (P.t.tr P.i ++ [x]).length = tr.length + 1 := List.length_append
    by_cases b : tr.length + 1 = R.stop P.i ∧ R.keeps P.i
    · exact ⟨{ P.t with tr := E2E.upd P.t.tr P.i (tr ++ [x]) }, ⟨if_pos rfl, rfl, hd⟩,
        (if_pos b).mpr (go _ h1 (st.trans (if_pos ⟨n.trans b.1, b.2⟩)))⟩
    · refine ⟨{ P.t with tr := E2E.upd P.t.tr P.i (tr ++ [x]), tags := R.newTags J P.i (tr ++ [x]) m ++ P.t.tags }, ⟨if_pos rfl, rfl, hd⟩,
        (if_neg b).mpr ?_⟩
      have e1 := go _ h1 (st.trans (if_neg fun a => b ⟨n.symm.trans a.1, a.2⟩))
      rw [hj.2.2] at e1
      refine e1.trans ?_
      rw [← tags_out o U P J th (tr ++ [x]) m hj.2.1 n]
      exact finish_msg o U P rid y m (tr ++ [x]) _
/-- The blocks that the engines and the conversion read. -/
theorem view_dithers {ks : Vec} (ok : (U.par P.hd).Ok) (h0 : P.t.tr P.i = [])
    (hs : P.seeds = (if P.hd.kind = .batch ∧ P.i ∈ (U.par P.hd).D then List.range (nPairs (U.par P.hd)) else []).map (seedAt ks)) :
    Dithers o (U.par P.hd) P.i rid ks (viewOf o U P rid J y).blk y.1.x.com.word := by
  intro b hb hk hi c hc n k
  have l := Al.nPairs_le ok hk
  have e : omOf' o P rid y = omOf (P.seeds.zipIdx.map fun c => o.ro (.key c.1 (.dither rid b P.i c.2))) := by
    unfold omOf' Spec.newOm
    rw [hb, h0, if_neg fun a => nomatch a.2]
    exact if_pos ⟨hk, rfl⟩
  unfold viewOf view
  dsimp only
  rw [dif_pos ⟨by omega, n.isLt, k.isLt⟩, e, hs, if_pos ⟨hk, hi⟩]
  simp [omOf, hc]
theorem view_wide (hk : P.hd.kind = .keygen) (hl : (P.t.tr P.i).length = 21) (n : Fin 2816) (u : Fin 21) :
    (viewOf o U P rid J y).blk 0 n u = ((o.ro (.key (derive o P.sv (.seed (thOf o P y) P.i 0)) .wide)).2.2.2 (n, u)).val := by
  have e : omOf' o P rid y = omOf [o.ro (.key (derive o P.sv (.seed (thOf o P y) P.i 0)) .wide)] := by
    unfold omOf' Spec.newOm
    exact if_pos ⟨hk, hl⟩
  unfold viewOf view
  dsimp only
  rw [dif_pos ⟨by omega, n.isLt, u.isLt⟩, e]
  rfl
/-- Opened seeds are seeds of this place. -/
theorem audited_seeds {ks : Vec} {v : View} {key : E2E.Vec} {tr : List Reply} (ok : (U.par P.hd).Ok)
    (hs : P.seeds = (if P.hd.kind = .batch ∧ P.i ∈ (U.par P.hd).D then List.range (nPairs (U.par P.hd)) else []).map (seedAt ks))
    (hm : ((U.par P.hd).send v key P.i tr).seeds ≠ []) :
    ((audOf (U.par P.hd) (tr.map (·.com))).map fun c => P.seeds.getD c []) = (audOf (U.par P.hd) (tr.map (·.com))).map (seedAt ks) := by
  refine List.map_congr_left fun c hc => ?_
  have l := Al.aud_lt _ c hc
  rw [hs, if_pos (show P.hd.kind = .batch ∧ P.i ∈ (U.par P.hd).D from Al.seeds_ne hm)]
  simp [l]
/-- The last message of a place is the one after which it keeps nothing. -/
theorem leaves_iff (ok : (U.par P.hd).Ok) (me : P.i ∈ (U.par P.hd).places) {r : Nat} (hn : P.round = r + 2) (hl : r < (U.par P.hd).stop P.i) :
    Spec.Leaves U P ↔ r + 1 = (U.par P.hd).stop P.i ∧ ¬ (U.par P.hd).keeps P.i := by
  unfold Spec.Leaves Par.keeps
  unfold Par.stop at hl ⊢
  have ek : (U.par P.hd).kind = P.hd.kind := rfl
  by_cases i : P.i ∈ (U.par P.hd).S
  · cases k : P.hd.kind <;> simp [ek, k, i, hn] <;> omega
  · by_cases p : (U.par P.hd).pk
    · have k : P.hd.kind = .batch := p.1
      simp [ek, k, i, p, hn]
    · have k : P.hd.kind = .reshare := Classical.byContradiction fun k => i (by
        rwa [Par.places, ok.N_nil k p, List.append_nil] at me)
      simp [ek, k, i, p]
end
end Threshold.JPf
