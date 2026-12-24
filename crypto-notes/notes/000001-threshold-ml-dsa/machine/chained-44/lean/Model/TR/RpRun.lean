import Model.TR.RpD
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
set_option linter.unusedVariables false
attribute [local irreducible] zeros form rwrite sWrite emit sEmit mkTags
variable {K : Kem1} [Tb K] {c : Cx} {x y : SB K} {z : RW K} {σ : Sh K} {s : RWorld K} {h : Nat} {P : RProc K} {u : Msg} {ρ : Rec K}

noncomputable def simPass (c : Cx) (σ : Sh K) (h : Nat) (P P' : RProc K) (rid : Y) (sd : Option Nat) (x' : Reply) (cs : List Common) : SP K :=
  match P.hd.kind, P.hd.kh with
  | .keygen, _ => if rid ∉ σ.w.kgs ∧ c.cap.kg ≤ σ.w.kgs.length then .fail else
      sEmit c.cd c.U c.cap c.nk c.cm { σ with w := { σ.w with kgs := if rid ∈ σ.w.kgs then σ.w.kgs else σ.w.kgs ++ [rid] } } h
        { P := P', rid := rid, x := some x', seed := sd } { sum := zeros 2097 2097 }
  | .batch, _ => if rid ∉ σ.w.bats ∧ c.cap.blk < σ.w.blocks + P.hd.K / 4 then .fail else
      sEmit c.cd c.U c.cap c.nk c.cm { σ with w := { σ.w with
          bats := if rid ∈ σ.w.bats then σ.w.bats else rid :: σ.w.bats
          blocks := if rid ∈ σ.w.bats then σ.w.blocks else σ.w.blocks + P.hd.K / 4 } } h
        { P := P', rid := rid, x := some x', seed := sd, tl := toG c.U P .load } { ent := zeros 2048 (1024 * P.hd.K) }
  | .reshare, some k => sWrite c.cd c.U c.cap c.nk c.cm σ h P' rid cs k x'
  | .reshare, none => .fail
theorem rpPassed {xr sum rc th wd ok sd ω o cs fst t'} (A : Parts K) (H : RInv c s x σ z) (hP : s.procs[h]? = some P)
    (R : AtRest c s x σ P u ρ) (r2 : P.round ≠ 2) (tk : Took c x P ρ.rid xr sum rc th wd ok sd ω)
    (st : stepOf c P ω (inner P xr rc wd ok) = (.pass o cs fst, t'))
    (ln : P.hd.kind = .keygen → fst.p.length = (zeros 2097 2097).p.length ∧ fst.q.length = (zeros 2097 2097).q.length) :
    Tri c (Lost c.U) (rpassed c.U c.cap c.E s h { P with th := th, t := t', cs := some cs, out := o } ρ.rid cs fst)
      (simPass c σ h P (eraseP { P with th := th, t := t', cs := some cs, out := o }) ρ.rid sd (inner P xr rc wd ok) cs) x z (Rel c) := by
  unfold rpassed simPass
  rw [H.shadow]
  cases hk : P.hd.kind with
  | keygen =>
    dsimp only
    by_cases cp : ρ.rid ∉ s.kgs ∧ c.cap.kg ≤ s.kgs.length
    · rw [if_pos cp]; exact Tri.fail
    rw [if_neg cp, if_neg (show ¬ (ρ.rid ∉ (erase s).kgs ∧ c.cap.kg ≤ (erase s).kgs.length) from cp)]
    have C : Counts c s { s with kgs := if ρ.rid ∈ s.kgs then s.kgs else s.kgs ++ [ρ.rid] } P.hd ρ.rid := by
      refine ⟨rfl, ?_, .inl ⟨rfl, rfl⟩⟩
      dsimp only; split
      · exact ⟨fun _ a => a, H.inv.kgs.2.1, H.inv.kgs.2.2.1⟩
      · rename_i a
        refine ⟨fun _ b => List.mem_append_left _ b, List.nodup_append.2 ⟨H.inv.kgs.2.1, by simp, fun u b v d e => ?_⟩, ?_⟩
        · rw [List.mem_singleton.1 d] at e; exact a (e ▸ b)
        · have : ¬ c.cap.kg ≤ s.kgs.length := fun q => cp ⟨a, q⟩
          simp; omega
    have := rpPass (v := fst) (ph := zeros 2097 2097) A H hP R C r2 tk st (by rw [hk]; decide)
      (by rw [if_pos hk]; exact ⟨by dsimp only; split <;> simp [*], rfl⟩) (ln hk) { sum := fst } { sum := zeros 2097 2097 } []
      (by rw [if_pos hk]; exact ⟨rfl, rfl, rfl⟩) _ rfl
    rw [List.map_nil, show ∀ a b d, mkTags (K := K) a b d [] = .ret [] from fun _ _ _ => by unfold mkTags; rfl] at this
    exact this
  | batch =>
    dsimp only
    by_cases cp : ρ.rid ∉ s.bats ∧ c.cap.blk < s.blocks + P.hd.K / 4
    · rw [if_pos cp]; exact Tri.fail
    rw [if_neg cp, if_neg (show ¬ (ρ.rid ∉ (erase s).bats ∧ c.cap.blk < (erase s).blocks + P.hd.K / 4) from cp),
      rpTagsFor th .load (form c.E o P.share.sec (.load (rhoAt P.hd.kh) P.hd.K)) _ fun j => by
        show _ = syms (RProc.at c.U _).f _ j; unfold RProc.at; simp only [hk, reduceCtorEq, if_false]]
    have C : Counts c s { s with
        bats := if ρ.rid ∈ s.bats then s.bats else ρ.rid :: s.bats
        blocks := if ρ.rid ∈ s.bats then s.blocks else s.blocks + P.hd.K / 4 } P.hd ρ.rid := by
      refine ⟨rfl, ⟨fun _ a => a, H.inv.kgs.2.1, H.inv.kgs.2.2.1⟩, ?_⟩
      dsimp only
      by_cases a : ρ.rid ∈ s.bats
      · rw [if_pos a, if_pos a]; exact .inl ⟨rfl, rfl⟩
      · rw [if_neg a, if_neg a]; exact .inr ⟨rfl, a, rfl, Nat.le_of_not_lt fun q => cp ⟨a, q⟩⟩
    have nk : ¬ P.hd.kind = .keygen := by rw [hk]; decide
    exact rpPass (v := form c.E o P.share.sec (.load (rhoAt P.hd.kh) P.hd.K)) (ph := zeros 2048 (1024 * P.hd.K)) A H hP R C r2 tk st (by rw [hk]; decide)
      (by rw [if_neg nk]; exact ⟨by dsimp only; split <;> simp [*], rfl⟩) (by
        simp only [form, tab, zeros, List.length_map, List.length_range, List.length_replicate, true_and]
        generalize P.hd.K = n
        induction n with
        | zero => rfl
        | succ n ih => rw [List.range_succ (n := n), List.flatMap_append, List.length_append, ih, List.flatMap_singleton, List.length_map,
            List.length_range]; omega)
      { ent := form c.E o P.share.sec (.load (rhoAt P.hd.kh) P.hd.K) } { ent := zeros 2048 (1024 * P.hd.K) } (toG c.U P .load) (by rw [if_neg nk]; exact ⟨rfl, rfl, rfl⟩) _ rfl
  | reshare =>
    obtain ⟨k, kh⟩ := Option.isSome_iff_exists.1 (R.core.static.kh (by rw [hk]; decide)).1
    have := A.writeR c s x σ z h P u ρ xr sum rc th wd ok sd ω o cs fst k H hP R hk kh tk (by rw [st])
    rw [st] at this
    simp only [kh]; exact this
theorem rpSends {xr sum rc th wd ok sd ω m J} (A : Parts K) (H : RInv c s x σ z) (hP : s.procs[h]? = some P)
    (R : AtRest c s x σ P u ρ) (rd : P.round = 2 + (P.t.tr P.i).length) (tk : Took c x P ρ.rid xr sum rc th wd ok sd ω)
    (jl : J.link = fun _ => true) (x' : Reply) (hx : x' = inner P xr rc wd ok) (tr : List Reply) (htr : tr = P.t.tr P.i ++ [x'])
    (em : m = (c.U.par P.hd).send (view (alone (c.U.par P.hd) P.i).C ω P.i J) J.key P.i tr) (t' : RunSt)
    (ht : t' = { P.t with tr := upd P.t.tr P.i tr, tags := (alone (c.U.par P.hd) P.i).newTags J P.i tr m ++ P.t.tags })
    (st : stepOf c P ω x' = (.msg m, t')) (tl : List (Tn × Id))
    (htl : tl = ((alone (c.U.par P.hd) P.i).newTags J0 P.i tr {}).map fun g : Tag => (g.nm, g.j)) :
    Tri c (Lost c.U) ((mkTags P.pk P.i th ((t'.tags.take (t'.tags.length - P.t.tags.length)).map fun g : Tag => (g.nm, g.j, g.x))).bind
        fun tg => emit c.U s h { P with th := th, ω := ω, t := t' } ρ.rid ({ m with seeds := [] }, tg) (audited (c.U.par P.hd) P m (t'.tr P.i)))
      (.get fun b => sEmit c.cd c.U c.cap c.nk c.cm { σ with shown := early b (eraseP P) th (P.t.tr P.i).length tl ++ σ.shown } h
        { P := eraseP { P with th := th, t := { P.t with tr := upd P.t.tr P.i tr } }, rid := ρ.rid, x := some x', seed := sd, tl := tl }
        ((c.U.par P.hd).send V0 .nil P.i tr) (audited (c.U.par P.hd) (eraseP P) ((c.U.par P.hd).send V0 .nil P.i tr) tr)) x z (Rel c) := by
  have e1 : (t'.tags.take (t'.tags.length - P.t.tags.length)).map (fun g : Tag => (g.nm, g.j, g.x)) =
      tl.map fun e => (e.1, e.2, tval (P.at c.U).f e.1 m.ent e.2) := by
    rw [ht, htl]; simp only [List.length_append, Nat.add_sub_cancel, List.take_left', rpNewTags _ _ jl _ _ (P.at c.U).f]
  have e2 : t'.tr P.i = tr := by rw [ht]; exact rpUpd _ _ _
  have e3 : audited (c.U.par P.hd) P m (t'.tr P.i) = hsOf c { P with th := th, ω := ω, t := t' } m := rfl
  have e4 : eraseP { P with th := th, t := { P.t with tr := upd P.t.tr P.i tr } } = eraseP { P with th := th, ω := ω, t := t' } := by
    rw [ht]; rfl
  rw [e1, ← audited_send (c.U.par P.hd) (view (alone (c.U.par P.hd) P.i).C ω P.i J) V0 J.key .nil, ← em, e4]
  rw [show audited (c.U.par P.hd) P m tr = hsOf c { P with th := th, ω := ω, t := t' } m by rw [← e3, e2], e3, rpSig H]
  refine rpEmit (P' := { P with th := th, ω := ω, t := t' }) (u := m)
    (ρ := { P := eraseP { P with th := th, ω := ω, t := t' }, rid := ρ.rid, x := some x', seed := sd, tl := tl })
    A.emit H hP R (rpCounts H _ _) (rpSame P) ⟨rfl, rfl⟩ rfl (.inr (Option.some_ne_none _)) (P.t.tr P.i).length
    ⟨fun r => by have : P.round = 2 := r; omega, fun r e he => ?_⟩ (fun y' g => ?_) fun t e => ?_
  · have en : m.ent = .nil := by rw [em, htr, List.eq_nil_of_length_eq_zero r]; exact rpEnt3 _ _ _ _ _
    rw [htl] at he
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 he
    unfold Par.newTags at hg; split at hg
    · rename_i el; split at hg
      · obtain ⟨j, _, rfl⟩ := List.mem_map.1 hg
        rw [htr, List.length_append, r, alone_lst] at el; unfold Par.lst Par.lstP at el
        rw [if_pos (show 0 + [x'].length = 1 from rfl), if_pos (show 0 + [x'].length = 1 from rfl)] at el
        split at el <;> cases el <;> exact en
      · cases hg
    · cases hg
  · subst hx
    have co := Core.run (sk := 0) (R.grow g).core (tk.grow R.core.pk_lt R.core.static.sv_lt R.core.seeds_lt g) (m := m) (by rw [st]) _ rfl
    rw [st] at co
    dsimp only at co; rw [e2, ← htl] at co
    exact co
  · rw [em]; exact shape_send _ _ _ _ _ _ _ _ _ e

noncomputable def simTail (c : Cx) (σ : Sh K) (h : Nat) (P : RProc K) (rid th : Y) (last : Vec) (sd : Option Nat) (x' : Reply) : SP K :=
  let R := c.U.par P.hd; let tr := P.t.tr P.i
  let no := fun (a : RAns K) =>
    (.ret (a, { σ with w := σ.w.put h (eraseP { P with t := { P.t with dead := upd P.t.dead P.i true } }) }) : SP K)
  match verdict R P.i tr last x' with
  | .drop => no .quiet
  | .complain j => no (if R.kind = .batch then .complaint j else .quiet)
  | .ok _ =>
    if ¬ (tr.length + 1 = R.stop P.i ∧ R.keeps P.i) then
      let tl := ((alone R P.i).newTags J0 P.i (tr ++ [x']) {}).map fun g : Tag => (g.nm, g.j)
      .get fun b => sEmit c.cd c.U c.cap c.nk c.cm { σ with shown := early b (eraseP P) th tr.length tl ++ σ.shown } h
        { P := eraseP { P with th := th, t := { P.t with tr := upd P.t.tr P.i (tr ++ [x']) } }, rid := rid, x := some x', seed := sd, tl := tl }
        (R.send V0 .nil P.i (tr ++ [x'])) (audited R (eraseP P) (R.send V0 .nil P.i (tr ++ [x'])) (tr ++ [x']))
    else simPass c σ h P (eraseP { P with
      th := th, t := { P.t with tr := upd P.t.tr P.i (tr ++ [x']) }, cs := some ((tr ++ [x']).map Reply.com) }) rid sd x'
      ((tr ++ [x']).map Reply.com)
noncomputable def realTail (c : Cx) (s : RWorld K) (h : Nat) (P : RProc K) (rid th : Y) (ω : Om) (y : RunOut × RunSt) : RP K :=
  match y.1 with
  | .msg m => (mkTags P.pk P.i th ((y.2.tags.take (y.2.tags.length - P.t.tags.length)).map fun g : Tag => (g.nm, g.j, g.x))).bind fun tg =>
      emit c.U s h { P with th := th, ω := ω, t := y.2 } rid ({ m with seeds := [] }, tg) (audited (c.U.par P.hd) P m (y.2.tr P.i))
  | .pass o cs first => rpassed c.U c.cap c.E s h { P with th := th, t := y.2, cs := some cs, out := o } rid cs first
  | .complaint j => .ret (.complaint j, s.put h { P with t := y.2 })
  | _ => still (s.put h { P with t := y.2 })
theorem rpTail {xr sum rc th wd ok sd ω last} (A : Parts K) (H : RInv c s x σ z) (hP : s.procs[h]? = some P) (R : AtRest c s x σ P u ρ)
    (hc : P.cs = none) (hl : (P.t.tr P.i).length < (c.U.par P.hd).stop P.i) (hla : P.round ≠ 2 → last = u.ent)
    (dr : Drawn x.1 P ρ.rid th (P.t.tr P.i).length xr.x.com.word sd ω)
    (tk : ∀ e, verdict (c.U.par P.hd) P.i (P.t.tr P.i) last (inner P xr rc wd ok) = .ok e → Took c x P ρ.rid xr sum rc th wd ok sd ω) :
    Tri c (Lost c.U) (realTail c s h P ρ.rid th ω (stepOf c P ω (inner P xr rc wd ok)))
      (simTail c σ h P ρ.rid th last sd (inner P xr rc wd ok)) x z (Rel c) := by
  have sy := R.says H.inv.toInv0
  obtain ⟨J, hJ, jl, jk, _, em⟩ := sy.join
  have em := (em hc).1
  have St := sy.static
  have rd : P.round = 2 + (P.t.tr P.i).length := by rw [sy.round]; unfold csOf; rw [hc]; simp
  have own : ((c.U.par P.hd).send (view (alone (c.U.par P.hd) P.i).C ω P.i J) J.key P.i (P.t.tr P.i)).ent = u.ent := by
    rw [rpOwn St dr, jk, ← em]
  have vd : ∀ x', verdict (c.U.par P.hd) P.i (P.t.tr P.i) u.ent x' = verdict (c.U.par P.hd) P.i (P.t.tr P.i) last x' := fun x' => by
    by_cases r2 : P.round = 2
    · have : (c.U.par P.hd).lst (P.t.tr P.i).length = none := by
        rw [show (P.t.tr P.i).length = 0 by omega]
        have : 1 ≤ (c.U.par P.hd).k := by unfold Par.k; split <;> omega
        unfold Par.lst Par.lstP
        repeat' split
        all_goals first | rfl | omega
      unfold verdict; simp only [this, reduceCtorEq, false_imp_iff, implies_true]
    · rw [hla r2]
  generalize hx : inner P xr rc wd ok = x' at tk ⊢
  have st := step_alone (R := c.U.par P.hd) ω P.t J x' hJ sy.fresh.2.1 hl
  rw [own, vd] at st
  have st' : stepOf c P ω x' = _ := st
  have dead : RInv c (s.put h { P with t := { P.t with dead := upd P.t.dead P.i true } }) x
      { σ with w := σ.w.put h (eraseP { P with t := { P.t with dead := upd P.t.dead P.i true } }) } z :=
    rpDead H hP (rpSame P) (.inr ⟨by rw [show _ = _ from sy.rid.1]; nofun, rpUpd _ _ _⟩) fun _ => hc
  unfold simTail; dsimp only
  cases vv : verdict (c.U.par P.hd) P.i (P.t.tr P.i) last x' with
  | drop => rw [vv] at st'; rw [st']; exact Tri.ret ⟨rfl, dead⟩
  | complain j =>
    rw [vv] at st'; dsimp only at st' ⊢
    by_cases k : (c.U.par P.hd).kind = .batch
    · rw [if_pos k] at st' ⊢; rw [st']; exact Tri.ret ⟨rfl, dead⟩
    · rw [if_neg k] at st' ⊢; rw [st']; exact Tri.ret ⟨rfl, dead⟩
  | ok en =>
  rw [vv] at st'; dsimp only at st' ⊢
  replace tk := tk en vv
  unfold Par.emit at st'
  by_cases ps : (P.t.tr P.i).length + 1 = (c.U.par P.hd).stop P.i ∧ (c.U.par P.hd).keeps P.i
  · rw [if_pos (by simpa [alone_stop, alone_keeps] using ps)] at st'
    rw [if_neg (not_not_intro ps), st']
    subst hx
    exact rpPassed A H hP R (by have := (rpStop (c.U.par P.hd) P.i).1; omega) tk st' fun k => rpConvLen _ k _ _ _
  · rw [if_neg (by simpa [alone_stop, alone_keeps] using ps)] at st'
    rw [if_pos ps, st']
    exact rpSends A H hP R rd tk jl x' hx.symm _ rfl (by rw [alone_send]) _ rfl st' _ rfl

theorem rpRun {xr : RReply} {sum : Bytes} {rc : List Y} (A : Parts K) (H : RInv c s x σ z) (hP : s.procs[h]? = some P)
    (R : AtRest c s x σ P u ρ) (hc : P.cs = none) (hl : (P.t.tr P.i).length < (c.U.par P.hd).stop P.i) :
    Tri c (Lost c.U) (rrun c.U c.cap c.E s h P ρ.rid xr sum rc) (sRun c.cd c.U c.cap c.nk c.cm σ h (eraseP P) ρ.rid xr sum rc) x z (Rel c) := by
  have td := (R.says H.inv.toInv0).fresh.2.1
  have n0 : ¬ (P.t.dead P.i = true ∨ (c.U.par P.hd).stop P.i ≤ (P.t.tr P.i).length) := by rw [td]; simp; omega
  unfold rrun sRun
  rw [if_neg n0, if_neg (show ¬ ((eraseP P).t.dead (eraseP P).i = true ∨
    (c.U.par (eraseP P).hd).stop (eraseP P).i ≤ ((eraseP P).t.tr (eraseP P).i).length) from n0)]
  refine rpReceive H hP R fun y z' th last H R G hla => ?_
  by_cases fm : Word.outer xr.x.com.word = true ∧ Clean ((((c.U.par P.hd).lst (P.t.tr P.i).length).map (·.snd)).getD []) xr.x.com
  case neg =>
    refine Eq.mpr (congrArg (fun T => Tri c _ T _ y z' _) (if_pos fm)) ?_
    refine Eq.mpr (congrArg (fun T => Tri c _ _ T y z' _) (if_pos fm)) ?_
    exact rpRefuse H hP
  refine Eq.mpr (congrArg (fun T => Tri c _ T _ y z' _) (if_neg (not_not_intro fm))) ?_
  refine Eq.mpr (congrArg (fun T => Tri c _ _ T y z' _) (if_neg (not_not_intro fm))) ?_
  refine rpBindN (rpNewOm H R.core th _ _) ?_
  rintro ω y0 sd z0 ⟨H0, g0, dr⟩
  refine rpBindN (rpWord H0 ρ.rid _ _ fm.1) ?_
  rintro wd y1 wd' z1 ⟨ew, H1, g1, wa⟩
  cases ew
  have R0 := R.grow g0
  have R1 := R0.grow g1
  have G1 := G.grow R.core.pk_lt (g0.trans g1)
  refine rpBindN (rpRunChecks H1 R1 G1) ?_
  rintro ok y2 ok' z2 ⟨eo, H2, g2, rck⟩
  cases eo
  have dr2 := dr.grow R0.core.static.sv_lt R0.core.seeds_lt (g1.trans g2)
  refine rpTail (sum := sum) A H2 hP (R1.grow g2) hc hl hla dr2 fun e vv => ?_
  have w := wa (inner P xr rc wd ok).com rfl (form_shape (verdict_ok vv).1) fun k => by have := (rpStop (c.U.par P.hd) P.i).2; omega
  exact ⟨hc, G1.grow R1.core.pk_lt g2, fm, ⟨w.1, w.2.grow g2⟩, rck _ _ _ rfl rfl vv, dr2⟩

end E2E.TR
