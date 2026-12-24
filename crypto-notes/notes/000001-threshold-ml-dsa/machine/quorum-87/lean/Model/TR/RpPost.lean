import Model.TR.RpB
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
open MM.Share (groups)
set_option linter.unusedVariables false
attribute [local irreducible] valV readLong KeyTie rwrite sWrite rhoOf moveT
variable {K : Kem1} [Tb K] {c : Cx} {x : SB K} {z : RW K} {σ : Sh K} {s : RWorld K} {h : Nat} {P : RProc K} {u : Msg} {ρ : Rec K}

structure Parts (K : Kem1) [Tb K] : Prop where
  emit : StEmit K
  writeK : StWriteK K
  writeR : StWriteR K
  ready : StReady K
  mark : StMark K
theorem rpTagsFor (th : Y) (nm : Tn) (v : Vec) (g : Id → Vec) (hg : ∀ j, g j = tval (P.at c.U).f nm v j) :
    tagsFor c.U P th nm g = mkTags P.pk P.i th ((toG c.U P nm).map fun e => (e.1, e.2, tval (P.at c.U).f e.1 v e.2)) := by
  unfold tagsFor toG; rw [List.map_map]; congr 1; exact List.map_congr_left fun j _ => by rw [hg]; rfl
theorem rpRound (R : AtRest c s x σ P u ρ) {cs} (hc : P.cs = some cs) : P.round ≠ 2 := fun r => by
  rcases R.core.shape with a | a | a
  · rw [a.2.2.1] at hc; cases hc
  · omega
  · have := (last_mid (c.U.par P.hd)).1
    omega
theorem rpGo {cm : Common} {prv : Priv} {cs cs₀ : List Common} {th : Y} {v ph : Vec} {nm : Tn} {g : Id → Vec} (A : Parts K) (H : RInv c s x σ z)
    (hP : s.procs[h]? = some P) (R : AtRest c s x σ P u ρ) (hc : P.cs = some cs₀) (hg : ∀ j, g j = tval (P.at c.U).f nm v j)
    (hv : v.p.length = ph.p.length ∧ v.q.length = ph.q.length)
    (co : ∀ y, Grow x y → Core c s y (next P cs th v 0) { ent := v }
      { P := eraseP (next P cs th v 0), rid := ρ.rid, x := some ⟨cm, prv⟩, tl := toG c.U P nm }) :
    Tri c (Lost c.U) ((tagsFor c.U { P with cs := some cs, th := th, sent := v } th nm g).bind fun tg =>
        emit c.U s h { P with cs := some cs, th := th, sent := v } ρ.rid ({ ent := v }, tg))
      (sEmit c.cd c.U c.cap c.nk c.cm σ h
        { P := { eraseP P with cs := some cs, th := th }, rid := ρ.rid, x := some ⟨cm, prv⟩, tl := toG c.U (eraseP P) nm }
        { ent := ph }) x z (Rel c) := by
  rw [rpTagsFor (P := { P with cs := some cs, th := th, sent := v }) th nm v g hg, rpSig H]
  exact rpEmit (P' := { P with cs := some cs, th := th, sent := v }) (u := { ent := v }) (ph := { ent := ph })
    (ρ := { P := { eraseP P with cs := some cs, th := th }, rid := ρ.rid, x := some ⟨cm, prv⟩, tl := toG c.U (eraseP P) nm })
    A.emit H hP R (rpCounts H _ _) (rpSame P) ⟨rfl, rfl⟩ rfl (.inr nofun) 1 ⟨fun r => (rpRound R hc r).elim, nofun⟩ co
    fun t e => shape_ent hv.1 hv.2 e

theorem rpTies (rid : Y) (sd : List FP) : ∀ (l : List Nat) {x : SB K} {z : RW K}, RInv c s x σ z →
    Tri c No (each (fun l => getBig (K := K) (.ro (.pub (.tie rid sd l)))) l)
      (loc c.cd c.nk c.cm σ (each (fun l => getBig (K := K) (.ro (.pub (.tie rid sd l)))) l)) x z fun bs y bs' v =>
      bs' = bs ∧ RInv c s y σ v ∧ Grow x y ∧ bs.length = l.length ∧
        ∀ (n a : Nat) q, l[n]? = some a → bs[n]? = some q → look y.1.ro (.pub (.tie rid sd a)) = some q
  | [], x, z, H => Tri.ret ⟨rfl, H, .refl x, rfl, fun _ _ _ e => by cases e⟩
  | a :: l, x, z, H => by
    unfold each Prog.map; rw [rpLocBind]
    refine rpBindN (rpRo H rfl) fun q y q' v ⟨e, H1, g1, lq⟩ => ?_
    subst e; rw [rpLocBind]
    refine rpBindN (rpTies rid sd l H1) fun bs y' bs' v' ⟨e, H2, g2, e1, e2⟩ => Tri.ret ⟨by rw [e], H2, g1.trans g2, by simp [e1], ?_⟩
    intro n b q₂ h1 h2
    cases n with
    | zero => cases h1; cases h2; exact g2.ro _ _ lq
    | succ n => exact e2 n b q₂ h1 h2

theorem rpLast {xr : RReply} {sum : Bytes} {rc : List Y} {cs} (A : Parts K) (H : RInv c s x σ z) (hP : s.procs[h]? = some P)
    (R : AtRest c s x σ P u ρ) (hc : P.cs = some cs) (hl : P.hd.kind = .reshare ∨ (P.hd.kind = .keygen ∧ 26 ≤ cs.length)) :
    Tri c (Lost c.U) (rlast c.U s h P xr sum rc) (sLast c.cd c.U c.nk c.cm σ h (eraseP P) ρ.rid xr sum rc) x z (Rel c) := by
  have sy := R.says H.inv.toInv0
  have rd : P.round = 2 + cs.length := by rw [sy.round]; unfold csOf; rw [hc]; rfl
  have st : P.round = lastRound (c.U.par P.hd) + 1 ∧ ρ.x = none ∧ u = {} ∧ P.key ≠ none := by
    rcases R.core.shape with a | a | a
    · rw [a.2.2.1] at hc; cases hc
    · rcases hl with k | ⟨k, l⟩
      · exact absurd k (a.2.2.2.2.1 (by rw [hc]; nofun)).1
      · have := a.2.1; rw [last_kg (R := c.U.par P.hd) k] at this; omega
    · exact ⟨a.1, a.2.1, a.2.2.2.2.2.1, a.2.2.2.2.2.2.2.2.2⟩
  have se : P.sent = .nil := by
    rw [← sy.ent (by rw [hc]; nofun) (by
      rcases hl with k | ⟨k, l⟩
      · exact .inr (by rw [k]; decide)
      · exact .inl (by unfold csOf; rw [hc]; show cs.length ≠ 22; omega)), st.2.2.1]
  have r3 : 3 ≤ P.round := by
    have := (last_mid (c.U.par P.hd)).1
    omega
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 st.2.2.2
  obtain ⟨Q, rfl⟩ : ∃ Q : RProc K, P = { Q with key := some k, sent := .nil } := ⟨P, by rw [← hk, ← se]⟩
  unfold rlast sLast
  refine rpReceive H hP R fun y z' th last H R G _ => ?_
  refine rpEcho H hP R G fun y1 z1 ok e H1 R1 G1 eo => ?_
  exact A.mark c s y1 σ z1 h _ u ρ xr sum rc th ok e k H1 hP R1 st.2.1 r3 G1 eo hk

theorem rpValLen (G : List Id) (e : Id → Vec) (len : Nat × Nat) : (valV G e len).p.length = len.1 ∧ (valV G e len).q.length = len.2 := by
  unfold valV; simp [tab]
theorem rpKeygen {cs : List Common} {xr : RReply} {sum : Bytes} {rc : List Y} (A : Parts K) (H : RInv c s x σ z) (hP : s.procs[h]? = some P)
    (R : AtRest c s x σ P u ρ) (hk : P.hd.kind = .keygen) (hc : P.cs = some cs) (h22 : 22 ≤ cs.length) :
    Tri c (Lost c.U) (rkeygen c.U c.E s h P ρ.rid cs xr sum rc) (sKeygen c.cd c.U c.cap c.E c.nk c.cm σ h (eraseP P) ρ.rid cs xr sum rc) x z
      (Rel c) := by
  unfold rkeygen sKeygen
  by_cases l0 : 26 ≤ cs.length
  · simp only [l0, if_true]; exact rpLast A H hP R hc (.inr ⟨hk, l0⟩)
  simp only [l0, if_false]
  refine rpReceive H hP R fun y z' th last H R G hl => ?_
  have sy := R.says H.inv.toInv0
  have ent : cs.length ≠ 22 → last = P.sent := fun a =>
    (hl (rpRound R hc)).trans (sy.ent (by rw [hc]; nofun) (.inl (by unfold csOf; rw [hc]; exact a)))
  have pk := R.core.pk_lt
  by_cases l1 : cs.length = 22
  · simp only [l1, if_true]
    split
    · exact rpRefuse H hP
    · rename_i a; have a := Classical.not_not.1 a
      exact rpGo A H hP R hc (fun _ => rfl) (by
        simp only [form, tab, zeros, List.length_map, List.length_range, List.length_replicate, List.length_nil, and_self])
        fun y' g => Core.seed (R.grow g).core hk hc l1 (G.grow pk g) rfl a.1 a.2.1 a.2.2 _ rfl
  rw [ent l1]
  by_cases l2 : cs.length = 23
  · simp only [l2, if_true, show ¬ (23 = 22) by decide, if_false]
    refine rpEcho H hP R G fun y1 z1 ok e H1 R1 G1 eo => ?_
    refine rpBindN (rpTies ρ.rid _ (List.range 86) H1) ?_
    rintro bs y2 bs' z2 ⟨eb, H2, g2, tl, tv⟩
    cases eb
    have R2 := R1.grow g2
    have ee : e = xr.x.com.ents := (rpJudge (fun _ => rfl) eo.2.2).2.2.2
    refine rpGo A H2 hP R2 hc (fun _ => rfl) (by
      simp only [form, tab, zeros, List.length_map, List.length_range, List.length_replicate, List.length_nil, and_self]) fun y' g => ?_
    have g' := g2.trans g
    refine Core.tz (R2.grow g).core hk hc l2 (G1.grow R1.core.pk_lt g') (eo.grow R1.core.pk_lt g') rfl ?_ _ rfl
    unfold WordAt; rw [if_neg (by rw [hk]; simp), if_pos ⟨hk, rfl⟩]
    refine ⟨bs, by simpa using tl, fun l q w => g.ro _ _ ?_, rfl⟩
    have := tv l l q (by rw [List.getElem?_range]; have := (List.getElem?_eq_some_iff.1 w).1; simp at tl; omega) w
    rw [ee] at this; unfold RProc.at at this; simp only [hk, reduceCtorEq, if_false] at this; exact this
  by_cases l3 : cs.length = 24
  · simp only [l3, if_true, show ¬ (24 = 22) by decide, show ¬ (24 = 23) by decide, if_false]
    refine rpSpread H hP R G fun y1 z1 ok e H1 R1 G1 eo => ?_
    refine rpGo A H1 hP R1 hc (fun _ => rfl) ?_ fun y' g =>
      Core.tee (R1.grow g).core hk hc l3 (G1.grow R1.core.pk_lt g) (eo.grow R1.core.pk_lt g) rfl _ rfl
    have := rpValLen (P.at c.U).G e (0, groups (P.at c.U).f 2048)
    simp only [form, tab, zeros, List.length_append, List.length_map, List.length_range, List.length_replicate, List.length_cons,
      List.length_nil, this.2]
    first | exact ⟨rfl, rfl⟩ | exact ⟨trivial, rfl⟩ | rfl
  · simp only [l1, l2, l3, if_false]
    refine rpEcho H hP R G fun y1 z1 ok e H1 R1 G1 eo => ?_
    by_cases a : KeyTie
      ⟨(valV (P.at c.U).G e (88, groups (P.at c.U).f 2048 + 86)).p,
        (valV (P.at c.U).G e (88, groups (P.at c.U).f 2048 + 86)).q.drop (groups (P.at c.U).f 2048)⟩ (cs.getD 22 .nil).sum (tieOf (cs.getD 23 .nil).word)
    · rw [if_neg (not_not_intro a)]
      refine Eq.mpr (congrArg (fun T => Tri c _ _ T y1 z1 _) (if_neg (not_not_intro a))) ?_
      exact A.writeK c s y1 σ z1 h P u ρ cs xr sum rc th ok e H1 hP R1 hk hc (by omega) G1 eo a
    · rw [if_pos a]
      refine Eq.mpr (congrArg (fun T => Tri c _ _ T y1 z1 _) (if_pos a)) ?_
      exact rpRefuse H1 hP

attribute [local irreducible] Par.k in
theorem rpBatch {cs : List Common} {xr : RReply} {sum : Bytes} {rc : List Y} (A : Parts K) (H : RInv c s x σ z) (hP : s.procs[h]? = some P)
    (R : AtRest c s x σ P u ρ) (hk : P.hd.kind = .batch) (hc : P.cs = some cs) (h16 : (c.U.par P.hd).k + 7 ≤ cs.length) :
    Tri c (Lost c.U) (rbatch c.U s h P ρ.rid cs xr sum rc) (sBatch c.cd c.U c.cap c.nk c.cm σ h (eraseP P) ρ.rid cs xr sum rc) x z
      (Rel c) := by
  unfold rbatch sBatch
  rw [show (eraseP P).hd = P.hd from rfl]
  by_cases l0 : (c.U.par P.hd).k + 9 ≤ cs.length
  · simp only [l0, if_true]; exact Tri.ret ⟨rfl, H⟩
  simp only [l0, if_false]
  refine rpReceive H hP R fun y z' th last H R G hl => ?_
  rw [(hl (rpRound R hc)).trans ((R.says H.inv.toInv0).ent (by rw [hc]; nofun) (.inr (by rw [hk]; decide)))]
  by_cases l1 : cs.length = (c.U.par P.hd).k + 7
  · simp only [l1, if_true]
    refine rpSpread H hP R G fun y1 z1 ok e H1 R1 G1 eo => ?_
    refine rpGo A H1 hP R1 hc (fun _ => rfl) ?_ fun y' g =>
      Core.loaded (R1.grow g).core hk hc l1 (G1.grow R1.core.pk_lt g) (eo.grow R1.core.pk_lt g) rfl _ rfl
    have := rpValLen (P.at c.U).G e (groups (P.at c.U).f 3840, groups (P.at c.U).f (2048 * P.hd.K))
    simp only [zeros, List.length_replicate, this.1, this.2]
    exact ⟨rfl, rfl⟩
  · simp only [l1, if_false]
    refine rpEcho H hP R G fun y1 z1 ok e H1 R1 G1 eo => ?_
    exact A.ready c s y1 σ z1 h P u ρ cs xr sum rc th ok e H1 hP R1 hk hc (by omega) G1 eo

end E2E.TR
