import Model.TR.PhD
import Model.TR.AvV
import Model.PA.Open2
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K] {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K} {P Q : RProc K} {m m' : Inner} {ρ ρ' : Rec K}
  {cm : Common} {k : Key} {u : Msg} {P' : Proc}

theorem ph_num_inj (I : Inv c none s x σ z) {a b : Y} (ha : a ∈ s.rids) (hb : b ∈ s.rids) (e : σ.num a = σ.num b) : a = b := by
  unfold Sh.num at e; rw [I.rids] at e
  rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem ha), ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)]; simp only [e]
theorem ph_num_lt (I : Inv c none s x σ z) {a : Y} (ha : a ∈ s.rids) : σ.num a < s.rids.length := by
  unfold Sh.num; rw [I.rids]; exact List.idxOf_lt_length_of_mem ha
theorem ph_parI (I : Inv c none s x σ z) (h : Core c s x P u ρ) :
    (wide c.U c.cap).par (σ.rid c.cap P.hd P.name ρ.rid).hd = c.U.par P.hd := by
  have sy := I.toInv0.says h
  have l := I.runs.2.2.2.2
  refine av_par (by have := ph_num_lt I sy.rid.2.1; omega) ?_
  cases e : P.name with
  | none => exact Nat.zero_le _
  | some a =>
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (I.toInv0.ground.known sy.static a e)
    obtain ⟨_, _, _, _, _, _, r, q, _⟩ := I.names a v.1 v.2 hv
    have := ph_num_lt I r.1
    simp only [idxOf, hv, Option.map_some, Option.getD_some]; omega
theorem ph_hs_inj (I : Inv c none s x σ z) {a b : Y × Id} (ha : (look σ.hs a).isSome) (hb : (look σ.hs b).isSome)
    (e : σ.proc a.1 a.2 = σ.proc b.1 b.2) : a = b := by
  obtain ⟨h, ha⟩ := Option.isSome_iff_exists.1 ha; obtain ⟨h', hb⟩ := Option.isSome_iff_exists.1 hb
  simp only [Sh.proc, ha, hb, Option.getD_some] at e; subst e
  have G := I.toInv0.ground
  obtain ⟨Q, P', q1, q2, q3, q4, _⟩ := I.hs a.1 a.2 h ha
  obtain ⟨Q', P'', r1, r2, r3, r4, _⟩ := I.hs b.1 b.2 h hb
  cases q3.symm.trans r3
  have e := q4.2.2.2.2.2.1.symm.trans r4.2.2.2.2.2.1
  injection e with e; injection e with e _
  exact Prod.ext (ph_num_inj I ((G.two_lt q1.1).2.2.2.1 _ q1.2) ((G.two_lt r1.1).2.2.2.1 _ r1.2) e)
    (q2.symm.trans (q4.2.2.1.symm.trans (r4.2.2.1.trans r2)))
theorem Open.phSays (I : Inv c none s x σ z) (o : Open c s x σ P m ρ) : ∃ u, Core c s x P u ρ ∧ Says c s x P u ρ :=
  let ⟨u, a⟩ := o.core; ⟨u, a, I.toInv0.says a⟩
theorem ph_task (I : Inv c none s x σ z) (o : Open c s x σ P m ρ) (o' : Open c s x σ Q m' ρ') (e : ρ'.rid = ρ.rid) :
    Q.hd = P.hd ∧ Q.name = P.name := let ⟨_, a⟩ := o.core; let ⟨_, a'⟩ := o'.core; let r := a'.same_rid I.sound a e; ⟨r.1, r.2.1⟩
theorem ph_r19 (B : Base c s x) (h : Core c s x P u ρ) (k : P.hd.kind = .batch) (r : P.round = (c.U.par P.hd).k + 10) :
    ρ.x ≠ none ∧ P.cs = some (csOf P) ∧ (csOf P).length = (c.U.par P.hd).k + 8 := by
  have l := (B.says h).round
  rcases h.shape with a | a | a
  · omega
  · refine ⟨a.2.2.1, ?_, by omega⟩
    cases e : P.cs with
    | some cs => simp [csOf, e]
    | none => have := h.pre_ba k e; omega
  · exact absurd k a.2.2.1

structure PPartySlot (c : Cx) (s : RWorld K) (x : SB K) (σ : Sh K) (z : RW K) (Q : RProc K) (m : Inner) (ρ : Rec K) (P' : Proc) (cm : Common)
    (k : Key) : Prop where
  top : Top c s x σ Q m ρ
  round : Q.round = (c.U.par Q.hd).k + 10
  batch : Q.hd.kind = .batch
  kh : Q.hd.kh = some k
  fin : (ρ.rid, Q.i) ∈ σ.fin
  hs : (look σ.hs (ρ.rid, Q.i)).isSome
  cur : Cur c s x σ z Q ρ.rid P'
  up : PUp z.w.1 (σ.proc ρ.rid Q.i) (σ.num ρ.rid) P' (csOf Q ++ [cm]) k
  last : Last c s x σ ρ.rid Q.hd cm
  st : P'.st = stOf c Q.hd cm ∧ P'.wh = whOf c Q.hd cm
  phs : Phs c x σ z Q ρ.rid k (csOf Q ++ [cm]) P'
  par : (wide c.U c.cap).par P'.hd = c.U.par Q.hd
  ok : (c.U.par Q.hd).Ok
  hcs : Q.cs = some (csOf Q) ∧ (csOf Q).length = (c.U.par Q.hd).k + 8
theorem partySlot_of (I : Inv c none s x σ z) (o : Open c s x σ Q m ρ) (hb : Q.hd.kind = .batch) (r : Q.round = (c.U.par Q.hd).k + 10)
    (hk : Q.hd.kh = some k) (hf : (ρ.rid, Q.i) ∈ σ.fin) : ∃ P' cm, PPartySlot c s x σ z Q m ρ P' cm k := by
  obtain ⟨u, co, sy⟩ := o.phSays I
  obtain ⟨r1, r2⟩ := ph_r19 I.toInv0.base co hb r
  have t : Top c s x σ Q m ρ := ⟨o, r1, fun R a b o' _ f1 _ => by
    obtain ⟨_, co'⟩ := o'.core
    have := ph_len I.toInv0.base co' ((ph_task I o o' f1).1 ▸ hb)
    rcases co'.shape with d | d | d
    · omega
    · have := d.2.1; rw [(ph_task I o o' f1).1, last_ba (R := c.U.par Q.hd) hb] at this; exact r ▸ this
    · exact absurd ((ph_task I o o' f1).1 ▸ hb) d.2.2.1⟩
  obtain ⟨h0, P', a, cu⟩ := I.top _ _ _ t (I.fin _ _ hf).1
  obtain ⟨cm, e1, e2, e3, e4⟩ := cu.last hf
  rw [if_pos hb] at e4
  obtain ⟨k', e5, e6, e7⟩ := e4
  cases hk.symm.trans e5
  exact ⟨P', cm, t, r, hb, hk, hf, h0, cu, ⟨a, e3 (.inr hb), ⟨_, cu.alike.2.2.2.2.2.1⟩, e2, cu.alike.2.2.2.1.trans hk⟩, e1, e6, e7,
    by rw [cu.alike.2.1]; exact ph_parI I co, sy.static.ok, r2⟩
namespace PPartySlot
variable (St : PPartySlot c s x σ z Q m ρ P' cm k)
include St
theorem kind : P'.hd.kind = .batch := by rw [St.cur.alike.2.1]; exact St.batch
theorem pi : P'.i = Q.i := St.cur.alike.2.2.1
theorem link : P'.link = fun _ => true := St.cur.alike.2.2.2.2.2.2
theorem rdy : Rdy P' := ⟨St.kind, _, St.up.cs, by rw [← kH_eq (wide c.U c.cap) St.kind, St.par]; simp [St.hcs.2]⟩
theorem place (I : Inv c none s x σ z) : Q.i ∈ (c.U.par Q.hd).hon (c.U.par Q.hd).S := by
  obtain ⟨_, co, sy⟩ := St.top.1.phSays I
  exact tw_mem_hon.2 ⟨co.holder St.batch (by rw [St.hcs.1]; nofun), sy.static.hon⟩
theorem same (I : Inv c none s x σ z) {R R' cm' k'} (S' : PPartySlot c s x σ z R m' ρ' R' cm' k') (e : ρ'.rid = ρ.rid) :
    R.th = Q.th ∧ R.hd = Q.hd ∧ R.name = Q.name ∧ csOf R = csOf Q ∧ k' = k ∧ cm' = cm ∧ (R.i = Q.i → R = Q ∧ ρ' = ρ ∧ R' = P') := by
  obtain ⟨eh, en⟩ := ph_task I St.top.1 S'.top.1 e
  have o := I.toInv0.open_same S'.top.1 St.top.1 S'.top.2.1 e (by rw [S'.round, St.round, eh])
  obtain ⟨_, a⟩ := St.top.1.core; obtain ⟨_, a'⟩ := S'.top.1.core
  refine ⟨o.1, eh, en, a'.same_cs I.sound a o.1, Option.some.inj (S'.kh.symm.trans (eh ▸ St.kh)),
    last_unique I.toInv0 St.ok (by have := S'.last; rwa [e, eh] at this) St.last, fun ei => ⟨(o.2 ei).1, (o.2 ei).2.2, ?_⟩⟩
  have := S'.up.here; rw [e, ei, St.up.here] at this; exact (Option.some.inj this).symm
theorem own (I : Inv c none s x σ z) {R} (t : Top c s x σ R m' ρ') (nb : ρ'.rid ∉ σ.burnt)
    (e : σ.proc ρ'.rid R.i = σ.proc ρ.rid Q.i) : R = Q ∧ ρ' = ρ := by
  have := ph_hs_inj I (a := (ρ'.rid, R.i)) (b := (ρ.rid, Q.i)) (I.top _ _ _ t nb).1 St.hs e
  injection this with e1 e2
  have o := (I.toInv0.open_same t.1 St.top.1 t.2.1 e1
    (Nat.le_antisymm (St.top.2.2 _ _ _ t.1 t.2.1 e1 e2) (t.2.2 _ _ _ St.top.1 St.top.2.1 e1.symm e2.symm))).2 e2
  exact ⟨o.1, o.2.2⟩
end PPartySlot

theorem ph_store (I : Inv c none s x σ z) {p d} (h : d ∈ s.disk p) : ∃ d', z.w.1.disk (code c.cap p.1 (idxOf σ.names (some d.name)), p.2) =
    some d' ∧ d'.name = termOf σ.names (some d.name) ∧ d'.key = d.key := by
  obtain ⟨R, r, d', a1, a2, a3, -, a5, -, -, -, -, -, -, b3, b4, b5, b6, -⟩ := I.disk p d h
  have st := a1.static
  have ix : idxOf σ.names (some d.name) = σ.num r.rid := by simp only [idxOf, b3, Option.getD_some]
  refine ⟨d', ?_, b5, b6⟩
  rw [← b4, ix, ← a5, st.party]; congr 1
  rcases a1.shape with a | a | a
  · omega
  · exact absurd a2 a.2.2.1
  · unfold partyI partyAt Sh.rid hdI; dsimp only
    by_cases lt : R.i.val < 128
    · have : R.hd.kind = .keygen := Classical.byContradiction fun q => a.2.2.2.2.1 ⟨q, lt⟩
      simp only [dif_pos lt, this, if_true]
    · simp only [dif_neg lt]
structure Granted (W G : World) (P' : Proc) (M : Bytes) : Prop where
  eq : G = { W with appr := G.appr, holds := G.holds, log := G.log }
  appr : (∀ a ∈ W.appr, a ∈ G.appr) ∧ ∀ a ∈ W.holds, a ∈ G.holds
  log : (∀ e ∈ W.log, e ∈ G.log) ∧ ∀ n i cs J m, .begun n i cs J m ∈ G.log → .begun n i cs J m ∈ W.log
  adm : Admits G P' M
theorem grant_tri (I : Inv c none s x σ z) (St : PPartySlot c s x σ z Q m ρ P' cm k) {nm : Y} (hn : Q.name = some nm) {M : Bytes}
    (f : Fits s Q.p nm M) {W : World} (hW : W.disk = z.w.1.disk ∧ W.mark = z.w.1.mark) : ∃ G, Granted W G P' M ∧
    ∀ {γ δ : Type} {F : γ → SB K → Prop} {S : γ → SB K → δ → RW K → Prop} {T : BP K γ} {k' : Ans → TR.M K δ},
      Tri c F T (k' (.out .quiet)) x (z.pw G) S → Tri c F T ((grant c.cap σ Q.hd k nm ρ.rid Q.i M).bind k') x (z.pw W) S := by
  obtain ⟨_, co, sy⟩ := St.top.1.phSays I
  have st := sy.static
  obtain ⟨a1, a2, -, -, a5, -⟩ := St.cur.alike
  have lt : Q.i.val < 128 := St.ok.S_old _ (tw_mem_hon.1 (St.place I)).1
  have ld := st.load; rw [if_pos ⟨by rw [St.batch]; nofun, lt⟩] at ld
  obtain ⟨d, d1, d2, d3, -⟩ := ld
  cases d2.trans hn; cases St.kh.symm.trans d3
  obtain ⟨d', e1, e2, e3⟩ := ph_store I d1
  have ep : P'.p = (code c.cap Q.p.1 (idxOf σ.names (some d.name)), Q.p.2) := by
    rw [a1, st.party]; unfold partyI partyAt Sh.rid hdI; simp only [dif_pos lt, St.batch, hn, reduceCtorEq, if_false]
  have er : (σ.rid c.cap Q.hd (some d.name) ρ.rid).name = d'.name := e2.symm
  have eh : (σ.rid c.cap Q.hd (some d.name) ρ.rid).hd = P'.hd := by rw [a2, hn]
  have en : P'.name = d'.name := by rw [a5, hn, e2]
  have eq : partyAt P'.hd Q.i = P'.p := by rw [a1, a2]; rfl
  by_cases h5 : M.head? = some 255
  · obtain ⟨b, rfl⟩ : ∃ b, M = 255 :: b := by cases M with | nil => cases h5 | cons a b => cases h5; exact ⟨b, rfl⟩
    obtain ⟨h, o, n, l, g, -⟩ := (I.idisk _ _ e1).2.1
    have mk := (I.marks _ _ (f.resolve_left fun q => q h5)).2
    have ed : P'.hd.desc = P'.p.1 := by rw [← eq]; unfold partyAt; rw [dif_pos lt]
    refine ⟨{ W with holds := (⟨P'.p.1, d'.name, d'.key, d'.old⟩, b) :: W.holds }, ⟨rfl, ⟨fun _ a => a, fun _ a => List.mem_cons_of_mem _ a⟩,
      ⟨fun _ a => a, fun _ _ _ _ _ a => a⟩, .inr ⟨by show W.mark _ = _; rw [hW.2, ep]; exact mk, d', b,
        by show W.disk _ = _; rw [hW.1, ep]; exact e1, List.mem_cons_self, rfl⟩⟩, fun H => ?_⟩
    unfold grant; dsimp only; rw [er, eh, g]
    change Tri c _ _ ((idl (.holds ⟨P'.hd.desc, .at h d'.old n l, d.key, d'.old⟩ b)).bind _) _ _ _
    rw [← g, ed, ← e3]
    exact ph_does (z := z.pw W) (fun _ => Eqv.refl _) H
  · refine ⟨{ W with appr := (P'.p, ⟨P'.name, M, none⟩) :: W.appr, log := .approved P'.p ⟨P'.name, M, none⟩ :: W.log },
      ⟨rfl, ⟨fun _ a => List.mem_cons_of_mem _ a, fun _ a => a⟩, ⟨fun _ a => List.mem_cons_of_mem _ a,
        fun _ _ _ _ _ a => (List.mem_cons.1 a).resolve_left nofun⟩, .inl ⟨_, List.mem_cons_self, rfl, rfl, nofun⟩⟩, fun H => ?_⟩
    unfold grant; dsimp only; split
    · exact absurd rfl h5
    · rw [er, eh, eq, ← en]
      refine ph_does (z := z.pw W) (fun _ => ?_) H
      unfold ctrl; dsimp only; rw [if_neg (by simp [h5])]; exact Eqv.refl _

end E2E.TR
