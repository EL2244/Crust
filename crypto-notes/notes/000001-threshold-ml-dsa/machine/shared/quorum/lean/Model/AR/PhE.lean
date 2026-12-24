import Model.AR.PhD
import Model.AR.AvV
import Model.PA.Open2
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K} {P Q : RProc K} {m m' : Inner} {ρ ρ' : Rec K}
  {cm : Common} {k : Key} {u : Msg} {P' : Proc}

theorem ph_num_inj (I : Inv c none s x σ z) {a b : Y} (ha : a ∈ s.rids) (hb : b ∈ s.rids) (e : σ.num a = σ.num b) : a = b := by
  unfold Sh.num at e; rw [I.rids] at e
  rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem ha), ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)]; simp only [e]
theorem ph_num_lt (I : Inv c none s x σ z) {a : Y} (ha : a ∈ s.rids) : σ.num a < s.rids.length := by
  unfold Sh.num; rw [I.rids]; exact List.idxOf_lt_length_of_mem ha
theorem ph_les (I : Inv c none s x σ z) (h : Core c s x P u ρ) : σ.num ρ.rid ≤ c.cap.run ∧ idxOf σ.names P.name ≤ c.cap.run := by
  have sy := I.toInv0.says h
  have l := I.runs.2.2.2.2
  refine ⟨by have := ph_num_lt I sy.rid.2.1; omega, ?_⟩
  cases e : P.name with
  | none => exact Nat.zero_le _
  | some a =>
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (I.toInv0.ground.known sy.static a e)
    obtain ⟨_, _, _, _, _, _, _, _, r, q, _⟩ := I.names a v.1 v.2 hv
    have := ph_num_lt I r.1
    simp only [idxOf, hv, Option.map_some, Option.getD_some]; omega
theorem ph_parI (I : Inv c none s x σ z) (h : Core c s x P u ρ) :
    (wide c.U c.cap).par (σ.rid c.cap P.hd P.name ρ.rid).hd = c.U.par P.hd := av_par (ph_les I h).1 (ph_les I h).2
theorem ph_free (I : Inv c none s x σ z) (h : Core c s x P u ρ) : ¬ Corrupted (wide c.U c.cap) (partyI c σ ρ.rid P) := fun f => by
  have st := (I.toInv0.says h).static
  have q := st.slot.2
  obtain ⟨l1, l2⟩ := ph_les I h
  rw [st.party] at q
  unfold Corrupted AX.Cor partyI partyAt Sh.rid hdI at f; unfold partyAt at q
  split at f
  · rename_i e; rw [dif_pos e] at q; dsimp only at f q; rw [av_com (by split <;> assumption), q] at f; cases f
  · rename_i e; rw [dif_neg e] at q; dsimp only at f q; rw [av_com l1, q] at f; cases f
theorem ph_mate {U : Setup} {hd : Head} (ok : (U.par hd).Ok) (i : Id) : ∃ j ∈ (U.par hd).S, j ≠ i ∧ (U.par hd).C j = false := by
  have a := tw_hon_len ok
  have f : 1 ≤ (U.par hd).f := by have := (U.fit hd.desc).1; show 1 ≤ ((U.com hd.desc).T - 1) / 2; omega
  have nd : ((U.par hd).hon (U.par hd).S).Nodup := (nodup_of_ltL ok.S_sorted).filter _
  refine Classical.byContradiction fun n => ?_
  have := nd.length_le_of_subset (l₂ := [i]) fun j hj => List.mem_singleton.2 (Classical.byContradiction fun ne =>
    n ⟨j, (tw_mem_hon.1 hj).1, ne, (tw_mem_hon.1 hj).2⟩)
  simp only [List.length_singleton] at this; omega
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
  up : PUp c z.w.1 (σ.proc ρ.rid Q.i) (σ.num ρ.rid) P' (csOf Q ++ [cm]) k
  last : Last c s x σ ρ.rid Q.hd cm
  st : P'.st = stOf c Q.hd cm ∧ P'.wh = whOf c Q.hd cm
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
  exact ⟨P', cm, t, r, hb, hk, hf, h0, cu, ⟨a, e3 (.inr hb), ⟨_, cu.alike.2.2.2.2.2.1⟩, e2, cu.alike.2.2.2.1.trans hk, cu.alike.1 ▸ ph_free I co⟩, e1, e4,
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
theorem len : (csOf Q ++ [cm]).length = (c.U.par Q.hd).k + 9 := by simp [St.hcs.2]
theorem out : z.w.2.1.out (σ.num ρ.rid) Q.i = Q.out ∧ z.w.2.1.key (σ.num ρ.rid) Q.i = Q.share :=
  ⟨St.cur.out (by rw [St.hcs.1]; nofun), St.cur.key⟩
theorem mem (I : Inv c none s x σ z) : ρ.rid ∈ s.rids := let ⟨_, _, sy⟩ := St.top.1.phSays I; sy.rid.2.1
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

theorem said_iff (I : Inv c none s x σ z) {rid : Y} (hr : rid ∈ s.rids) {j w v} : z.w.1.Said (σ.num rid) j w v ↔ (rid, j, w, v) ∈ σ.said := by
  unfold World.Said; rw [I.said.same]
  refine ⟨fun h => ?_, fun h => List.mem_map.2 ⟨_, h, rfl⟩⟩
  obtain ⟨⟨r, u⟩, a, e⟩ := List.mem_map.1 h
  injection e with e1 e2
  cases ph_num_inj I (I.said.rids _ a) hr e1
  exact e2 ▸ a
theorem said_eq (I : Inv c none s x σ z) {rid : Y} (hr : rid ∈ s.rids) : z.w.1.Said (σ.num rid) = fun j w v => (rid, j, w, v) ∈ σ.said := by
  funext j w v; exact propext (said_iff I hr)

end E2E.AR
