import Model.AR.AfterP
/-! The ideal world after a corruption. -/
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {c : Cx} {p : Party} {s : RWorld K} {x w : SB K} {L : AK.LSt K} {σ : Sh K} {z v : RW K} {o : Shown}
  {ms : List (KN K × Inner)} {P Q : RProc K} {u : Msg} {ρ : Rec K} {m : Inner}

theorem DiskOk.was {q d} (h : DiskOk c s x σ z q d) : DiskWas c σ z q d := by
  have nm := h.named
  obtain ⟨P, ρ, d', co, a1, a2, _, rfl, _, _, _, _, _, _, a4, g1, g2, g4, g3⟩ := h
  obtain ⟨_, k, n⟩ := co.stores a1 a2
  have e : holderOf c.cap σ P.p (some d.name) = partyI c σ ρ.rid P := by
    rw [jn_party co.static.party, if_neg (storer co.static k n).1]; simp only [holderOf, idxOf, a4, Option.getD_some]
  exact ⟨nm, d', e ▸ g1, g2, g4, e ▸ g3⟩
namespace Carry
variable (F : Carry c p s x L σ z o ms v)
include F
theorem world : v.w.1 = { z.w.1 with procs := v.w.1.procs } := by rw [F.cor.world]; rfl
theorem runAt {rid hd name} (a : RunAt c s σ z rid hd name) : RunAt (c.add p) s (purge (c.U.add p) σ x.1 p ms) { v with x := w } rid hd name :=
  ⟨a.1, by show v.w.1.runs[_]? = _; rw [F.world]; exact a.2.1, a.2.2⟩
omit F in
theorem two' {rid U b} (t : Two (purge U σ b p ms) Q rid) : Two σ Q rid ∧ Q.p ≠ p := ⟨⟨(purge_two.1 t.1).1, t.2⟩, (purge_two.1 t.1).2⟩
omit F in
theorem twoF {rid U b} (t : Two σ Q rid) (n : Q.p ≠ p) : Two (purge U σ b p ms) Q rid := ⟨purge_two.2 ⟨t.1, n⟩, t.2⟩
theorem engC (a : Core c s x P u ρ) {ω q t} (e : z.w.2.2.2[σ.num ρ.rid]? = some (some (c.U.par P.hd, ω, q, t))) :
    ∃ ω' q' t', v.w.2.2.2[σ.num ρ.rid]? = some (some ((c.U.add p).par P.hd, ω', q', t')) ∧
      Exp (c.U.par P.hd) ((c.U.add p).par P.hd) ω ω' q q' t t' :=
  let ⟨_, _, r, _⟩ := a.pr.hrid; (F.cor.eng _ _ _ _ _ _ _ r a.pr.rid.2 e).1
/-- The run behind a state after the corruption. -/
theorem engB {rid R ω' q' t'} (hr : rid ∈ s.rids) (e : v.w.2.2.2[σ.num rid]? = some (some (R, ω', q', t'))) : ∃ hd name nl ω q t,
    Hs x (.rid hd name nl) rid ∧ R = (c.U.add p).par hd ∧ z.w.2.2.2[σ.num rid]? = some (some (c.U.par hd, ω, q, t)) ∧
      Exp (c.U.par hd) R ω ω' q q' t t' := by
  obtain ⟨hd, nm, nl, ω, q, t, a, _, b⟩ := F.inv.ridok rid hr
  obtain ⟨_, _, _, d, E⟩ := (F.cor.eng _ _ _ _ _ _ _ a hr b).1
  rw [d] at e; cases e; exact ⟨hd, nm, nl, ω, q, t, a, rfl, b, E⟩
theorem head (a : Core c s x P u ρ) {hd name nl} (r : Hs x (.rid hd name nl) ρ.rid) : hd = P.hd := by
  obtain ⟨_, _, r', _⟩ := a.pr.hrid
  have := Hs.inj F.inv.sound r r'; injection this
theorem procAt {n : Nat} {P'} (e : z.w.1.procs[n]? = some P') (h : ¬ AL.Hits (wide c.U c.cap) (· / (c.cap.run + 1) = p.1) p.2 P'.p) :
    v.w.1.procs[n]? = some P' := by
  rw [F.cor.world]; unfold AL.killed; dsimp only; rw [List.getElem?_map, e, Option.map_some, if_neg h]
theorem top' (a : Top (c.add p) s (setL x L) (purge (c.U.add p) σ x.1 p ms) P m ρ) : Top c s x σ P m ρ :=
  let ⟨b, n⟩ := F.opn' a.1; let ⟨_, co⟩ := b.core'
  ⟨b, a.2.1, fun Q m' ρ' o' g d e => let ⟨_, cq⟩ := o'.core'
    a.2.2 Q m' ρ' (F.opn o' fun k => n (((cq.same_rid F.inv.sound co d).2.2 e).2.symm.trans k)) g d e⟩
theorem lists {rid hd name nl r G f len e} (h : Hs x (.rid hd name nl) rid) (b : Lists c s x σ rid hd r G f len e) :
    Lists (c.add p) s (setL x L) (purge (c.U.add p) σ x.1 p ms) rid hd r G f len e := by
  refine ⟨fun j hj => ?_, b.2⟩
  obtain ⟨q1, q2⟩ := tw_mem_hon.1 hj
  obtain ⟨Q, m, ρ', g, rfl, rfl, k⟩ := b.1 j (tw_mem_hon.2 ⟨q1, C_less F.can q2⟩)
  obtain ⟨_, co⟩ := g.core'
  obtain rfl := F.head co h
  exact ⟨Q, m, ρ', F.opn g ((co.static.lasts F.can).1 q2), rfl, rfl, k⟩
theorem last {rid hd name nl cm} (h : Hs x (.rid hd name nl) rid) (b : Last c s x σ rid hd cm) :
    Last (c.add p) s (setL x L) (purge (c.U.add p) σ x.1 p ms) rid hd cm := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  refine ⟨b1, b2, b3, b4, ?_⟩
  revert b5; split <;> intro b5
  · exact F.lists h b5
  · exact F.lists h b5
  · exact ⟨F.lists h b5.1, F.lists h b5.2⟩
theorem cur (co : Core c s x P u ρ) (n : P.p ≠ p) {P'} (a : Cur c s x σ z P ρ.rid P') :
    Cur (c.add p) s (setL x L) (purge (c.U.add p) σ x.1 p ms) { v with x := w } P ρ.rid P' := by
  have nl := F.inv.notLeft co n
  have fi : (ρ.rid, P.i) ∈ (purge (c.U.add p) σ x.1 p ms).fin ↔ (ρ.rid, P.i) ∈ σ.fin := purge_fin.trans (and_iff_left nl)
  have V := F.cor.rest.1
  refine ⟨a.alike, by show v.w.2.1.key _ _ = _; rw [V]; exact a.key, ?_, by show _ → v.w.2.1.out _ _ = _; rw [V]; exact a.out,
    by rw [fi]; exact a.live, fun q => ?_⟩
  · obtain ⟨ω, q, t, J, J', a1, a2, a3, a4, a5, a6, a7, a8⟩ := a.eng
    obtain ⟨ω', q', t', b, E⟩ := F.engC co a1
    have hon := (co.static.lasts F.can).2 n
    obtain ⟨d1, d2, _, d4⟩ := E.stay _ hon
    obtain ⟨J₂, e1, e2, e3, e4, e5⟩ := d4 J' a3 a4 a6
    refine ⟨ω', q', t', J, J₂, b, a2, e1, e2.trans a4, e3.trans a5, fun y r => (E.s y).1 (a6 y r), ?_, fun g k => ?_⟩
    · show SEq _ _ _ (view ((c.U.add p).par P.hd).C ω' P.i J₂).s; rw [e4]; exact a7
    obtain ⟨f1, f2, f3⟩ := a8 g fun r => k (fi.2 r)
    refine ⟨d2.trans f1, d1.trans f2, ?_⟩
    rw [E.b _ hon]; revert f3; split <;> intro f3
    · exact ⟨f3.1, by show BEq _ _ _ (view ((c.U.add p).par P.hd).C ω' P.i J₂); unfold BEq; rw [e5 f3.1]; exact f3.2⟩
    · exact f3
  · obtain ⟨cm, b1, b2, b3, b4⟩ := a.last (fi.1 q)
    obtain ⟨_, _, r, _⟩ := co.pr.hrid
    refine ⟨cm, F.last r b1, b2, fun k => b3 (k.imp_left fun k g => k (purge_marked.2 ⟨g, nl⟩)), ?_⟩
    revert b4; split <;> intro b4
    · exact b4
    · have sh : shareLast (c.add p) P = shareLast c P := by
        unfold shareLast
        rw [show ((c.add p).U.par P.hd).out = (c.U.par P.hd).out from AD.wc_out (R := c.U.par P.hd),
          show alone ((c.add p).U.par P.hd) = alone (c.U.par P.hd) from rfl]
      dsimp only; rw [sh, V, F.world]; exact b4
theorem invI : InvI (c.add p) s (setL x L) (purge (c.U.add p) σ x.1 p ms) { v with x := w } := by
  have I := F.inv; have W := F.world; obtain ⟨V, _, V2, V3⟩ := F.cor.rest
  have cl : ∀ {Q rid}, Two σ Q rid → (AL.Hits (wide c.U c.cap) (· / (c.cap.run + 1) = p.1) p.2 (partyI c σ rid Q) ↔ Q.p = p) := fun t => by
    obtain ⟨P, _, _, co, _, rfl, e⟩ := I.two_core t; rw [e]; exact I.hits (P := P) F.can co
  have was : ∀ {q d}, DiskWas c σ z q d → DiskWas (c.add p) (purge (c.U.add p) σ x.1 p ms) { v with x := w } q d := fun a => by
    unfold DiskWas; dsimp only; rw [V, W]; exact a
  refine { ridok := fun rid a => ?_, hs := fun rid i n a => ?_, iproc := fun n P' a => ?_, top := fun P m ρ a b => ?_, fin := fun rid i a => ?_
           marked := fun rid i a => ?_, runs := by dsimp only; rw [W, V, V2]; exact I.runs
           unused := fun n a b => (V3 n a).trans (I.unused n a b), kgs := by dsimp only; rw [W]; exact I.kgs
           bats := by dsimp only; rw [W]; exact I.bats
           names := fun y t n a => ?_, disk := fun q d a => ?_, idisk := fun q d a => ?_
           marks := by dsimp only; rw [W]; exact I.marks, quiet := by dsimp only; rw [W]; exact I.quiet, appr := I.appr
           wrote := by dsimp only; rw [W]; exact I.wrote
           said := ⟨by dsimp only; rw [W]; exact I.said.same, I.said.rids, fun r j J M y a =>
             let ⟨κ, b, d⟩ := I.said.psi r j J M y a; ⟨κ, F.bound b, d⟩⟩ }
  · obtain ⟨hd, nm, nl, ω, q, t, b, d, e⟩ := I.ridok rid a
    obtain ⟨ω', q', t', f, _⟩ := (F.cor.eng _ _ _ _ _ _ _ b a e).1
    exact ⟨hd, nm, nl, ω', q', t', b, F.runAt d, f⟩
  · obtain ⟨a, nl⟩ := purge_hs.1 a
    obtain ⟨Q, P', t, b1, b2, b3, b4⟩ := I.hs rid i n a
    have nq : Q.p ≠ p := fun q => nl ⟨Q, t.1, t.2, b1, q⟩
    refine ⟨Q, P', twoF t nq, b1, F.procAt b2 (by rw [b3.1]; exact fun k => nq ((cl t).1 k)), b3, b4.imp id
      fun ⟨P, m, ρ, g, r1, r2, r3⟩ => ⟨P, m, ρ, F.opn g ?_, r1, r2, r3⟩⟩
    obtain ⟨_, co⟩ := g.core'; obtain ⟨_, r⟩ := g.1; exact co.ofLeft r.anc (by rw [r2, r3]; exact nl)
  · have a : v.w.1.procs[n]? = some P' := a
    rw [F.cor.world] at a; unfold AL.killed at a; dsimp only at a; rw [List.getElem?_map] at a
    obtain ⟨P₀, b, e⟩ := Option.map_eq_some_iff.1 a
    have e : P'.run = P₀.run ∧ P'.i = P₀.i := by rw [← e]; split <;> exact ⟨rfl, rfl⟩
    rw [e.1, e.2]; dsimp only; rw [W]
    rcases I.iproc n P₀ b with ⟨k, ns, r, d1, d2, d3⟩ | ⟨rid, q⟩
    · refine .inl ⟨k, ns, r, d1, d2, ?_⟩
      rw [C_eq] at d3 ⊢; simp only [Cmt.bad, Bool.and_eq_true] at d3 ⊢
      exact ⟨d3.1, (AL.cor_addOn (U := wide c.U c.cap) (D := (· / (c.cap.run + 1) = p.1)) (i := p.2)).2 (.inl d3.2)⟩
    refine (Classical.em (Left σ p (rid, P₀.i))).imp (fun l => ?_) fun l => ⟨rid, purge_hs.2 ⟨q, l⟩⟩
    obtain ⟨Q, P', t, b1, b2, b3, _⟩ := I.hs rid _ n q
    rw [b] at b2; cases b2
    have ra := (I.eng Q rid t).1
    obtain ⟨R, _, _, co, _, rfl, e⟩ := I.two_core t
    have e1 : Q.hd = R.hd ∧ Q.i = R.i := by rw [e]; exact ⟨rfl, rfl⟩
    refine ⟨_, _, _, b3.2.2.2.2.2.1, ra.2.1, ?_⟩
    show ((wide (c.U.add p) c.cap).par (hdI ..)).C _ = true
    rw [hdI_par (I.num_le ra.1) (I.idx_le _), ← b1, e1.1, e1.2]
    exact byContradiction fun k => I.notLeft co ((co.static.lasts F.can).1 (Bool.eq_false_iff.2 k)) (by rw [← e1.2, b1]; exact l)
  · have a' := F.top' a
    obtain ⟨_, co⟩ := a'.1.core'
    have n := (F.opn' a.1).2
    obtain ⟨d, P', e, cu⟩ := I.top P m ρ a' b
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 d
    have hk' := (purge_hs (U := c.U.add p) (b := x.1) (ms := ms)).2 ⟨hk, I.notLeft co n⟩
    refine ⟨by rw [hk']; rfl, P', ?_, F.cur co n cu⟩
    unfold Sh.proc at e ⊢; rw [hk']; rw [hk] at e
    exact F.procAt e (by rw [cu.alike.1]; exact fun k => n ((I.hits F.can co).1 k))
  · obtain ⟨a, nl⟩ := purge_fin.1 a
    obtain ⟨b, P, m, ρ, t, r1, r2, r⟩ := I.fin rid i a
    obtain ⟨_, co⟩ := t.1.core'; obtain ⟨_, rg⟩ := t.1.1
    exact ⟨b, P, m, ρ, ⟨F.opn t.1 (co.ofLeft rg.anc (by rw [r1, r2]; exact nl)), t.2.1,
      fun Q m' ρ' g => t.2.2 Q m' ρ' (F.opn' g).1⟩, r1, r2, r⟩
  · obtain ⟨a, nl⟩ := purge_marked.1 a
    exact ⟨purge_fin.2 ⟨(I.marked rid i a).1, nl⟩, fun Q t e => by dsimp only; rw [W]; exact (I.marked rid i a).2 Q (two' t).1 e⟩
  · obtain ⟨rid, hd, nm, nl, l, b1, ⟨l0, c0, rc, b2, b2'⟩, b3, b4, b5, b6, ⟨cs, cm, b7, b8⟩, b9⟩ := I.names y t n a
    exact ⟨rid, hd, nm, nl, l, b1, ⟨l0, c0, rc, b2, F.chain b2'⟩, b3, F.runAt b4, b5, b6, ⟨cs, cm, b7, F.last b1 b8⟩,
      by dsimp only; rw [W]; exact b9⟩
  · rcases I.disk q d a with k | k
    · exact .inl ⟨(corrupted_add F.can).2 (.inl k.1), was k.2⟩
    refine (Classical.em (q = p)).imp (fun e => ⟨(corrupted_add F.can).2 (.inr e), was k.was⟩) fun e => ?_
    obtain ⟨P, ρ, d', co, b1, b2, ⟨Q, t, u1, u2⟩, rfl, b5, b6, b7, b8, b9, c1, c2, c3, c4, c5, c6⟩ := k
    exact ⟨P, ρ, d', F.core co e, b1, b2, ⟨Q, purge_two.2 ⟨t, u1 ▸ e⟩, u1, u2⟩, rfl, b5, b6, b7, purge_fin.2 ⟨b8, I.notLeft co e⟩, b9, c1,
      c2, by dsimp only; rw [W]; exact c3, c4, c5, by dsimp only; rw [V]; exact c6⟩
  · have up := AL.cor_addOn (U := wide c.U c.cap) (D := (· / (c.cap.run + 1) = p.1)) (i := p.2) (p := q)
    rcases I.idisk q d (by dsimp only at a; rw [W] at a; exact a) with k | ⟨b1, b2, Q, rid, t, b3, b4, b5⟩
    · exact .inl (up.2 (.inl k))
    refine (Classical.em (Q.p = p)).imp (fun k => up.2 (.inr (b5 ▸ (cl t).2 k))) fun nq => ?_
    obtain ⟨R, _, _, co, _, er, e⟩ := I.two_core t
    exact ⟨b1, b2, Q, rid, twoF t nq, purge_fin.2 ⟨b3, by rw [e] at nq ⊢; exact er ▸ I.notLeft (P := R) co nq⟩, b4, b5⟩
end Carry

end E2E.AR
