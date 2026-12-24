import Model.AR.AfterB
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1}
namespace Fl
variable {c : Cx} {p : Party} {s : RWorld K} {x : SB K} {σ σ' : Sh K} {z z' : RW K} {L : AK.LSt K} {u : Msg} {ρ : Rec K} {m : Inner} {hs : List Nat}
  {P Q : RProc K} (F : Fl c p s x σ z L σ' z')
include F
theorem invS : InvS (c.add p) none s (setL x L) σ' z' := by
  have I := F.inv.toInv0
  have kn : ∀ {P m hs ρ}, Known c none s x σ P m hs ρ → Reg c s x σ (x.1.name P.sk) P m hs ρ := fun a => a.resolve_right fun q => nomatch q.1
  have fv : ∀ y i ids l, .vk y i true ids l ∈ x.1.names → (Gone (setL x L) (.vk y i true ids l) ∧
      ∃ hd name nl, Hs x (.rid hd name nl) y ∧ ((c.add p).U.par hd).C i = true) ∨ ∃ Q sk, Two σ' Q y ∧ Q.i = i ∧ Q.hd.kind = .batch ∧
      SealedAt (setL x L) Q y true (others c.U Q) sk ∧ x.1.name sk = .vk y i true ids l ∧ look σ'.frecs (.vk y i true ids l) = some (y, Q.hd) ∧
      .failed Q.hd y i ∈ s.log := fun y i ids l a => (I.fvk y i ids l a).elim
    (fun ⟨q, hd, nm, nl, r1, r2⟩ => .inl ⟨F.gone q, hd, nm, nl, r1, (F.cadd _ _).2 (.inl r2)⟩) fun ⟨Q, sk, t, b1, b2, b3, b4, b5⟩ =>
    (Classical.em (Q.p = p)).imp (fun q => ⟨b4 ▸ sumGone b3 fun _ w => F.twoHot t q w, by
      obtain ⟨P, _, _, co, _, rfl, e⟩ := I.two_core t
      obtain ⟨_, _, r, _⟩ := co.pr.hrid
      rw [e] at q b1; exact ⟨_, _, _, r, (F.cadd _ _).2 (.inr (b1 ▸ co.static.party.symm.trans q))⟩⟩)
      fun q => ⟨Q, sk, F.twoF t q, b1, b2, tr_sealedAt b3, b4, by rw [F.sh]; exact b5⟩
  refine { same := F.same, sound := F.sound, rids := by rw [F.sh]; exact I.rids, src := I.src, felt := F.felt, fvk := fv
           stat := fun Q a n => F.static (I.stat Q a fun q => n ((F.cor _).2 (.inl q))) fun q => n ((F.cor _).2 (.inr q))
           two := fun Q a => let ⟨b, n⟩ := (F.two Q).1 a; let ⟨P, u, ρ, co, r, e⟩ := I.two Q b; ⟨P, u, ρ, F.core co (by rw [e] at n; exact n), r, e⟩
           vk := by rw [F.sh]; exact I.vk, shown := by rw [F.sh]; exact I.shown
           waits := fun n P m hs ρ r => I.waits n P m hs ρ (F.reg' r)
           recs := fun n ρ a => ?_, true_msg := fun n m a => ?_, pend := ⟨I.pend.1, fun e a b => ?_⟩, line := fun rid r th => ?_
           vtag := fun k i j th v a => ?_, ftag := fun k i j y v a => ?_, echo := fun k nm i j th v u a => ?_
           logged := fun P m ρ o e a => ?_, burnt := fun rid a => ?_, link := fun e a => ?_, expo := fun n a => ?_
           ps := ⟨fun n r a => ?_, by rw [F.sh]; exact I.ps.vk, fun e a b => ?_, fun k i j th v a => ?_⟩ }
  · rcases I.recs n ρ (by rw [F.sh] at a; exact a) with ⟨P, m, hs, r⟩ | q
    · obtain ⟨_, co⟩ := r.sent.core'
      exact (Classical.em (P.p = p)).symm.imp (fun q => ⟨P, m, hs, F.reg r q⟩) fun q => ⟨F.regGone r q, by rw [co.pr.entry]; exact (F.cor _).2 (.inr q)⟩
    · exact .inr ⟨F.gone q.1, (F.cor _).2 (.inl q.2)⟩
  · rcases F.msgs n with w | ⟨_, ρ, w1, w2⟩
    · rcases I.true_msg n m (w ▸ a) with ⟨P, hs, ρ, r⟩ | q
      · exact (Classical.em (P.p = p)).symm.imp (fun q => ⟨P, hs, ρ, F.reg r q⟩) (F.regGone r)
      · exact .inr (F.gone q)
    · rcases I.recs n ρ w1 with ⟨P, _, hs, r⟩ | q
      · obtain ⟨_, co⟩ := r.sent.core'
        rw [co.pr.entry] at w2; exact .inr (F.regGone r w2)
      · exact .inr (F.gone q.1)
  · refine (I.pend.2 e a b).elim (fun q => .inl ⟨F.gone q.1, fun d r => F.hot (q.2 d r)⟩) fun q => ?_
    split at q
    · rename_i w; rw [if_pos w]
      obtain ⟨q1, Q, rid, ids, l, t, q2, q3⟩ := q
      refine (Classical.em (Q.p = p)).imp (fun o => ⟨?_, q3 ▸ F.secHot t o⟩) fun o => ⟨q1, Q, rid, ids, l, F.twoF t o, q2, q3⟩
      refine q2 ▸ ((fv _ _ _ _ (q2 ▸ I.sound.lab.pend e a)).resolve_right fun ⟨Q', _, t', e', _⟩ => ?_).1
      have w := (F.two _).1 t'.1; exact w.2 ((F.one ⟨w.1, t'.2⟩ t e').trans o)
    · rename_i w; rw [if_neg w]
      obtain ⟨P, hs, ρ, r, d⟩ := q
      exact (Classical.em (P.p = p)).imp (fun o => ⟨F.regGone r o, d ▸ F.hsHot r.sent o⟩) fun q => ⟨P, hs, ρ, F.reg r q, d⟩
  · rw [F.line, I.line]
    refine ⟨fun ⟨⟨P, m, ρ, o, a1, a2, a3, a4⟩, n, ρ', b1, b2, b3, b4, b5, b6⟩ => ?_, fun ⟨P, m, ρ, o, a⟩ => ?_⟩
    · obtain ⟨Q, m', hs, r'⟩ := (I.recs n ρ' b1).resolve_right fun q => b6 ((F.cor _).2 (.inl q.2))
      obtain ⟨_, co⟩ := r'.sent.core'
      rw [co.pr.entry] at b5 b6
      have nm := r'.name; subst nm
      have o' := r'.open I b2
      exact ⟨Q, m', ρ', F.opn o' fun q => b6 ((F.cor _).2 (.inr q)), b3, b4, b5,
        ((I.open_same o' o b3 (b4.trans a2.symm) (b5.trans a3.symm)).1).trans a4⟩
    · obtain ⟨o', n⟩ := F.opn' o
      obtain ⟨_, co⟩ := o.core; obtain ⟨hs, r⟩ := o'.1
      exact ⟨⟨P, m, ρ, o', a⟩, _, ρ, r.entry, by rw [o'.2]; rfl, a.1, a.2.1, by rw [co.pr.entry]; exact a.2.2.1,
        by rw [co.pr.entry]; exact Bool.eq_false_iff.1 co.static.slot.2⟩
  · refine (I.vtag k i j th v a).elim (fun q => .inl (F.hot q)) fun ⟨P, m, hs, ρ, b, b1, b2, b3, b4⟩ => ?_
    obtain ⟨_, co⟩ := b.sent.1.core'
    exact (Classical.em (P.p = p)).imp (fun q => b4 ▸ F.keyHot co q (peers_others b3)) fun q => ⟨P, m, hs, ρ, .inl (F.reg (kn b) q), b1, b2, b3, b4⟩
  · exact (I.ftag k i j y v a).elim (fun q => .inl (F.hot q)) fun ⟨Q, t, b1, b2, b3, b4, b5⟩ =>
      (Classical.em (Q.p = p)).imp (fun q => b4 ▸ F.twoHot t q b3) fun q => ⟨Q, F.twoF t q, b1, b2, b3, b4, b5⟩
  · rcases I.echo k nm i j th v u a with q | ⟨P, m, hs, ρ, b, b1, b2, b3, b4, b5, b6⟩ | q
    · exact .inl (F.hot q)
    · obtain ⟨_, co⟩ := b.sent.1.core'
      exact (Classical.em (P.p = p)).imp (fun q => b5 ▸ F.keyHot co q (peers_others (co.pr.tl _ b3)))
        fun q => .inl ⟨P, m, hs, ρ, .inl (F.reg (kn b) q), b1, b2, b3, b4, b5, by rw [F.sh]; exact b6⟩
    · exact (F.aside q).imp_right .inr
  · obtain ⟨o', n⟩ := F.opn' o
    obtain ⟨_, co⟩ := o'.core
    have := I.logged P m ρ o' e a
    rw [F.sh]; exact ⟨this.1, fun u v => F.logged P _ ρ co n _ _ _ _ (this.2 u v)⟩
  · obtain ⟨Q, b1, t, k, f⟩ := I.burnt rid (by rw [F.sh] at a; exact a)
    obtain ⟨P, _, _, co, _, er, e⟩ := I.two_core t
    have f' : ∀ i ∈ ((c.add p).U.par Q.hd).hon (c.U.par Q.hd).places, .failed Q.hd rid i ∈ s.log ∧ ∃ Q', Two σ' Q' rid ∧ Q'.i = i := fun i q => by
      obtain ⟨q1, q2⟩ := tw_mem_hon.1 q
      obtain ⟨u, Q', t', rfl⟩ := f i (tw_mem_hon.2 ⟨q1, F.more q2⟩)
      obtain ⟨P', _, _, co', _, er', e'⟩ := I.two_core t'
      exact ⟨u, Q', F.twoF t' (by rw [e']; exact F.stays (Q := P') co co' (er'.trans er.symm) (by rw [e, e'] at q2; exact q2)), rfl⟩
    have ok : ((c.add p).U.par Q.hd).Ok := by rw [e]; exact (AX.more_add c.U p).ok co.static.ok
    obtain ⟨i, hi⟩ := tw_hon_exists ok
    obtain ⟨_, Q', t', _⟩ := f' i (tw_mem_hon.2 ⟨List.mem_append_left _ (tw_mem_hon.1 hi).1, (tw_mem_hon.1 hi).2⟩)
    have eh := (I.ground.two_task ⟨((F.two _).1 t'.1).1, t'.2⟩ t).1
    refine ⟨Q', ?_, t', eh ▸ k, eh ▸ f'⟩
    rw [eh]; cases w : look σ'.line (rid, ((c.add p).U.par Q.hd).k + 8) with
    | none => rfl
    | some y => exact absurd (b1.symm.trans ((F.line _ _ _).1 w).1) nofun
  · refine (I.link e a).elim (fun q => .inl ⟨F.under q.1, F.under q.2.1, q.2.2⟩) fun ⟨Q, Q', rid, n, d, d', t, t', b1, b2, b3, b4, b5⟩ => ?_
    exact (Classical.em (Q.p = p)).imp (fun q => ⟨b4 ▸ F.seedU t q b2, b5 ▸ F.seedU t' ((F.one t t' b1).symm.trans q) b3,
        let ⟨k, y, _, _, r, _⟩ := SeedOf.form I ⟨Q, d, t, rfl, b2, b4.symm⟩; let ⟨k', y', _, _, r', _⟩ := SeedOf.form I ⟨Q', d', t', rfl, b3, b5.symm⟩
        ⟨k, k', y, y', _, _, n, r, r'⟩⟩)
      fun q => ⟨Q, Q', rid, n, d, d', F.twoF t q, F.twoF t' (F.one t t' b1 ▸ q), b1, b2, b3, b4, b5⟩
  · refine (I.expo n a).elim (fun q => .inl (F.hot q)) fun q => ?_
    by_cases sd : n.opens = some .seed
    · obtain ⟨Q, rid, b, d, t, b1, b2, b3⟩ := q.2 sd
      refine (Classical.em (Q.p = p)).imp (fun w => b2 ▸ (F.seedU t w b1).hot) fun w => ⟨fun r => (by rw [sd] at r; cases r), fun _ =>
        ⟨Q, rid, b, d, F.twoF t w, b1, b2, b3.imp (by rw [F.sh]; exact id) fun ⟨P, m, ρ, o, r1, r2, r⟩ => ⟨P, m, ρ, F.opn o fun v => ?_, r1, r2, r⟩⟩⟩
      obtain ⟨_, co⟩ := o.core; obtain ⟨R, _, _, cq, _, er, e⟩ := I.two_core t
      rw [e] at w r2; exact w (((cq.same_rid I.sound co (er.trans r1.symm)).2.2 r2.symm).2.trans v)
    · exact .inr ⟨by rw [F.sh]; exact q.1, fun r => absurd r sd⟩
  · exact (I.ps.recs n r (by rw [F.sh] at a; exact a)).elim (fun ⟨m, q⟩ => (F.preg q).imp (fun w => ⟨m, w⟩) fun w => ⟨w.1, (F.cor _).2 (.inr w.2)⟩)
      fun q => .inr ⟨F.gone q.1, (F.cor _).2 (.inl q.2)⟩
  · exact ⟨(I.ps.pend e a b).1, (I.ps.pend e a b).2.elim (fun ⟨r, q⟩ => (F.preg q).imp (fun w => ⟨r, w⟩) (·.1)) fun q => .inr (F.gone q)⟩
  · rcases I.ps.tag k i j th v a with q | ⟨P, κ, t, m, b, ⟨b1, b2, b3⟩ | b1⟩
    · exact .inl (F.hot q)
    · exact (F.tie b b2 b3).imp_right fun q => ⟨P, κ, t, m, q, .inl ⟨b1, b2, b3⟩⟩
    · have w := F.bound b1
      obtain ⟨Q, v, v', m', _, d, _⟩ := id w
      exact .inr ⟨Q, κ, v', m', Hs.fn (b := x) d.sign b.sign ▸ d, .inr w⟩
end Fl

end E2E.AR
