import Model.AR.AfterA
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1}
namespace Fl
variable {c : Cx} {p : Party} {s : RWorld K} {x : SB K} {σ σ' : Sh K} {z z' : RW K} {L : AK.LSt K} {u : Msg} {ρ : Rec K} {m : Inner} {hs : List Nat}
  {P Q : RProc K} (F : Fl c p s x σ z L σ' z')
include F
theorem keyed (a : Static c s x P) (e : P.p = p) : (x.2.keys p).isSome := by
  obtain ⟨_, _, _, _, k, _⟩ := a.draw; rw [← e, k]; rfl
theorem svU (a : Static c s x P) (e : P.p = p) : Under (setL x L) (x.1.name P.sv) := by
  obtain ⟨_, _, _, _, _, _, sv, _⟩ := a.draw; rw [sv]; exact e ▸ F.corrupted.2.2 (F.keyed a e)
theorem newHot (a : Core c s x P u ρ) (e : P.p = p) {j} (k : j ∈ keyPlaces (c.U.par P.hd) P.i) : Hot (setL x L) (x.1.name (P.pk j)) := by
  obtain ⟨P0, ns, cts, th0, st, b, _, t, _⟩ := a.pr.root
  rw [t.2.1, t.2.2.2.1, ← st.cts_places] at k
  obtain ⟨y, he, rfl⟩ := List.mem_map.1 k
  obtain ⟨tk, _, d⟩ := b.new
  obtain ⟨_, n, dn, _, _, _, _, _, pn⟩ := d y he
  have e0 : P0.p = p := t.1.symm.trans e
  have ky := F.keyed st e0
  obtain ⟨_, _, _, _, _, _, sv, _, _, a7⟩ := st.draw
  obtain ⟨_, tg, b2, _⟩ := a7 y he
  refine pn.elim (fun q => af_pairHot (x := setL x L) q ?_ ?_) fun q => F.hot q.2.2.1 <;> clear pn
  · cases tg with
    | inr _ => exact .inl (F.inv.sound.encTo _ _ _ _ _ b2)
    | inl q =>
      obtain ⟨k, _, w⟩ := F.inv.sound.made _ (F.inv.sound.enc _ _ _ _ _ b2).1
      dsimp only at w; rw [w] at b2
      exact .inr ⟨k, w, F.all ky _ _ _ _ _ _ b2 (.inr (by dsimp only; rw [sv]; exact e0))⟩
  · rename_i q; clear q
    have w := dn.2; unfold decN at w; split at w
    · rename_i r q; cases w
      have mm := List.mem_of_find?_eq_some q
      obtain ⟨k, _, w⟩ := F.inv.sound.made _ mm
      have r1 : r.1 = p := (show r.1 = P0.p by have := List.find?_some q; simp at this; exact this.1).trans e0
      exact .inr ⟨k, w, F.recv ky r.2.1 k (by rw [← r1, ← w]; exact mm)⟩
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 w; exact .inl rfl
theorem keyHot (a : Core c s x P u ρ) (e : P.p = p) {j} (hj : j ∈ others c.U P) : Hot (setL x L) (x.1.name (P.pk j)) := by
  by_cases k : j ∈ keyPlaces (c.U.par P.hd) P.i
  · exact F.newHot a e k
  obtain ⟨o, _, _, j0, rfl, a1, a2, _⟩ := old_case a.static hj k
  obtain ⟨d, d1, _, _, _, _, d5⟩ := (twIte.1 a.static.load).1 o
  obtain ⟨R, _, _, co, hx, hr, _, ep, _, _, _, _, pk, _⟩ := (F.inv.disk _ d d1).resolve_left fun q => Bool.eq_false_iff.1 a.static.slot.2 q.1
  obtain ⟨_, k', n⟩ := co.stores hx hr
  obtain ⟨no, f⟩ := storer co.static k' n
  have f1 := (f j0 (ep ▸ a1) (ep ▸ a2)).1
  have := F.newHot co (ep.trans e) (byContradiction fun n => no (old_case co.static f1 n).1)
  rw [d5 _ k, pk]; dsimp only
  split <;> rename_i q <;> simp only [q, if_true, if_false] at this <;> exact this
omit F in
theorem sumGone {y w G k} (sl : SealedAt x P y w G k) (ht : ∀ j ∈ G, Hot (setL x L) (x.1.name (P.pk j))) : Gone (setL x L) (x.1.name k) :=
  (tr_sealedAt (L := L) sl).gone ht
theorem regGone {n} (a : Reg c s x σ n P m hs ρ) (e : P.p = p) : Gone (setL x L) n :=
  let ⟨_, co⟩ := a.sent.core'; a.name ▸ sumGone a.sealed fun _ q => F.keyHot co e (peers_others q)
theorem twoHot {rid} (t : Two σ Q rid) (e : Q.p = p) {j} (hj : j ∈ others c.U Q) : Hot (setL x L) (x.1.name (Q.pk j)) := by
  obtain ⟨P, _, _, co, _, _, q⟩ := F.inv.toInv0.two_core t
  rw [q] at e hj ⊢; exact F.keyHot co e hj
theorem seedU {rid} (t : Two σ Q rid) (e : Q.p = p) {a d : Nat} (q : Q.seeds[a]? = some d) : Under (setL x L) (x.1.name d) := by
  obtain ⟨P, _, _, co, _, _, w⟩ := F.inv.toInv0.two_core t
  obtain ⟨_, _, _, _, _, _, _, _, sd, _⟩ := (F.inv.toInv0.says co).rid
  rw [w] at e q; rw [(sd.2 _ _ q).2]; exact F.svU co.static e
/-- A process at a place that stays honest, in the run of P, is not of p. -/
theorem stays {u' ρ'} (a : Core c s x P u ρ) (b : Core c s x Q u' ρ') (e : ρ'.rid = ρ.rid) (o : ((c.add p).U.par P.hd).C Q.i = false) : Q.p ≠ p := fun q => by
  rw [← (b.same_rid F.inv.sound a e).1, C_eq, ← b.static.party] at o
  exact Bool.eq_false_iff.1 o (by simp only [Cmt.bad, Bool.and_eq_true]; exact ⟨decide_eq_true b.static.slot.1, (F.cor _).2 (.inr q)⟩)
theorem lists (a : Core c s x P u ρ) {r G f len e} (b : Lists c s x σ ρ.rid P.hd r G f len e) : Lists (c.add p) s (setL x L) σ' ρ.rid P.hd r G f len e :=
  ⟨fun j hj => let ⟨q1, q2⟩ := tw_mem_hon.1 hj; let ⟨Q, m, ρ', o, w⟩ := b.1 j (tw_mem_hon.2 ⟨q1, F.more q2⟩); let ⟨_, co⟩ := o.core
    ⟨Q, m, ρ', F.opn o (F.stays a co w.1 (w.2.1 ▸ q2)), w⟩, b.2⟩
theorem last (a : Core c s x P u ρ) {cm} (b : Last c s x σ ρ.rid P.hd cm) : Last (c.add p) s (setL x L) σ' ρ.rid P.hd cm := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  refine ⟨b1, b2, b3, b4, ?_⟩
  revert b5; split <;> intro b5
  · exact F.lists a b5
  · exact F.lists a b5
  · exact ⟨F.lists a b5.1, F.lists a b5.2⟩
theorem notLeft (a : Core c s x P u ρ) (n : P.p ≠ p) : ¬ Left σ p (ρ.rid, P.i) := fun ⟨Q, t1, t2, e1, e2⟩ => by
  obtain ⟨R, _, _, co, _, er, q⟩ := F.inv.toInv0.two_core ⟨t1, t2⟩
  rw [q] at e1 e2; exact n (((co.same_rid F.inv.sound a er).2.2 e1).2.symm.trans e2)
theorem had {hd cs rid a} (b : Had c σ hd cs rid a) : Had (c.add p) σ' hd cs rid a := by
  unfold Had Back; rw [F.saidE]; exact b
theorem ready {R} (co : Core c s x P u ρ) (n : P.p ≠ p) (a : Ready c s x σ P R ρ.rid) : Ready (c.add p) s (setL x L) σ' P R ρ.rid := by
  obtain ⟨b1, b2, b3, b4, cm, b5, b6, b8⟩ := a
  obtain ⟨_, b4⟩ := Option.isSome_iff_exists.1 b4
  exact ⟨b1, b2, (F.fin _).2 ⟨b3, F.notLeft co n⟩, Option.isSome_iff_exists.2 ⟨_, F.msgF b4⟩, cm, F.last co b5, tr_chainB (h := fun d => ((c.U.add p).fit d).2.2.2) b6, b8⟩
theorem psent {κ th th'} (a : PSent c s x σ P κ th th' m) (n : P.p ≠ p) : PSent (c.add p) s (setL x L) σ' P κ th th' m := by
  obtain ⟨m₀, hs, ρ, R, a1, a2, a3, a4, a5⟩ := a.rdy
  obtain ⟨_, co⟩ := a1.core'
  exact ⟨⟨m₀, hs, ρ, R, F.sent a1 n, tr_sealedAt a2, a3, a3 ▸ F.ready co n (a3 ▸ a4), a5⟩, ⟨a.ok.1, a.ok.2.1, fun b q => F.had (a.ok.2.2 b q)⟩,
    a.log, a.sign, a.view, a.ent, a.tags⟩
theorem psHd {κ t t' v v' m'} (a : PSent c s x σ P κ t t' m) (b : PSent c s x σ Q κ v v' m') : Q.hd = P.hd :=
  let ⟨_, _, a1, a2⟩ := a.core; let ⟨_, _, b1, b2⟩ := b.core; (b1.same_rid F.inv.sound a1 (b2.trans a2.symm)).1
theorem sends {κ t t' j} (a : PSent c s x σ P κ t t' m) (b : Sends c s x σ κ j) (o : ((c.add p).U.par P.hd).C j = false) :
    Sends (c.add p) s (setL x L) σ' κ j := by
  obtain ⟨Q, v, v', m', b, rfl⟩ := b
  obtain ⟨_, _, a1, a2⟩ := a.core; obtain ⟨_, _, b1, b2⟩ := b.core
  exact ⟨Q, v, v', m', F.psent b (F.stays a1 b1 (b2.trans a2.symm) o), rfl⟩
omit F in
theorem af_some {U : Setup} {hd : Head} {i ms l} (ok : ((U.add p).par hd).Ok) (w : Wide U hd i ms l) :
    ∃ j ∈ (U.par hd).S, (j = i ∨ j ∈ l) ∧ ((U.add p).par hd).C j = false := by
  refine byContradiction fun n => ?_
  have a : ((U.par hd).S.filter fun j => decide (j = i ∨ j ∈ l)).length ≤ ((U.par hd).S.filter ((U.add p).par hd).C).length := by
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    exact List.countP_mono_left fun j hj q => byContradiction fun b => n ⟨j, hj, of_decide_eq_true q, Bool.eq_false_iff.2 b⟩
  have b : ((U.par hd).S.filter ((U.add p).par hd).C).length ≤ (U.com hd.desc).f := ps_bad ok
  have d := (U.fit hd.desc).1; have w := w.1
  unfold Cmt.need at w; unfold Cmt.f at b; omega
omit F in
theorem af_wider {U : Setup} {hd : Head} {i j ms l} (w : Wide U hd i ms l) : Wide U hd j ms (i :: l) := by
  have a : ((U.par hd).S.filter fun k => decide (k = i ∨ k ∈ l)).Sublist ((U.par hd).S.filter fun k => decide (k = j ∨ k ∈ i :: l)) :=
    by
    rw [show ((U.par hd).S.filter fun k => decide (k = i ∨ k ∈ l)) =
      ((U.par hd).S.filter fun k => decide (k = j ∨ k ∈ i :: l)).filter fun k => decide (k = i ∨ k ∈ l) by
        rw [List.filter_filter]; exact List.filter_congr fun k _ => by by_cases q : k = i ∨ k ∈ l <;> simp [q]]
    exact List.filter_sublist
  exact ⟨Nat.le_trans w.1 a.length_le, Nat.le_trans w.2 (a.filter _).length_le⟩
theorem bound {κ} (a : Bound c s x σ κ) : Bound (c.add p) s (setL x L) σ' κ := by
  obtain ⟨P, t, t', m, l, a, w, all⟩ := a
  have all' : ∀ j ∈ (c.U.par P.hd).S, j = P.i ∨ j ∈ l → ((c.add p).U.par P.hd).C j = false → Sends (c.add p) s (setL x L) σ' κ j := fun j q r o =>
    F.sends a (r.elim (fun e => ⟨P, t, t', m, a, e.symm⟩) (all j (tw_mem_hon.2 ⟨q, F.more o⟩))) o
  obtain ⟨_, _, a1, a2⟩ := a.core
  obtain ⟨j, q, r, o⟩ := af_some ((AX.more_add c.U p).ok a1.static.ok) w
  obtain ⟨Q, v, v', m', b, -⟩ := all' j q r o
  have e : Q.hd = P.hd := by
    obtain ⟨_, _, _, _, b1, -, b2, -⟩ := b.rdy; obtain ⟨_, b1⟩ := (F.sent' b1).1.core'
    exact (b1.same_rid F.inv.sound a1 (b2.trans a2.symm)).1
  exact ⟨Q, v, v', m', P.i :: l, b, by rw [e]; exact af_wider (U := c.U) w, fun k hk hL => by
    rw [e] at hk; exact all' k (tw_mem_hon.1 hk).1 (List.mem_cons.1 hL) (tw_mem_hon.1 hk).2⟩
theorem tie {κ t t' j k} (a : PSent c s x σ P κ t t' m) (hj : j ∈ pG c.U P) (e : x.1.name (P.pk j) = k) :
    Hot (setL x L) k ∨ PSent (c.add p) s (setL x L) σ' P κ t t' m := (Classical.em (P.p = p)).imp
  (fun q => let ⟨_, _, co, _⟩ := a.core; e ▸ F.keyHot co q (pG_others hj)) (F.psent a)
theorem aside {k nm i j th v} (a : Aside c s x σ k nm i j th v) : Hot (setL x L) k ∨ Aside (c.add p) s (setL x L) σ' k nm i j th v := by
  cases nm <;> first | exact a.elim | skip
  · exact let ⟨P, κ, t, m, a, b, d, e, f⟩ := a; (F.tie a e f).imp_right fun q => ⟨P, κ, t, m, q, b, d, e, f⟩
  · exact let ⟨κ, cm, w, ⟨P, t, t', m, a, b, e, f⟩, r⟩ := a
      (F.tie a e f).imp_right fun q => ⟨κ, cm, w, ⟨P, t, t', m, q, b, e, f⟩, tr_pchain r.1, r.2.1, F.saidE ▸ r.2.2⟩
  · refine .inr (Or.imp_left (fun ⟨who, a, d, nm, dg, b, f⟩ => ⟨who, a, d, nm, dg, b, fun w e o => f w e ?_⟩) a)
    exact Bool.eq_false_iff.2 fun q => Bool.eq_false_iff.1 o (by
      simp only [Cmt.bad, Bool.and_eq_true] at q ⊢; exact ⟨q.1, (F.cor (d, w)).2 (.inl q.2)⟩)
theorem preg {n r} (a : PReg c s x σ n r m) : PReg (c.add p) s (setL x L) σ' n r m ∨ (Gone (setL x L) n ∧ r.P.p = p) := by
  obtain ⟨P, th, sk, a1, a2, a3, a4, a5, a6⟩ := a
  obtain ⟨_, _, co, _⟩ := a1.core
  exact (Classical.em (P.p = p)).symm.imp (fun q => ⟨P, th, sk, F.psent a1 q, a2, tr_sealedAt a3, a4, by rw [F.sh]; exact a5, a6⟩)
    fun q => ⟨a4 ▸ sumGone a3 fun _ w => F.keyHot co q (pG_others (bound_pG w)), a6.1.trans q⟩
theorem one {Q' rid} (t : Two σ Q rid) (t' : Two σ Q' rid) (e : Q.i = Q'.i) : Q.p = Q'.p := by
  obtain ⟨_, _, _, a, _, b, q⟩ := F.inv.toInv0.two_core t; obtain ⟨_, _, _, a', _, b', q'⟩ := F.inv.toInv0.two_core t'
  rw [q, q'] at e ⊢; exact ((a.same_rid F.inv.sound a' (b.trans b'.symm)).2.2 e).2
theorem hsHot (a : Sent c s x P m hs ρ) (e : P.p = p) : ∀ n ∈ hs.map x.1.name, Hot (setL x L) n := fun n q0 => by
  obtain ⟨d, q, rfl⟩ := List.mem_map.1 q0
  obtain ⟨_, co, _, w⟩ := a.core
  obtain ⟨_, _, _, _, g⟩ := hs_spec F.inv.toInv0.base co (w ▸ q)
  obtain ⟨_, _, _, _, _, _, _, _, sd, _⟩ := (F.inv.toInv0.says co).rid
  rw [(sd.2 _ _ g).2]; exact (F.svU co.static e).hot
theorem secHot {rid} (t : Two σ Q rid) (e : Q.p = p) : ∀ n ∈ secretsOf x.1 Q, Hot (setL x L) n := fun n q0 => by
  obtain ⟨d, q1, rfl⟩ := List.mem_map.1 q0
  rcases List.mem_append.1 q1 with q | q2
  · obtain ⟨a, q⟩ := List.getElem?_of_mem q; exact (F.seedU t e q).hot
  · obtain ⟨r, q, rfl⟩ := List.mem_map.1 q2
    clear q0 q1 q2
    obtain ⟨P, _, _, co, _, _, w⟩ := F.inv.toInv0.two_core t
    rw [w] at q e
    have sy := (F.inv.toInv0.says co).rk
    have k := F.keyHot co e (partners_others (show r.1 ∈ _ by rw [← sy.1]; exact List.mem_map.2 ⟨r, q, rfl⟩))
    have d := (sy.2 r q).2
    generalize x.1.name (P.pk r.1) = a at k d
    cases a <;> first | (obtain ⟨_, _, d⟩ := d; rw [d]; trivial) | (rw [show _ = _ from d]; exact k)
theorem pinv (a : PInv c s x σ P) (n : P.p ≠ p) : PInv (c.add p) s (setL x L) σ' P := by
  refine ⟨F.static a.static n, a.idle, fun rid h1 h2 h3 => ?_, a.dead_t⟩
  obtain ⟨P₀, u, ρ, co, rfl, A, b, d⟩ := a.live rid h1 h2 h3
  have e : P.p = P₀.p ∧ P.hd = P₀.hd := d.elim (fun q => by rw [q]; exact ⟨rfl, rfl⟩) fun ⟨⟨_, _, _, _, _, _, _, q⟩, _⟩ => by rw [q]; exact ⟨rfl, rfl⟩
  have n0 : P₀.p ≠ p := e.1 ▸ n
  refine ⟨P₀, u, ρ, F.core co n0, rfl, F.anc A n0, b.imp_right fun ⟨m, hs, b1, b2, b3⟩ => ⟨m, hs, F.sent b1 n0, tr_sealedAt b2, F.recsE ▸ b3⟩,
    d.imp_right fun ⟨d1, ⟨d2, d3⟩, d4⟩ => ⟨F.ready co n0 d1, ⟨fun b q => F.had (d2 b q), d3.1, fun t φ q => tr_sealedAt (d3.2 t φ q)⟩, fun k q φ r => ?_⟩⟩
  have w := d4 k q φ r
  obtain ⟨Q, t, t', m, g, ei⟩ := w.beg
  obtain ⟨_, _, cq, er⟩ := g.core
  exact ⟨⟨Q, t, t', m, F.psent g (F.stays co cq er (by rw [ei, ← e.2]; exact (F.static a.static n).hon)), ei⟩, w.len, w.sign, w.mu, w.one,
    fun o => let ⟨⟨cm, v1⟩, v2, v3⟩ := w.two o; ⟨⟨cm, tr_pchain v1⟩, v2, F.saidE ▸ v3⟩⟩
end Fl

end E2E.AR
