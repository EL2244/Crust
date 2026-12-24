import Model.AR.AfterB
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1}
/-! Whose sums are gone after a corruption. -/
theorem af_ng {c : Cx} {s : RWorld K} {x : SB K} {σ : Sh K} {P κ th t m} (B : Base c s x) (h : PSent c s x σ P κ th t m) {u : Nat}
    (sl : SealedAt x P th none (RO.bound c.U P.hd P.i (κ.2.2.2.take 32)) u) : ¬ Gone x (x.1.name u) := fun g => by
  obtain ⟨_, _, co, _⟩ := h.core
  have ok := co.static.ok
  have w := h.ok.2.1.2.2.2.1
  have a := ps_cnt (fun j => decide (j = P.i ∨ j ∈ inMask (κ.2.2.2.take 32) 0)) (c.U.par P.hd).C P.i _ (nodup_of_ltL ok.S_sorted) fun j hj q => by
    refine Classical.or_iff_not_imp_left.2 fun ne => Classical.byContradiction fun b => ?_
    have hg := (pG_mem (U := c.U) (P := P)).2 ⟨hj, ne⟩
    exact sl.not_gone (List.mem_filter.2 ⟨hg, decide_eq_true ((_root_.of_decide_eq_true q).resolve_left ne)⟩)
      ((B.says co).cold j (pG_others hg) (by simpa using b)) g
  have b : ((c.U.par P.hd).S.filter (c.U.par P.hd).C).length ≤ (c.U.com P.hd.desc).f := ps_bad ok
  have d := (c.U.fit P.hd.desc).1
  unfold Cmt.need at w; unfold Cmt.f at b
  split at a <;> omega
namespace Fl
variable {c : Cx} {p : Party} {s : RWorld K} {x : SB K} {σ σ' : Sh K} {z z' : RW K} {L : AK.LSt K} {u : Msg} {ρ : Rec K} {m : Inner} {hs : List Nat}
  {P Q : RProc K} (F : Fl c p s x σ z L σ' z')
include F
variable {th : Y} {i : Id} {ids ids' : List Id} {l l' : List (KN K)}
theorem regOf (a : .vk th i false ids l ∈ x.1.names) : Gone x (.vk th i false ids l) ∨
    ∃ P m hs ρ, Reg c s x σ (.vk th i false ids l) P m hs ρ ∧ P.th = th ∧ P.i = i := by
  obtain ⟨ρ, r⟩ := Option.isSome_iff_exists.1 (F.inv.vk _ _ _ _ a)
  refine (F.inv.recs _ _ r).symm.imp (·.1) fun ⟨P, m, hs, q⟩ => ⟨P, m, hs, ρ, q, ?_⟩
  obtain ⟨_, _, e, _⟩ := q.sealed.isVk
  have := KN.vk.inj (q.name.symm.trans e); exact ⟨this.1.symm, this.2.1.symm⟩
theorem pregOf (a : .vk th i none ids l ∈ x.1.names) : Gone x (.vk th i none ids l) ∨
    ∃ P m r, PReg c s x σ (.vk th i none ids l) r m ∧ PSent c s x σ P r.κ th r.th m ∧ P.i = i ∧ r.P.p = P.p ∧
      look σ.precs (.vk th i none ids l) = some r := by
  obtain ⟨r, e⟩ := Option.isSome_iff_exists.1 (F.inv.ps.vk _ _ _ _ a)
  refine (F.inv.ps.recs _ _ e).symm.imp (·.1) fun ⟨m, q⟩ => ?_
  obtain ⟨P, t, sk, a1, _, a3, a4, _, a6, _⟩ := id q
  obtain ⟨_, _, w, _⟩ := a3.isVk
  have := KN.vk.inj (a4.symm.trans w)
  exact ⟨P, m, r, q, this.1 ▸ a1, this.2.1.symm, a6, e⟩
theorem shut {n} (a : n ∈ x.1.names) (o : look x.1.opened n = none) : ¬ Gone x n := fun g => by
  have := F.inv.gone n a g; rw [o] at this; cases this
/-- All sums on the hash before round k + 9 are open. -/
theorem away {n P₀ r sum rc} (a : Reg (c.add p) s (setL x L) σ' n P m hs ρ) (k : P.hd.kind = .batch) (e : P.round = (c.U.par P.hd).k + 9)
    (g : Got (c.add p) (setL x L) P₀ r sum rc P.th) : WarmAt (setL x L) P₀.th false := fun i ids l mem u hu => by
  have I := F.inv.toInv0
  obtain ⟨_, co⟩ := (F.reg' a).sent.core'
  obtain ⟨R, _, _, _, _, _, c0, g0, sl, op, _, _, _, _, eh, _⟩ := co.under (by omega)
  have et : P₀.th = R.th := by have := Hs.inj I.sound (b := x) g.hth g0.hth; injection this
  have o : (look x.1.opened (.vk P₀.th i false ids l)).isSome := by
    rcases F.regOf mem with q | ⟨Q, _, _, _, q, e1, e2⟩
    · exact F.inv.gone _ mem q
    obtain ⟨_, cq⟩ := q.sent.core'
    rw [← q.name]
    by_cases w : Q.i = R.i
    · rw [(I.base.twinC cq c0 w (e1.trans et)).2.2.2.2.2.2.2 q.sealed sl]; exact op
    have sm := cq.same_th I.sound c0 (e1.trans et)
    obtain ⟨T, _, _, ot, t1, t2, _⟩ := I.all_openC c0 (F.inv.warm.at I.sound _) sl op (.inr (eh ▸ k)) (fun _ e => nomatch e)
      (fun _ _ _ => (F.inv.msgs ..).2) (j := Q.i)
      ((peers_listed fun v => by rw [eh, k] at v; cases v.1).2 ⟨by rw [← sm.2.1, ← sm.2.2.2.1]; exact cq.listed, w⟩) (sm.2.1 ▸ cq.static.hon)
    obtain ⟨_, _, st, _⟩ := ot.sent; obtain ⟨_, ct⟩ := ot.core
    have en := (I.base.twinC ct cq t1 (t2.trans (e1.trans et).symm)).2.2.2.2.2.2.2 st q.sealed
    have := ot.2
    rw [en, q.name] at this; rw [q.name]; exact (F.inv.msgs ..).1 (by rw [this]; rfl)
  obtain ⟨_, o⟩ := Option.isSome_iff_exists.1 o
  rcases I.sound.opened _ _ o with q | ⟨_, _, _, _, _, q, _, w⟩
  · exact absurd rfl q
  · cases q; exact .inl (w u hu)
variable (B : Base (c.add p) s (setL x L))
include B
theorem regP {n} (a : Reg c s x σ n P m hs ρ) (g : Gone (setL x L) n) : P.p = p := byContradiction fun q => (F.reg a q).not_gone B g
theorem pregP {n r} (a : PReg c s x σ n r m) (g : Gone (setL x L) n) : r.P.p = p :=
  ((F.preg a).resolve_left fun ⟨_, _, _, a1, _, a3, a4, _⟩ => af_ng B a1 a3 (a4 ▸ g)).2
theorem msgsIff : (look σ'.msgs (.vk th i false ids l)).isSome ↔ (look x.1.opened (.vk th i false ids l)).isSome ∨
    (.vk th i false ids l ∈ x.1.names ∧ Gone (setL x L) (.vk th i false ids l)) := by
  have up : (look x.1.opened (.vk th i false ids l)).isSome → (look σ'.msgs (.vk th i false ids l)).isSome := fun o =>
    let ⟨_, q⟩ := Option.isSome_iff_exists.1 ((F.inv.msgs ..).2 o); Option.isSome_iff_exists.2 ⟨_, F.msgF q⟩
  refine ⟨fun a => (F.msgs (.vk th i false ids l)).imp (fun q => (F.inv.msgs ..).1 (by rw [← q]; exact a)) fun w => ?h1, fun a => a.elim up fun w => ?h2⟩
  case h1 =>
    obtain ⟨_, ρ, r, e⟩ := w
    obtain ⟨P, _, _, q⟩ := (F.inv.recs _ _ r).resolve_right fun q => Bool.eq_false_iff.1 F.can.2.1 (e ▸ q.2)
    obtain ⟨_, co⟩ := q.sent.core'; obtain ⟨_, _, _, w⟩ := q.sealed.isVk
    rw [co.pr.entry] at e; exact ⟨q.name ▸ w, F.regGone q e⟩
  case h2 =>
    obtain ⟨a, g⟩ := w
    rcases F.regOf a with q | ⟨P, _, _, ρ, q, _⟩
    · exact up (F.inv.gone _ a q)
    · obtain ⟨_, co⟩ := q.sent.core'
      exact F.own _ ρ q.entry (by rw [co.pr.entry]; exact F.regP (P := P) B q g)
theorem owner {n} (a : n ∈ x.1.names) (g : Gone (setL x L) n) (o : look x.1.opened n = none) (nf : isFail n = false) :
    (∃ ρ, look σ.recs n = some ρ ∧ ρ.P.p = p) ∨ ∃ ρ, look σ.precs n = some ρ ∧ ρ.P.p = p := by
  obtain ⟨th, i, w, ids, l, rfl, _⟩ := id g
  rcases w with _ | _ | _
  · obtain ⟨_, _, r, q, _, _, _, e⟩ := (F.pregOf a).resolve_left (F.shut a o)
    exact .inr ⟨r, e, F.pregP B q g⟩
  · obtain ⟨P, _, _, ρ, q, _⟩ := (F.regOf a).resolve_left (F.shut a o)
    obtain ⟨_, co⟩ := q.sent.core'
    exact .inl ⟨ρ, q.entry, by rw [co.pr.entry]; exact F.regP (P := P) B q g⟩
  · cases nf
theorem apart {w} (a : .vk th i w ids l ∈ x.1.names) (a' : .vk th i w ids' l' ∈ x.1.names) (g : Gone (setL x L) (.vk th i w ids l))
    (o : look x.1.opened (.vk th i w ids l) = none) : Gone (setL x L) (.vk th i w ids' l') := by
  have I := F.inv.toInv0
  rcases w with _ | _ | _
  · obtain ⟨P, _, r, q, b, e1, e2, _⟩ := (F.pregOf a).resolve_left (F.shut a o)
    refine (F.pregOf a').elim F.gone fun ⟨Q, _, r', q', b', e1', e2', _⟩ => ?_
    obtain ⟨_, _, c1, d1⟩ := b.core; obtain ⟨_, _, c2, d2⟩ := b'.core
    have e := ((c2.same_rid I.sound c1 (by rw [d1, d2, (b.same F.inv b').1])).2.2 (e1'.trans e1.symm)).2
    refine ((F.preg q').resolve_left fun ⟨R, _, _, a1, _, _, _, _, a6, _⟩ => ?_).1
    obtain ⟨_, _, c3, _⟩ := a1.core
    exact (F.core' c3).2 (by rw [← a6, e2', e, ← e2]; exact F.pregP B q g)
  · obtain ⟨P, _, _, _, q, e1, e2⟩ := (F.regOf a).resolve_left (F.shut a o)
    refine (F.regOf a').elim F.gone fun ⟨Q, _, _, _, q', e1', e2'⟩ => F.regGone q' ?_
    obtain ⟨_, c1⟩ := q.sent.core'; obtain ⟨_, c2⟩ := q'.sent.core'
    exact ((c2.same_rid I.sound c1 (c2.same_th I.sound c1 (e1'.trans e1.symm)).1).2.2 (e2'.trans e2.symm)).2.trans (F.regP B q g)
  · obtain ⟨Q, sk, t, b1, _, b3, b4, _⟩ := (I.fvk _ _ _ _ a).resolve_left fun q => F.shut a o q.1
    refine (I.fvk _ _ _ _ a').elim (fun q => F.gone q.1) fun ⟨Q', _, t', d1, _, d3, d4, _⟩ => d4 ▸ sumGone d3 fun _ w => F.twoHot t' ?_ w
    refine (F.one t' t (d1.trans b1.symm)).trans (byContradiction fun n => ?_)
    obtain ⟨P, _, _, co, _, _, e⟩ := I.two_core t
    have co' := F.core co (by rw [e] at n; exact n)
    obtain ⟨j, j1, j2, j3⟩ := hon_mate co'.static.ok P.i
    have cold := (B.says co').cold j (S_others j1 j2) j3
    refine (tr_sealedAt (L := L) b3).not_gone (j := j) ?_ ?_ (b4 ▸ g) <;> rw [e]
    · exact S_others (P := P) (U := c.U) j1 j2
    · exact cold
end Fl

end E2E.AR
