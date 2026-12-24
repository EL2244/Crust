import Coordinator.LFormA
import Honest.SFirst
/-! The first call, the steps after the outputs, and the forms of texts. -/
namespace Threshold.Moulin.Out.L
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Lang Classical
open MM.Share (groups)
variable {o : Ops} {c : Lot} {B B' : Ledger} {P : SP} {x y : Bytes} {f : File}

/-- The reply to round 1 ends the process, or gives message 2 with its hashes. -/
theorem first_shape (h : Follows o c B P) (e : B.round = 1) : let r := call o c.U P .first y []
    r.1 = .quiet ∨ ∃ rid, r.2.1.rid = some rid ∧ r.2.1.i = P.i ∧ r.2.1.nonce = P.nonce ∧ r.2.1.ω = P.ω ∧ r.2.1.t.tr P.i = [] ∧
      r.2.1.seeds.length = c.seedNo P.i ∧ r.2.1.rk.length = c.R.places.length - 1 ∧
      r.1 = .msg (c.R.send (view (alone c.R P.i).C P.ω P.i ⟨fun _ => true, fetch o c.R P.i rid r.2.1.pk r.2.1.rk, P.share⟩) P.share P.i []) []
        (r.2.1.seeds.zipIdx.map (fun s => (o.ro (.key s.1 (.seedHash P.nonce P.i s.2))).take 192) ++
          r.2.1.rk.map fun z => (o.ro (.key z.2 (.rkHash rid (lo P.i z.1) (hi P.i z.1)))).take 192) := by
  obtain ⟨q, ok, kb, p, -, -, kp, me, -, np, ln⟩ := h.par
  have hr := h.round.2.2.1.1 e
  unfold call
  rw [if_neg (by rw [h.live.1]; nofun)]
  dsimp only
  rw [if_neg (by rw [hr]; nofun)]
  split
  · exact .inl rfl
  unfold Spec.first
  dsimp only
  split
  · exact .inl rfl
  generalize hJ : Join.mk _ _ _ = J
  obtain ⟨t, st, t1⟩ := Hon.join_step (c.U.par P.hd) P.ω J h.inv.me.1
  rw [← (h.inv.fresh hr).1] at st
  rw [st]
  subst hJ
  dsimp only
  rw [q]
  refine .inr ⟨_, rfl, rfl, rfl, rfl, t1.2.1, ?_, by rw [List.length_map, partners, if_pos (.inr p), ln], rfl⟩
  rw [List.length_map, Lot.seedNo]
  by_cases d : P.i ∈ c.R.D
  · rw [if_pos ⟨kp, d⟩, if_pos d, List.length_range, np]
  · rw [if_neg fun z => d z.2, if_neg d]; rfl
theorem fb_judge (a : At) (nm : Tn) (pre : Prop) (ok : Place → Bool) (e : Place → E2E.Vec) (len : Nat × Nat) (k : (Place → E2E.Vec) → Res)
    (kp : P.hd.kind = .batch) : let r := onOk P (a.judge [] nm pre ok e len) k
    r.1 = .quiet ∨ (∃ j ∈ a.G, j ≠ a.i ∧ r.1 = .complaint j) ∨ pre ∧ FitV a.f a.G e len ∧ r = k e := by
  unfold At.judge
  split
  · exact .inl rfl
  next u =>
  split
  · next j l z =>
    have m := List.mem_filter.1 (z ▸ List.mem_cons_self (a := j) (l := l))
    exact .inr (.inl ⟨j, m.1, (of_decide_eq_true m.2).1, if_pos kp⟩)
  split
  · next v => exact .inr (.inr ⟨Classical.not_not.1 u, v, rfl⟩)
  · exact .inl rfl
theorem Follows.group (h : Follows o c B P) (Q : SP) (e : Q.hd = P.hd) : (Q.at c.U).G = c.R.S ∧ (Q.at c.U).f = c.R.f ∧ Q.hd.K = 32 := by
  obtain ⟨q, -, -, -, -, n, kp, -⟩ := h.par
  have z : Q.hd.kind ≠ .reshare := by rw [e, kp]; decide
  exact ⟨(if_neg z).trans (by rw [e, q]), (if_neg z).trans (by rw [e, q]), by rw [e, h.task.1]; exact n⟩
/-- A step after the outputs: silence, a complaint, or message 20. -/
theorem post_shape (h : Follows o c B P) {cs : List Common} (hc : P.cs = some cs) (r2 : 2 ≤ B.round) : let r := call o c.U P .step y []
    r.1 = .quiet ∨ (B.round ≤ 20 ∧ ∃ j ∈ c.R.S, j ≠ P.i ∧ r.1 = .complaint j) ∨ B.round = 19 ∧ P.round = 19 ∧ ∃ g cs', (c.spread P.i).read y = some g ∧
      stepPlan c.U P = some (c.spread P.i) ∧ JPf.Received o c.U P g ∧
      let e := fun j => if j = P.i then syms c.R.f P.sent P.i else g.1.x.prv.sym j; let v := valV c.R.S e c.lens; let th := JPf.thOf o P g
      let Q := { P with cs := some cs', th := th, sent := v }
      FitV c.R.f c.R.S e c.lens ∧ r = emit o c.U Q ({ ent := v }, tagsFor o c.U Q th .loaded fun _ => v) := by
  intro r
  obtain ⟨q, ok, kb, p, k10, -, kp, me, -⟩ := h.par
  obtain ⟨eG, ef, eK⟩ := h.group P rfl
  have hr := (h.ids r2).1
  have rn := h.round.2.2.2 cs hc
  have r0 := h.round.1
  obtain ⟨_, z, mS, r19, -⟩ := (h.at r2).resolve_left fun z => by rw [hc] at z; cases z.1
  rcases call_step (o := o) (c := c) (y := y) h.live.1 with z | ⟨pl, g, a, b, z⟩
  · exact .inl (congrArg (·.1) z)
  have a' := a
  unfold stepPlan at a
  simp only [hr, hc, kp, q, k10] at a
  replace z : r = batch o c.U P cs g.1 g.2.1 g.2.2 := by rw [show r = _ from z]; unfold reply; simp only [hr, hc, kp]
  unfold batch at z
  dsimp only at z
  rw [q, k10] at z
  by_cases l19 : 10 + 9 ≤ cs.length
  · exact .inl (congrArg (·.1) (z.trans (if_pos l19)))
  replace z := z.trans (if_neg l19)
  by_cases rc : JPf.Received o c.U P g
  case neg => exact .inl (congrArg (·.1) (z.trans (if_pos rc)))
  replace z := z.trans (if_neg (not_not_intro rc))
  by_cases l17 : cs.length = 10 + 7
  · replace z := z.trans (if_pos l17)
    rw [if_pos l17] at a
    have ep : pl = c.spread P.i := by
      cases a
      rw [spreadPlan, eG, ef, eK, RO.listed, if_pos ⟨kp, by rw [q]; omega⟩, q]; rfl
    subst ep
    by_cases cl : Clean [] g.1.x.com
    case neg => exact .inl (congrArg (·.1) (z.trans (if_pos cl)))
    replace z := z.trans (if_neg (not_not_intro cl))
    rcases fb_judge (P.at c.U) .load _ _ _ _ _ kp with u | ⟨j, m, n, u⟩ | ⟨pre, fit, u⟩
    · exact .inl ((congrArg (·.1) z).trans u)
    · exact .inr (.inl ⟨by omega, j, eG ▸ m, n, (congrArg (·.1) z).trans u⟩)
    replace z := z.trans u
    have w := (JPf.Pk.task_eq p ok).2.2.2.2.2.2.2.2.2.2.1
    have ls := fa_ne (w.sublist (List.sublist_append_left ..)) mS
    have lw := ok.S_len
    have f1 := ok.f_pos
    obtain ⟨j, hj⟩ := List.exists_mem_of_length_pos (l := c.R.S.filter (· ≠ P.i)) (by omega)
    have l1 := ((JPf.read_some.2 g b).1.2.2.2.2.1 j).2.2.2.1
    have l2 := pre.2.2 j (eG ▸ (List.mem_filter.1 hj).1) (of_decide_eq_true (List.mem_filter.1 hj).2)
    rw [show (c.spread P.i).sym j = c.lens from if_pos hj] at l1
    rw [show ((groups (P.at c.U).f P.sent.p.length, groups (P.at c.U).f P.sent.q.length) : Nat × Nat) = c.lens from
      Prod.ext (l2.1.symm.trans l1.1) (l2.2.symm.trans l1.2), eG, ef] at fit
    rw [eG, ef, eK] at z
    exact .inr (.inr ⟨by omega, by omega, g, _, b, a', rc, fit, z⟩)
  · replace z := z.trans (if_neg l17)
    by_cases cl : Clean (P.at c.U).G g.1.x.com
    case neg => exact .inl (congrArg (·.1) (z.trans (if_pos cl)))
    replace z := z.trans (if_neg (not_not_intro cl))
    rcases fb_judge (P.at c.U) .loaded _ _ _ _ _ kp with u | ⟨j, m, n, u⟩ | ⟨-, -, u⟩
    · exact .inl ((congrArg (·.1) z).trans u)
    · exact .inr (.inl ⟨by omega, j, eG ▸ m, n, (congrArg (·.1) z).trans u⟩)
    · exact .inl (congrArg (·.1) (z.trans u))
theorem fb_short {a : RAns K} (h : a = .quiet ∨ ∃ j, a = .complaint j) : ¬ 1 < (outOf a).length := by
  rcases h with rfl | ⟨j, rfl⟩ <;> exact fun z => absurd z (Nat.not_lt.2 (by first | exact Nat.zero_le _ | exact Nat.le_refl _))
theorem passed_th (kp : P.hd.kind = .batch) (cs : List Common) (d : E2E.Vec) : (passed o c.U P cs d).2.1.th = P.th := by
  unfold Spec.passed; rw [kp]; rfl
theorem fb_bound {F : Ledger} {g : Got} (h : Follows o c B P) (m : P.i ∈ RO.listed c.U P.hd P.round) (k : JPf.Received o c.U P g)
    (a : F.ths B.round = P.th) (b : F.ths (B.round + 1) = JPf.thOf o P g) : Bound o c F P.i B.round g :=
  ⟨by rw [a, b]; rfl, by rw [← h.par.1, ← JPf.Fm.idx_listed m]; exact k.2.1⟩
/-- The reply that brought a message is bound to each record with the two hashes. -/
theorem reply_bound (h : Follows o c B P) (k : Keeps o c P f) (r2 : 2 ≤ B.round) {F : Ledger} (a : F.ths B.round = P.th) :
    let r := call o c.U P .step y []
    F.ths (B.round + 1) = r.2.1.th → 1 < (outOf r.1).length → B.round ≤ 19 ∧ ∃ g, Bound o c F P.i B.round g ∧
      let pl := if B.round ≤ 18 then runPlan c.R P.i (B.round - 2) c.R.places.length else c.spread P.i
      stepPlan c.U P = some pl ∧ pl.read y = some g := by
  intro r b l
  obtain ⟨q, -, -, -, k10, -, kp, me, -⟩ := h.par
  rcases h.at r2 with ⟨hc, r18, ln, rn, -⟩ | ⟨cs, hc, mS, r19, -⟩
  · rcases run_shape (y := y) h k r2 hc with z | ⟨j, -, z⟩ | ⟨g, t, z1, z2, z3, -, -, -, -, z⟩
    · exact absurd l (fb_short (.inl z))
    · exact absurd l (fb_short (.inr ⟨j, z⟩))
    refine ⟨by omega, g, fb_bound h (by rw [RO.listed, if_neg (by rw [q]; omega), q]; exact me) z3 a (b.trans ?_), ?_⟩
    · split at z
      · obtain ⟨_, _, _, z⟩ := z
        exact (congrArg (·.2.1.th) z).trans (passed_th (by exact kp) ..)
      · exact congrArg (·.2.1.th) z
    · rw [if_pos r18, show B.round - 2 = (P.t.tr P.i).length by omega]; exact ⟨z2, z1⟩
  · rcases post_shape (y := y) h hc r2 with z | ⟨-, j, -, -, z⟩ | ⟨e, e', g, _, z1, z2, z3, -, z⟩
    · exact absurd l (fb_short (.inl z))
    · exact absurd l (fb_short (.inr ⟨j, z⟩))
    refine ⟨by omega, g, fb_bound h (by rw [RO.listed, if_pos ⟨kp, by rw [q]; omega⟩, q]; exact mS) z3 a (b.trans (congrArg (·.2.1.th) z)), ?_⟩
    rw [if_neg (by omega)]; exact ⟨z2, z1⟩
end Threshold.Moulin.Out.L
