import Coordinator.GFit
import Coordinator.LFormC
/-! The step of a process on a reply that passes Form, Own and the tests. -/
namespace Threshold.Moulin.Out.G
open E2E hiding Head PartySlot
open E2E.RO Fields Spec Hon L Classical
variable {o : Ops} {x : Mixed} {n : Nat} {i j : Place} {t : Text}

theorem es_run {U : Setup} {P : SP} {rid th : Y} {J : Join} {y : RReply} {sum : Bytes} {rc : List Y} {u : E2E.Reply} {ω : Om} {R : Par}
    {tr : List E2E.Reply} (eR : U.par P.hd = R) (me : P.i = i) (et : P.t.tr i = tr) (kb : R.kind = .batch) (hj : P.t.join i = some J)
    (hd : P.t.dead i = false) (lt : tr.length < R.stop i) (rv : ∀ k, receive o U P y sum rc k = k { y.x.com with aux := [rc] } th)
    (ou : Word.outer y.x.com.word = true) (cl : Clean (((R.lst tr.length).map (·.snd)).getD []) y.x.com)
    (eω : Spec.newOm o P rid th tr.length y.x.com.word = ω)
    (eu : (⟨Spec.innerCom P tr.length { y.x.com with aux := [rc] } (Spec.innerWord o R P rid tr.length y.x.com.word),
      { y.x.prv with ok := Spec.runChecks o R P tr.length y }⟩ : E2E.Reply) = u)
    (fm : R.Form i tr.length u) (own : ∀ L, R.lst tr.length = some L → i ∈ L.snd → u.com.ents i = (R.send (view (alone R i).C ω i J) J.key i tr).ent)
    (ts : R.test (tr.map (·.com)) u.com) : let r := Spec.run o U P rid y sum rc; let m := R.send (view (alone R i).C ω i J) J.key i (tr ++ [u])
    (∃ j ∈ (alone R i).falseTags [] SR.J0 i tr u, r = (.complaint j, { P with t := { P.t with dead := E2E.upd P.t.dead i true } }, none)) ∨
    (tr.length + 1 = R.stop i ∧ R.keeps i ∧ ∃ s z d, r = passed o U { P with th := th, t := s, cs := some ((tr ++ [u]).map (·.com)), out := z }
      ((tr ++ [u]).map (·.com)) d) ∨
    (¬ (tr.length + 1 = R.stop i ∧ R.keeps i) ∧ (alone R i).falseTags [] SR.J0 i tr u = [] ∧ ∃ s : RunSt, s.join = P.t.join ∧ s.dead = P.t.dead ∧ s.tr i = tr ++ [u] ∧
      r = Spec.emit o U { P with th := th, ω := ω, t := s } ({ m with seeds := [] },
        mkTags o P th ((R.newTags J i (tr ++ [u]) m).map fun g : Tag => (g.nm, g.j, g.x)))
        (if m.seeds = [] then [] else (audOf R ((tr ++ [u]).map (·.com))).map fun c => P.seeds.getD c [])) := by
  intro r m
  subst eR me et
  have live : ¬ (P.t.dead P.i = true ∨ (U.par P.hd).stop P.i ≤ (P.t.tr P.i).length) := by rw [hd]; rintro (h | h); cases h; omega
  have st := SR.step_alone (R := U.par P.hd) ω P.t J u hj hd lt
  have cl' : Clean ((((U.par P.hd).lst (P.t.tr P.i).length).map (·.snd)).getD []) { y.x.com with aux := [rc] } := cl
  have tl : (P.t.tr P.i ++ [u]).length = (P.t.tr P.i).length + 1 := List.length_append
  unfold SR.verdict at st
  rw [if_neg (not_not_intro ⟨fm, own⟩)] at st
  unfold r Spec.run
  dsimp only
  rw [if_neg live, rv]
  dsimp only
  rw [if_neg (not_not_intro ⟨ou, cl'⟩), eω, eu]
  cases w : (alone (U.par P.hd) P.i).falseTags [] SR.J0 P.i (P.t.tr P.i) u with
  | cons j l =>
    rw [w] at st
    dsimp only at st
    rw [if_pos kb] at st
    rw [st]
    exact .inl ⟨j, List.mem_cons_self, rfl⟩
  | nil =>
    rw [w] at st
    dsimp only at st
    rw [if_pos ts] at st
    dsimp only at st
    unfold Par.emit at st
    simp only [SR.alone_stop, SR.alone_keeps, SR.alone_send, SR.alone_newTags, tl] at st
    by_cases k : (P.t.tr P.i).length + 1 = (U.par P.hd).stop P.i ∧ (U.par P.hd).keeps P.i
    · rw [if_pos k] at st
      rw [st]
      exact .inr (.inl ⟨k.1, k.2, _, _, _, rfl⟩)
    · rw [if_neg k] at st
      rw [st]
      refine .inr (.inr ⟨k, rfl, { P.t with tr := E2E.upd P.t.tr P.i (P.t.tr P.i ++ [u]), tags := (U.par P.hd).newTags J P.i (P.t.tr P.i ++ [u]) m ++ P.t.tags },
        rfl, rfl, if_pos rfl, ?_⟩)
      simp only [List.length_append, Nat.add_sub_cancel, List.take_left', E2E.upd, if_true, m]
/-- A message that leaves by emit. -/
theorem es_emit (g : Ctx o x) {Q : SP} (e : Q.hd = x.c.hd ∧ Q.i = i ∧ Q.round = n) (m : Inner) (keys : List Bytes) :
    let r := Spec.emit o x.c.U Q m keys; let G := x.mates (n + 1) i
    r.1 = sealed o r.2.1 r.2.1.th false G (if Hon.Goes x.c.R (n + 1) i then G else []) m keys ∧ r.2.1.sk = sumKey o r.2.1 r.2.1.th false G := by
  obtain ⟨q, -, -, k10, -⟩ := g.par
  have l : Spec.Leaves x.c.U Q ↔ Hon.Goes x.c.R (n + 1) i := by
    rw [g.goes, Spec.Leaves, e.1, e.2.1, e.2.2, q, k10, g.kind]
    exact ⟨fun z => z.elim (nomatch ·.1) fun z => ⟨by omega, z.2.2⟩, fun z => .inr ⟨rfl, by omega, z.2⟩⟩
  unfold Spec.emit sealed Spec.tagHashes sumKey Mixed.mates
  simp only [l, e.1, e.2.1, e.2.2, and_self]
theorem es_label (p : x.c.R.pk) {r : Nat} {nm snd rcv len} (e : x.c.R.lst r = some ⟨some nm, snd, rcv, len⟩) : nm = Mixed.label (r + 2) := by
  rw [Par.lst, if_pos p, Par.lstP] at e
  repeat' split at e
  all_goals cases e
  all_goals subst_vars; rfl
theorem es_tags (p : x.c.R.pk) {J : Join} (l : J.link = fun _ => true) (tr : List E2E.Reply) (m : Msg) :
    ((x.c.R.newTags J i tr m).map fun g : Tag => (g.nm, g.j, g.x)) =
      (runForm x.c.R tr.length i).to.map fun j => (Mixed.label (tr.length + 2), j, m.ent) := by
  unfold Par.newTags runForm
  dsimp only
  cases e : x.c.R.lst tr.length with
  | none => rfl
  | some L =>
    obtain ⟨nm, snd, rcv, len⟩ := L
    cases nm with
    | none => rfl
    | some nm =>
      rw [← es_label p e]
      by_cases a : i ∈ snd
      · simp only [a, if_true, l, and_true, List.map_map]; rfl
      · simp only [a, if_false]; rfl
/-- A false tag. -/
theorem es_false (p : x.c.R.pk) {P : SP} (me : P.i = i) {tr : List E2E.Reply} {y : RReply} {u : E2E.Reply}
    (ok : u.prv.ok = Spec.runChecks o x.c.R P tr.length y) (h : j ∈ (alone x.c.R i).falseTags [] SR.J0 i tr u) :
    x.c.Tags (tr.length + 2) j i ∧ y.tags j ≠ tag o P P.th (Mixed.label (tr.length + 2)) j i j (y.x.com.ents j) := by
  unfold Par.falseTags at h
  rw [SR.alone_lst] at h
  split at h
  · next nm snd rcv len e =>
    split at h
    · next b =>
      obtain ⟨a, rfl, rfl⟩ := fc_lst p e
      obtain ⟨m, k⟩ := List.mem_filter.1 h
      obtain ⟨ne, nv⟩ := of_decide_eq_true k
      refine ⟨⟨b, ne, .inl ⟨a, m⟩⟩, fun z => nv ((SR.alone_valid _ _ _ _ _ ne).2 ?_)⟩
      rw [ok]
      unfold Spec.runChecks
      rw [e]
      dsimp only
      rw [me, if_pos b]
      unfold Spec.checks
      rw [me, es_label p e]
      exact decide_eq_true ⟨m, ne, z⟩
    · cases h
  · cases h
theorem es_ok {R : Par} {P : SP} (me : P.i = i) {tr : List E2E.Reply} {y : RReply} {u : E2E.Reply}
    (ok : u.prv.ok = Spec.runChecks o R P tr.length y) (h : (alone R i).falseTags [] SR.J0 i tr u = []) :
    Spec.runChecks o R P tr.length y = okAt R tr.length i := by
  funext j
  unfold Par.falseTags at h
  rw [SR.alone_lst] at h
  unfold Spec.runChecks okAt at *
  generalize R.lst tr.length = L at *
  rcases L with _ | ⟨_ | nm, snd, rcv, len⟩
  · rfl
  · rfl
  dsimp only at *
  rw [me] at ok ⊢
  by_cases b : i ∈ rcv
  · rw [if_pos b] at ok h ⊢
    refine Bool.eq_iff_iff.2 ⟨fun z => ?_, fun z => Classical.byContradiction fun w => ?_⟩
    · have := of_decide_eq_true z
      exact decide_eq_true ⟨b, this.1, me ▸ this.2.1⟩
    · obtain ⟨-, m, ne⟩ := of_decide_eq_true z
      exact List.filter_eq_nil_iff.1 h j m (decide_eq_true ⟨ne, fun v => w (ok ▸ (SR.alone_valid _ _ _ _ _ ne).1 v)⟩)
  · rw [if_neg b]
    exact (decide_eq_false fun z => b z.1).symm
end Threshold.Moulin.Out.G
