import Model.TR.TwF
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM MM.Pg Fields Classical Skel E2E E2E.RO
open MM.Share (groups)
variable {K : Kem1} [Tb K] {c : Cx} {s : RWorld K} {x : SB K} {P Q : RProc K} {u u' : Msg} {ρ ρ' : Rec K}
attribute [local irreducible] keygen keygenShape form valV readLong

theorem echo_congr {a : At} {nm sent len} {r r' : Common} {p p' : Priv} (h1 : r.sum = r'.sum) (h2 : r.ents = r'.ents)
    (h3 : r.word = r'.word) (h4 : p = p') : a.echo [] nm sent len (· = .none) ⟨r, p⟩ = a.echo [] nm sent len (· = .none) ⟨r', p'⟩ := by
  unfold At.echo; dsimp only; rw [h1, h2, h3, h4]
theorem spread_congr {a : At} {nm sent} {r r' : Common} {p p' : Priv} (h1 : r.sum = r'.sum) (h3 : r.word = r'.word) (h4 : p = p') :
    a.spread [] nm sent ⟨r, p⟩ = a.spread [] nm sent ⟨r', p'⟩ := by
  unfold At.spread; dsimp only; rw [h1, h3, h4]
def Tw (c : Cx) (x : SB K) (P Q : RProc K) (u u' : Msg) (ρ ρ' : Rec K) : Prop :=
  Twin c.U x.1 P Q ∧ u = u' ∧ ρ.x = ρ'.x ∧ ρ.tl = ρ'.tl ∧ ρ.seed.map x.1.name = ρ'.seed.map x.1.name
theorem twPre {P' Q' : RProc K} {rid th y ω sd sd'} (t : Twin c.U x.1 P Q) (es : sd.map x.1.name = sd'.map x.1.name)
    (a : PreOut c s P rid th y ω sd P' u ρ) (b : PreOut c s Q rid th y ω sd' Q' u' ρ') : Tw c x P' Q' u u' ρ ρ' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, rfl⟩ := t.form
  have k : Kin c.U x.1 P _ := t.toKin
  rcases a with ⟨m, e, eP, rfl, rfl⟩ | ⟨o, cs, f, v, e, k1, hv, eP, rfl, rfl⟩ | ⟨o, cs, f, ky, e, k1, kh, _, eP, rfl, rfl⟩ <;>
    rcases b with ⟨m', e', eQ, rfl, rfl⟩ | ⟨o', cs', f', v', e', k2, hv', eQ, rfl, rfl⟩ | ⟨o', cs', f', ky', e', k2, kh', _, eQ, rfl, rfl⟩ <;>
    have q := e.symm.trans (show (stepOf c P ω y).1 = _ from e') <;> first | exact absurd k2 k1 | exact absurd k1 k2 | cases q
  · rw [eP, eQ]; exact ⟨⟨⟨k.pk, k.sv, k.rk⟩, rfl, t.seeds⟩, rfl, rfl, rfl, es⟩
  · have ev : v = v' := by
      by_cases o : P.hd.kind = .keygen
      · exact ((twIte.1 hv).1 o).2.trans ((twIte.1 hv').1 o).2.symm
      · exact ((twIte.1 hv).2 o).2.trans ((twIte.1 hv').2 o).2.symm
    subst ev
    rw [eP, eQ]; exact ⟨⟨⟨k.pk, k.sv, k.rk⟩, rfl, t.seeds⟩, rfl, rfl, rfl, es⟩
  · cases kh.symm.trans kh'
    rw [eP, eQ]; exact ⟨⟨⟨k.pk, k.sv, k.rk⟩, rfl, t.seeds⟩, rfl, rfl, rfl, rfl⟩
theorem twWent {P' Q' : RProc K} {rid th cs cm prv v nm} (t : Twin c.U x.1 P Q) (a : WentOn c P rid th cs cm prv v nm P' u ρ)
    (b : WentOn c Q rid th cs cm prv v nm Q' u' ρ') : Tw c x P' Q' u u' ρ ρ' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, rfl⟩ := t.form
  have k : Kin c.U x.1 P _ := t.toKin
  obtain ⟨eP, rfl, rfl⟩ := a; obtain ⟨eQ, rfl, rfl⟩ := b
  rw [eP, eQ]; exact ⟨⟨⟨k.pk, k.sv, k.rk⟩, rfl, t.seeds⟩, rfl, rfl, rfl, rfl⟩
theorem twPost {P' Q' : RProc K} {rid th cs} {y y' : RReply} {rc} (t : Twin c.U x.1 P Q) (h1 : y.x.com.sum = y'.x.com.sum)
    (h2 : y.x.com.ents = y'.x.com.ents) (h3 : y.x.com.word = y'.x.com.word)
    (h4 : ∀ ok, ({ y.x.prv with ok := ok } : Priv) = { y'.x.prv with ok := ok })
    (a : PostOut c s x P rid th cs y rc P' u ρ) (b : PostOut c s x Q rid th cs y' rc Q' u' ρ') : Tw c x P' Q' u u' ρ ρ' := by
  have ec : ∀ l w, ({ y.x.com with aux := l, word := w } : Common) = { y'.x.com with aux := l, word := w } := fun l w => by
    dsimp only; rw [h1, h2]
  have ec' : ∀ l, ({ y.x.com with aux := l } : Common) = { y'.x.com with aux := l } := fun l => by dsimp only; rw [h1, h2, h3]
  have t' := t
  obtain ⟨a1, a2, a3, a4, a5, a6, rfl⟩ := t'.form
  have eo : ∀ {th nm sent len ok ok' e e'}, EchoOk c x P th nm sent len y ok e →
      EchoOk c x { P with pk := a1, sv := a2, sk := a3, cts := a4, rk := a5, seeds := a6 } th nm sent len y' ok' e' → ok = ok' ∧ e = e' :=
    fun {_ _ _ _ ok _ _ _} p q => by
      have o := (funext p.1.1).trans (funext q.1.1).symm
      subst o
      exact ⟨rfl, Verdict.ok.inj (p.2.2.symm.trans ((echo_congr h1 h2 h3 (h4 ok)).trans q.2.2))⟩
  have so : ∀ {th nm sent ok ok' e e'}, SpreadOk c x P th nm sent y ok e →
      SpreadOk c x { P with pk := a1, sv := a2, sk := a3, cts := a4, rk := a5, seeds := a6 } th nm sent y' ok' e' → ok = ok' ∧ e = e' :=
    fun {_ _ _ ok _ _ _} p q => by
      have o := (funext p.1.1).trans (funext q.1.1).symm
      subst o
      exact ⟨rfl, Verdict.ok.inj (p.2.2.symm.trans ((spread_congr h1 h3 (h4 ok)).trans q.2.2))⟩
  rcases a with a | a | a | a | a <;> rcases b with b | b | b | b | b <;>
    first | exact absurd (a.1.symm.trans b.1) (by decide) | exact absurd (a.2.1.symm.trans b.2.1) (by decide) | skip
  · have w := a.2.2.2.2.2; rw [ec', h4] at w; exact twWent t w b.2.2.2.2.2
  · obtain ⟨_, _, ok, e, V, p, w1, w⟩ := a; obtain ⟨_, _, ok', e', V', q, w2, w'⟩ := b
    obtain ⟨rfl, rfl⟩ := eo p q
    rw [ec] at w1 w
    cases Word.tie.inj (congrArg Common.word (w1.eq w2 rfl))
    rw [h4] at w; exact twWent t w w'
  · obtain ⟨_, _, ok, e, p, w⟩ := a; obtain ⟨_, _, ok', e', q, w'⟩ := b
    obtain ⟨rfl, rfl⟩ := so p q
    rw [ec', h4] at w; exact twWent t w w'
  · obtain ⟨_, _, ok, e, p, w⟩ := a; obtain ⟨_, _, ok', e', q, w'⟩ := b
    obtain ⟨rfl, rfl⟩ := so p q
    rw [ec', h4] at w; exact twWent t w w'
  · obtain ⟨_, _, ok, e, p, _, eP, rfl, rfl⟩ := a; obtain ⟨_, _, ok', e', q, _, eQ, rfl, rfl⟩ := b
    obtain ⟨rfl, rfl⟩ := eo p q
    have k : Kin c.U x.1 P _ := t.toKin
    rw [show bare y.x.com = bare y'.x.com from ec' []] at eP
    rw [eP, eQ]; exact ⟨⟨⟨k.pk, k.sv, k.rk⟩, rfl, t.seeds⟩, rfl, rfl, rfl, rfl⟩
theorem twTwo (so : Sound x) (h : Core c s x P u ρ) (B : Old P → OneD c s x) (h' : Core c s x Q u' ρ') (ei : P.i = Q.i) (et : P.th = Q.th)
    (hr : P.round = 2) : Tw c x P Q u u' ρ ρ' := by
  obtain ⟨P0, ns, cts, kn, st, id, ku, sd, fe, hm, eP, e1⟩ := h.inv2 hr
  obtain ⟨Q0, ns', cts', kn', st', id', ku', sd', fe', hm', eQ, e2⟩ := h'.inv2 ((twSame so h h' et).2.2.2.1 ▸ hr)
  have i0 : P0.i = Q0.i := by rw [eP, eQ] at ei; exact ei
  rw [← et] at ku' sd'
  obtain ⟨f0, f1, f2, f3, f4, f5, ⟨f6, f7⟩, f8, f9, f10⟩ := twFirst so (fun o => B (by rw [eP]; exact o)) st st' ku ku' i0
  have k : Kin c.U x.1 P Q := ⟨by rw [eP]; exact f9, by rw [eP, eQ]; exact f8, f10⟩
  have nc := k.ncalls
  rw [show P.hd = P0.hd by rw [eP], show P.i = P0.i by rw [eP]] at nc
  rw [← f2, ← i0, ← f0] at fe'
  cases fe.fn nc fe'
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, ⟨i9, i13, i14⟩, i10, i11, i12⟩ := id
  obtain ⟨j1, j2, j3, j4, j5, j6, j7, j8, ⟨j9, j13, j14⟩, j10, j11, j12⟩ := id'
  have m := hm'
  rw [← f2, ← i0, ← f6, j2, j3, ← i2, ← i3, hm] at m
  refine ⟨⟨k, ?_, sd.fn sd' f2 i0 f8⟩, RunOut.msg.inj m, by rw [e1, e2], by rw [e1, e2], by rw [e1, e2]⟩
  rw [eQ]; conv => rhs; rw [eP]
  rw [← f0, ← f1, ← et]
  cases P0; cases Q0
  dsimp only at *
  subst_vars; rfl
theorem twTwin0 (so : Sound x) : ∀ (n : Nat) {P Q : RProc K} {u u' ρ ρ'}, Core c s x P u ρ → (Old P → OneD c s x) → Core c s x Q u' ρ' →
    P.i = Q.i → P.th = Q.th → P.round ≤ n → Tw c x P Q u u' ρ ρ'
  | 0, _, _, _, _, _, _, h, _, _, _, _, l => by have := h.pr.round; omega
  | n + 1, P, Q, u, u', ρ, ρ', h, B, h', ei, et, l => by
    by_cases e : P.round = 2
    · exact twTwo so h B h' ei et e
    have sm := twSame so h h' et
    have r3 : 3 ≤ P.round := by have := h.pr.round; omega
    obtain ⟨P1, _, _, _, _, _, c1, g1, _, a2, a3, _, _, _, _, _, _, a4, _⟩ := twBefore h r3
    obtain ⟨Q1, _, _, _, _, _, d1, g2, _, b2, _⟩ := twBefore h' (sm.2.2.2.1 ▸ r3)
    obtain ⟨P0, m0, ρ0, y, sum, rc, c0, r0, g, a⟩ := h.inv r3
    obtain ⟨Q0, m1, ρ1, y', sum', rc', d0, r1, g', b⟩ := h'.inv (sm.2.2.2.1 ▸ r3)
    rw [← et] at g' b; rw [← sm.1] at b
    have fx : ∀ {P P0 : RProc K} {u ρ rid th y rc sum}, ((∃ wd ok sd ω, Took c x P0 rid y sum rc th wd ok sd ω ∧
        PreOut c s P0 rid th (inner P0 y rc wd ok) ω sd P u ρ) ∨ ∃ cs, P0.cs = some cs ∧ PostOut c s x P0 rid th cs y rc P u ρ) →
        P.i = P0.i ∧ P.hd = P0.hd ∧ P.round = P0.round + 1 := fun a => by
      rcases a with ⟨_, _, _, _, _, ⟨_, _, e, _⟩ | ⟨_, _, _, _, _, _, _, e, _⟩ | ⟨_, _, _, _, _, _, _, _, e, _⟩⟩ |
        ⟨_, _, ⟨_, _, _, _, _, e, _⟩ | ⟨_, _, _, _, _, _, _, e, _⟩ | ⟨_, _, _, _, _, e, _⟩ | ⟨_, _, _, _, _, e, _⟩ | ⟨_, _, _, _, _, _, e, _⟩⟩ <;>
        rw [e] <;> exact ⟨rfl, rfl, rfl⟩
    obtain ⟨p1, p2, p3⟩ := fx a; obtain ⟨q1, q2, q3⟩ := fx b
    have t := (twTwin0 so n c0 (fun o => B (by unfold Old at o ⊢; rw [p1, p2]; exact o)) d0 (p1.symm.trans (ei.trans q1))
      (g.prev so g') (by omega)).1
    obtain ⟨rfl, h1, h2, h3⟩ := g.com so g'
    have h4 := g.same so g' t.eqs.1 t.eqs.2.1 t.more.1
    rcases a with ⟨wd, ok, sd, ω, tk, a⟩ | ⟨cs, hc, a⟩ <;> rcases b with ⟨wd', ok', sd', ω', tk', b⟩ | ⟨cs', hc', b⟩
    · have t' := t
      obtain ⟨a1, a2, a3, a4, a5, a6, rfl⟩ := t'.form
      have eo : ok = ok' := tk.tags.ok.trans tk'.tags.ok.symm
      subst eo
      have ew : (inner P0 y rc wd ok).com = (inner P0 y' rc wd' ok).com := tk.word.2.eq tk'.word.2 (by
        have w1 := tk.word.1; have w2 := tk'.word.1
        show Common.mk y.x.com.sum y.x.com.ents (outer (inner P0 y rc wd ok).com).word _ =
          Common.mk y'.x.com.sum y'.x.com.ents (outer (inner P0 y' rc wd' ok).com).word _
        rw [w1, h1, h2, h3]; exact congrArg (fun w => Common.mk _ _ w _) w2.symm)
      have ei' : inner P0 y rc wd ok = inner P0 y' rc wd' ok := by
        show Reply.mk (inner P0 y rc wd ok).com _ = Reply.mk (inner P0 y' rc wd' ok).com _
        rw [ew, h4]
      have dr := tk'.drawn; rw [← h3] at dr
      obtain ⟨rfl, es⟩ := tk.drawn.fn dr rfl rfl rfl t.sv t.seeds
      rw [ei'] at a; exact twPre t es a b
    · rw [t.more.2.1, tk.pre] at hc'; cases hc'
    · have := tk'.pre; rw [t.more.2.1, hc] at this; cases this
    · rw [t.more.2.1, hc] at hc'; cases hc'; exact twPost t h1 h2 h3 h4 a b

end E2E.TR
