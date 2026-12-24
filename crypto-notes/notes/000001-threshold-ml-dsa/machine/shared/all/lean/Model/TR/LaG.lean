import Model.TR.LaF
import Model.TR.RpNeed
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
open MM.Share (groups)
set_option linter.unusedVariables false
attribute [local irreducible] valV readLong
variable {K : Kem1} [Tb K] {c : Cx} {x : SB K} {z : RW K} {σ : Sh K} {s : RWorld K} {P Q : RProc K} {m : Inner} {ρ ρ' : Rec K} {u : Msg}
  {y : RReply} {sum : Bytes} {rc : List Y} {th : Y}

def lastP (P : RProc K) (th : Y) (t : RunSt) (cs : List Common) (o : Sec) : RProc K := { P with th := th, t := t, cs := some cs, out := o }
theorem la_write (hE : StEmit K) {h : Nat} {t : RunSt} {o : Sec} {r : Reply} {k : Key} {dv : Vec} (H : RInv c s x σ z)
    (hP : s.procs[h]? = some P) (R : AtRest c s x σ P u ρ) (G : Got c x P y sum rc th) (hr : P.round = lastRound (c.U.par P.hd))
    (nb : P.hd.kind ≠ .batch) (kp : (c.U.par P.hd).keeps P.i) (la : Last c s x σ ρ.rid P.hd (bare y.x.com))
    (ek : k = keyLast c P (bare y.x.com)) (es : stored P.hd.kind o dv = shareLast c P)
    (ed : dv = ((csOf P ++ [bare y.x.com]).getD (if P.hd.kind = .keygen then 22 else 2) .nil).sum)
    (co : ∀ s₁ x₁, Ext s s₁ → Grow x x₁ → diskOf P th k o dv ∈ s₁.disk P.p →
      Core c s₁ x₁ (next { P with t := t, out := o, key := some k } (csOf P ++ [bare y.x.com]) th .nil 0) {}
        { P := eraseP (next { P with t := t, out := o, key := some k } (csOf P ++ [bare y.x.com]) th .nil 0), rid := ρ.rid
          tl := toG c.U P .stored })
    (id : ∀ Q m ρ' A ω, LPartySlot c s x σ z P u ρ.rid Q m ρ' A → (ρ'.rid, Q.i) ∉ σ.fin → z.w.1.disk A.p = none → ∃ o' L',
      stored Q.hd.kind (o' (σ.num ρ'.rid) Q.i) dv = shareLast c Q ∧ (∀ a j, (a, j) ≠ (σ.num ρ'.rid, Q.i) → o' a j = z.w.2.1.out a j) ∧
      (Q.cs ≠ none → o' (σ.num ρ'.rid) Q.i = Q.out) ∧ Stp z.w.2.2.2 L' (σ.num ρ'.rid) Q.i ∧
      Steps c (.pure ω) z.w.1 z.w.2 (.reply (σ.proc ρ'.rid Q.i) r) (.out (.msg {}))
        (wroteW c z.w.1 (σ.proc ρ'.rid Q.i) (σ.num ρ'.rid) (fun _ => σ.num ρ'.rid) A (csOf Q ++ [bare y.x.com]) (keyLast c Q (bare y.x.com)))
        (wroteV { z.w.2.1 with out := o' } (σ.num ρ'.rid) A dv, z.w.2.2.1, L')) :
    Tri c (Lost c.U) (rwrite c.U s h (lastP P th t (csOf P ++ [bare y.x.com]) o) ρ.rid k dv)
      (sWrite c.cd c.U c.cap c.nk c.cm σ h (eraseP (lastP P th t (csOf P ++ [bare y.x.com]) o)) ρ.rid (csOf P ++ [bare y.x.com]) k r)
      x z (Rel c) := by
  have I := H.inv; have six := la_six (c.U.par P.hd)
  obtain ⟨Q, m, ρ', A, S⟩ := la_partySlot I R.core G hr
  have nw : diskOf P th k o dv ∈ (wroteS s P (diskOf P th k o dv)).disk P.p := la_mem_upd.2 (.inl ⟨rfl, rfl⟩)
  have W : Writes c s x σ P u ρ y th (diskOf P th k o dv) _ _ := ⟨R.core, R.anc, ⟨_, _, G⟩, hr, nb, kp, la, ⟨dv, by rw [ek]; rfl, es, ed⟩,
    co _ x (wroteS_ext _) (.refl x) nw, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have ei : Q.i = P.i := by rw [S.twin.rest]
  unfold rwrite sWrite
  refine Tri.bindR (la_once (fun b v => b = { σ with fin := b.fin } ∧ RInv c (wroteS s P (diskOf P th k o dv)) x
    (wroteσ c b P ρ.rid th (csOf P ++ [bare y.x.com]) (diskOf P th k o dv)) v) (fun a => ⟨rfl, la_again H W S (by rw [S.rid, ei]; exact a)⟩)
    fun nf ω => ?_) ?_
  · have nf : (ρ'.rid, Q.i) ∉ σ.fin := by rw [S.rid, ei]; exact nf
    obtain ⟨_, cq⟩ := S.top.1.core
    have T := S.twin.rest
    obtain ⟨o', L', o1, o2, o3, St, st⟩ := id Q m ρ' A ω S nf (S.cur.alike.1 ▸ la_empty I.toInv0 cq
      (la_notOld cq.static (by rw [T] at kp; exact kp) (by rw [T] at nb; exact nb)) nf)
    have := la_first H W S nf o1 o2 o3 St
    rw [S.rid, ei] at this st
    exact ⟨_, _, _, ⟨rfl, this⟩, st⟩
  · rintro b v ⟨eb, H₁⟩
    have R₁ : AtRest c (wroteS s P (diskOf P th k o dv)) x (wroteσ c b P ρ.rid th (csOf P ++ [bare y.x.com]) (diskOf P th k o dv)) P u ρ :=
      ⟨R.core.grow (wroteS_ext _) (.refl x), by rw [eb]; exact R.anc, R.sent.imp_right fun ⟨m, hs, a1, a2, a3⟩ =>
        ⟨m, hs, a1.grow (wroteS_ext _) (.refl x), a2, by rw [eb]; exact a3⟩⟩
    have := rpEmit (P' := { lastP P th t (csOf P ++ [bare y.x.com]) o with sent := .nil, key := some k }) (u := {}) (ph := {})
      (ρ := { P := eraseP { lastP P th t (csOf P ++ [bare y.x.com]) o with sent := .nil, key := some k }, rid := ρ.rid
              tl := toG c.U P .stored }) hE H₁ hP R₁ (rpCounts H₁ _ _) (rpSame P) ⟨rfl, rfl⟩ rfl (.inl (show 2 ≤ P.round by omega)) 1
      ⟨fun q => by have : P.round = 2 := q; omega, nofun⟩ (fun x₁ g => co _ x₁ (wroteS_ext _) g nw)
      fun tg q => shape_ent (v := .nil) (v' := .nil) rfl rfl q
    rw [← H₁.shadow] at this
    rw [tagsFor_eq c.U _ _ .stored .nil (fun _ => .nil) fun _ => rfl]
    exact this

theorem writeK' (K : Kem1) [Tb K] (hE : StEmit K) : StWriteK K := fun c s x σ z h P u ρ cs y sum rc th ok e H hP R hk hc l G E kt => by
  have I := H.inv; have co := R.core; have sy := I.toInv0.says co
  have r27 : P.round = 27 := by rw [sy.round, csOf_some hc, l]
  have hr : P.round = lastRound (c.U.par P.hd) := r27.trans (last_kg hk).symm
  have nr : P.hd.kind ≠ .reshare := by rw [hk]; decide
  obtain ⟨li, cl, tg⟩ := la_lists I co G hr nr (sy.ent (by rw [hc]; simp) (.inl (by rw [csOf_some hc, l]; decide))) (.inl rfl) E
  obtain ⟨a1, a2, _, _, _, ee, _⟩ := E.says
  have ef : (P.at c.U).f = (c.U.par P.hd).f := if_neg nr
  have ek : keyOf c P cs e = keyLast c P (bare y.x.com) := by unfold keyLast; rw [if_pos hk, csOf_some hc, ee]; rfl
  have es : stored P.hd.kind P.out (cs.getD 22 .nil).sum = shareLast c P := by unfold shareLast; rw [if_pos hk, if_pos hk, csOf_some hc]
  have := la_write hE (t := P.t) (o := P.out) (r := ⟨bare y.x.com, { y.x.prv with ok := ok }⟩) H hP R G hr (by rw [hk]; decide) (keeps_kg hk _)
    ⟨a1, a2, rfl, by rw [if_neg (by rw [hk]; decide)]; exact fun j hj => cl j fun q => hj (List.mem_append_left _ q), by rw [hk]; rw [r27, ef] at li; exact li⟩ ek es (by rw [if_pos hk, csOf_some hc, la_getD (by omega)])
    (fun s₁ x₁ ex g q => by
      rw [csOf_some hc]
      exact Core.storedK (co.grow ex g) hk hc l (G.grow co.pk_lt g) (E.grow co.pk_lt g) q _ rfl) fun Q m ρ' A ω S nf em => ?_
  · rwa [csOf_some hc] at this
  obtain ⟨b1, b2, b3, b4, b5, b6, rfl⟩ : ∃ b1 b2 b3 b4 b5 b6, P = { Q with pk := b1, sv := b2, sk := b3, cts := b4, rk := b5, seeds := b6 } :=
    ⟨_, _, _, _, _, _, S.twin.rest⟩
  obtain ⟨_, cq⟩ := S.top.1.core
  have C := S.cur
  obtain ⟨l1, l2, l3, _⟩ := C.live nf
  have ec : Q.cs = some cs := hc
  have eo := C.out (by rw [ec]; simp)
  refine ⟨z.w.2.1.out, z.w.2.2.2, by rw [eo]; exact es, fun _ _ _ => rfl, fun _ => eo, .refl .., ?_⟩
  rw [csOf_some ec]
  refine steps_writeK (e := e) (x := ⟨bare y.x.com, { y.x.prv with ok := ok }⟩) ⟨S.here, l1, C.alike.2.2.2.2.2.1, l2.trans ec⟩
    (by rw [C.alike.2.1]; exact hk) l (la_at I.toInv0 cq C.alike _ _).symm ?_ kt ek.symm em
  rw [l3 (by rw [ec]; simp)]
  exact la_echo E fun j a b d => by have := tg j a b d; rwa [csOf_some hc, ← S.rid] at this

theorem writeR' (K : Kem1) [Tb K] (hE : StEmit K) : StWriteR K := fun c s x σ z h P u ρ y sum rc th wd ok sd ω o cs fst k H hP R hk kh T st => by
  have I := H.inv; have co := R.core; have sy := I.toInv0.says co; have G := T.got
  obtain ⟨rfl, l4, ni, ec, rfl, J, hJ, vd, ho⟩ := la_passR hk T st
  have lc : (csOf P).length = 4 := by rw [csOf_none T.pre, List.length_map, l4]
  have r6 : P.round = 6 := by rw [sy.round, lc]
  have hr : P.round = lastRound (c.U.par P.hd) := r6.trans (last_rs hk).symm
  have nk : ¬ P.hd.kind = .keygen := by rw [hk]; decide
  have kr : (c.U.par P.hd).kind = .reshare := hk
  have np : ¬ (c.U.par P.hd).pk := fun p => by have := p.1; rw [kr] at this; cases this
  have el : (c.U.par P.hd).lst 4 = some ⟨some .rows, (c.U.par P.hd).places, (c.U.par P.hd).N, fun _ => (16, 32)⟩ := by
    unfold Par.lst; rw [if_neg np, if_neg (by decide), if_pos kr, if_neg (by decide), if_pos rfl]
  have iN : P.i ∈ (c.U.par P.hd).N := (List.mem_append.1 sy.static.place).resolve_left ni
  obtain ⟨fm, own, _, ts, _⟩ := verdict_ok vd
  unfold Par.Form at fm; rw [if_neg np] at fm
  have ck : Checked x.1 P P.th .rows (c.U.par P.hd).places y.x.com.ents ok := by
    have := T.tags; unfold RunChecked at this; rw [l4, el] at this; dsimp only at this; rwa [if_pos iN] at this
  obtain ⟨J₁, j1, _, j3, _, j5⟩ := sy.join
  rw [hJ] at j1; cases j1
  have snd := fun j (hj : j ∈ (c.U.par P.hd).places) ne hc => la_sender I co G (by omega) ck hj ne (av_others.2 ⟨hj, ne⟩) hc
  have ent : ∀ j ∈ (c.U.par P.hd).places, (c.U.par P.hd).C j = false → Ent c s x σ ρ.rid 6 j (y.x.com.ents j) := fun j hj hc => by
    by_cases q : j = P.i
    · obtain ⟨sl, ho⟩ := G.opened (by omega)
      obtain ⟨Q, m, ρ', oq, Tw, e1, _, e3⟩ := la_twin I co sl ho
      refine ⟨Q, m, ρ', oq, e1, by rw [q, Tw.rest], by rw [← r6, Tw.rest], ?_⟩
      rw [q, e3, (j5 T.pre).1, ← j3]; exact own _ (l4 ▸ el) sy.static.place
    · obtain ⟨Q, m', ρ', oq, b1, _, b3, b4, _, _, _, b8⟩ := snd j hj q hc
      exact ⟨Q, m', ρ', oq, b1, b3, b4.trans r6, b8⟩
  have ln : ∀ j ∈ (c.U.par P.hd).places, (y.x.com.ents j).Len (16, 32) := fm.2.2.1 _ (l4 ▸ el)
  unfold Par.test at ts; rw [if_pos kr] at ts
  have ft := ts.2 (by rw [List.length_map, l4])
  have la : Last c s x σ ρ.rid P.hd (bare y.x.com) := by
    have f1 := fm.1; have f2 := fm.2.1; have cl := T.form.2
    rw [l4, ec] at f1 f2; rw [l4, el] at cl
    refine ⟨la_nil (by unfold Par.sumLen at f1; rwa [if_pos kr, if_neg (by decide)] at f1), ?_, rfl, by rw [if_neg (by rw [hk]; decide)]; exact cl, ?_⟩
    · revert f2; cases (bare y.x.com).word <;> intro f2
      · rfl
      all_goals first | exact f2.elim | (have := f2.1; rw [kr] at this; cases this)
    · rw [hk]
      exact ⟨⟨fun j hj => ent j (List.mem_append_left _ (tw_mem_hon.1 hj).1) (tw_mem_hon.1 hj).2, fun j hj => ln j (List.mem_append_left _ hj),
        ft.1, ft.2.1⟩, fun j hj => ent j (List.mem_append_right _ (tw_mem_hon.1 hj).1) (tw_mem_hon.1 hj).2,
        fun j hj => ln j (List.mem_append_right _ hj), ft.2.2.1, ft.2.2.2.1⟩
  have ek : k = keyLast c P (bare y.x.com) := by unfold keyLast; rw [if_neg nk, kh]; rfl
  have es : stored P.hd.kind o ((csOf P ++ [bare y.x.com]).getD 2 .nil).sum = shareLast c P := by
    unfold shareLast; rw [if_neg nk, if_neg nk, hJ, la_getD (by omega), (ho V0).2]
  refine la_write hE (r := inner P y rc wd ok) H hP R G hr (by rw [hk]; decide) ((keeps_rs kr _).2 ni) la ek es (by rw [if_neg nk])
    (fun s₁ x₁ ex g q => Core.storedR (co.grow ex g) (T.grow co.pk_lt co.static.sv_lt co.seeds_lt g) st hk kh q _ rfl)
    fun Q m ρ' A ω S nf em => ?_
  generalize inner P y rc wd ok = r at *
  obtain ⟨b1, b2, b3, b4, b5, b6, rfl⟩ : ∃ b1 b2 b3 b4 b5 b6, P = { Q with pk := b1, sv := b2, sk := b3, cts := b4, rk := b5, seeds := b6 } :=
    ⟨_, _, _, _, _, _, S.twin.rest⟩
  obtain ⟨_, cq⟩ := S.top.1.core
  have C := S.cur; have St := cq.static
  have hc : Q.cs = none := T.pre
  obtain ⟨l1, l2, _⟩ := C.live nf
  obtain ⟨ω₀, p, t, J₁, J', g1, g2, g3, g4, g5, g6, g7, g8⟩ := C.eng
  have hJ : Q.t.join Q.i = some J := hJ
  rw [hJ] at g2; cases g2
  obtain ⟨t1, t2, t3⟩ := g8 hc nf
  have l4 : (Q.t.tr Q.i).length = 4 := l4
  have mg : ∀ y, p.s y = true → ∀ n, (p.merge ω₀ ω).1 (y.1, y.2.1, y.2.2.1, y.2.2.2, n) = ω₀.1 (y.1, y.2.1, y.2.2.1, y.2.2.2, n) ∧
      (p.merge ω₀ ω).2.1 (y.1, y.2.1, y.2.2.1, y.2.2.2, n) = ω₀.2.1 (y.1, y.2.1, y.2.2.1, y.2.2.2, n) := fun y q n => ⟨if_pos q, if_pos q⟩
  have sv : SEq (c.U.par Q.hd) Q.i (view (alone (c.U.par Q.hd) Q.i).C Q.ω Q.i J).s (view (c.U.par Q.hd).C (p.merge ω₀ ω) Q.i J').s := by
    rw [la_view_s g4 g6 mg]
    exact fun l u v q => ⟨((view_alone Q.ω J) l u v q).1.trans (g7 l u v q).1, ((view_alone Q.ω J) l u v q).2.trans (g7 l u v q).2⟩
  have sr : (c.U.par Q.hd).step (p.merge ω₀ ω) t (.reply Q.i r) = (c.U.par Q.hd).emit (p.merge ω₀ ω) t J' Q.i (Q.t.tr Q.i ++ [r]) := by
    rw [← t2]
    refine step_run _ t J' r _ g3 t1 (by rw [t2, l4, tw_stop_reshare kr, if_neg ni]; decide) (by
      rw [t2, g5, show Q.share = J.key from j3.symm, ← send_congr St.ok St.place sv J.key _ fun kb => absurd (kr.symm.trans kb) (by decide)]
      exact vd) fun nm sn rcv len el' hi j hj ne _ hC => ⟨by rw [g4], ?_⟩
    rw [t2, l4, show (c.U.par Q.hd).lst 4 = _ from el] at el'; cases el'
    obtain ⟨V, m', ρV, oV, v1, v2, v3, v4, v5, _, v7, v8⟩ := snd j hj ne hC
    obtain ⟨_, cV⟩ := oV.core
    have nx : ρV.x ≠ none := by
      rcases cV.shape with q | q | q
      · omega
      · exact q.2.2.1
      · have := q.1; rw [v2] at this; omega
    obtain ⟨_, _, _, _, u1, u2⟩ := (I.logged V m' ρV oV _ v7).2 nx (by rw [v1, ← S.rid]; exact S.nb)
    rw [v1, ← S.rid, g1] at u1; cases u1
    rw [v3, v5, csOf_none T.pre] at u2
    rw [t2, ec, show (bare y.x.com).ents j = _ from v8]; exact u2
  have ep : (c.U.par Q.hd).emit (p.merge ω₀ ω) t J' Q.i (Q.t.tr Q.i ++ [r]) = (.pass o (csOf Q ++ [bare y.x.com]) ((c.U.par Q.hd).conv
      (view (c.U.par Q.hd).C (p.merge ω₀ ω) Q.i J') Q.i o), { t with tr := upd t.tr Q.i (Q.t.tr Q.i ++ [r]) }) := by
    unfold Par.emit; dsimp only
    rw [if_pos ⟨by rw [tw_stop_reshare kr, if_neg ni]; simp [l4], (keeps_rs kr _).2 ni⟩, (ho _).1, ← out_congr St.ok (fun k => by rw [kr] at k; cases k) sv, ← (ho V0).2,
      List.map_append, List.map_singleton, ec, csOf_none hc]
  have ai := C.alike.2.2.1
  have pn : p.need (c.U.par Q.hd) t (.reply Q.i r) = p := by
    unfold Pin.need; obtain ⟨ps, pb⟩ := p; dsimp only; congr 1
    · funext y
      by_cases b : ∃ J, t.join Q.i = some J ∧ Reads Q.i (keysOf Q.i J) y
      · obtain ⟨J₂, b1, b2⟩ := b; rw [g3] at b1; cases b1; rw [av_keys_true g4] at b2; rw [show ps y = true from g6 y b2]; rfl
      · rw [decide_eq_false b, Bool.or_false]
    · funext j; rw [decide_eq_false fun q => q.2.elim (fun a => by rw [kr] at a; cases a) (by rw [t2, l4]; decide), Bool.or_false]
  refine ⟨upd2 z.w.2.1.out (σ.num ρ'.rid) Q.i o, z.w.2.2.2.set (σ.num ρ'.rid) (some (c.U.par Q.hd, p.merge ω₀ ω, p,
    { t with tr := upd t.tr Q.i (Q.t.tr Q.i ++ [r]) })), by rw [av_upd2_self]; exact es, fun a j q => av_upd2_ne _ _ q, fun q => absurd hc q,
    ⟨List.length_set, fun a q => List.getElem?_set_ne (Ne.symm q), fun R' ω' p' t' q => ?_⟩, ?_⟩
  · rw [g1] at q; cases q
    exact ⟨_, _, la_get_set g1, rfl, rfl, mg, fun j q u => if_pos q, fun j ne => ⟨rfl, av_upd_ne _ _ ne⟩⟩
  · have := steps_passR (c := c) (v := z.w.2.1) (τ := z.w.2.2.1) (ω := ω) (x := r) (k := k) ⟨S.here, l1, C.alike.2.2.2.2.2.1, l2.trans hc⟩ g1
      (by rw [ai, sr, ep]) (by rw [C.alike.2.1]; exact hk) (C.alike.2.2.2.1.trans kh) em
    unfold after1 at this
    rw [ai, pn, sr, ep, ek] at this; exact this

end E2E.TR
