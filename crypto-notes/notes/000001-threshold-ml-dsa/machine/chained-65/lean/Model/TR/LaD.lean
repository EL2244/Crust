import Model.TR.LaC
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
open MM.Share (groups)
set_option linter.unusedVariables false
attribute [local irreducible] valV readLong
variable {K : Kem1} [Tb K] {c : Cx} {x : SB K} {z : RW K} {σ : Sh K} {s : RWorld K} {P Q : RProc K} {m : Inner} {ρ ρ' : Rec K} {u : Msg}
  {y : RReply} {sum : Bytes} {rc : List Y} {th : Y}

theorem la_get_set {α : Type} {l : List α} {h : Nat} {a b : α} (e : l[h]? = some a) : (l.set h b)[h]? = some b := by
  rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1]
theorem la_two_hd (I : Inv0 c none s x σ z) (co : Core c s x P u ρ) {T : RProc K} (h : Two σ T ρ.rid) : T.hd = P.hd ∧ T.name = P.name := by
  obtain ⟨P₀, _, ρ₀, c₀, _, e, eq⟩ := I.two_core h
  have := c₀.same_rid I.sound co e
  rw [eq]; exact ⟨this.1, this.2.1⟩
theorem la_no_lau (I : Inv0 c none s x σ z) (co : Core c s x P u ρ) (nb : P.hd.kind ≠ .batch) : ∀ κ ∈ σ.lau, κ.1 ≠ ρ.rid := fun κ a q =>
  let ⟨_, t1, t2, _⟩ := I.lau.2.2 κ a; nb ((la_two_hd I co (q ▸ t1)).1 ▸ t2)
theorem la_inG (st : Static c s x P) (k : (c.U.par P.hd).keeps P.i) : P.i ∈ (P.at c.U).G := by
  have pl := st.place
  unfold RProc.at; dsimp only; split
  · rename_i q; exact (List.mem_append.1 pl).resolve_left (k.1.resolve_left fun a => a q)
  · rename_i q
    refine Classical.byContradiction fun n => ?_
    unfold Par.places at pl; rw [st.ok.N_nil q fun p => k.2 ⟨p, n⟩, List.append_nil] at pl; exact n pl
theorem la_own {σ' z' rid} (I : Inv c none s x σ z) {s'} (L : LStep c s s' x σ σ' z z' Q rid) (e1 : σ'.names = σ.names) (e2 : s'.disk = s.disk)
    (e3 : z'.w.1.disk = z.w.1.disk) (e4 : s'.log = s.log)
    (h1 : (rid, Q.i) ∈ σ'.marked → (rid, Q.i) ∈ σ'.fin ∧ ∀ T, Two σ T rid → T.i = Q.i → z'.w.1.mark (partyI c σ' rid T) = true)
    (h2 : ∀ p y, (p, y) ∈ s'.marks → (p, y) ∈ s.marks ∨
      ((∃ d ∈ s.disk p, d.name = y) ∧ z'.w.1.mark (code c.cap p.1 (idxOf σ.names (some y)), p.2) = true)) : LOwn c s' x σ σ' z z' Q rid :=
  ⟨h1, fun _ _ _ q => .inl (e1 ▸ q), fun p d q => L.mono.diskOk I.toInv0.ground (I.disk p d (e2 ▸ q)), fun _ _ q => .inl (e3 ▸ q),
   fun p y q => by
     rw [e1, e2]; exact (h2 p y q).elim (fun a => ⟨(I.marks p y a).1, L.mono.mark _ (I.marks p y a).2⟩) id,
   fun hd p k q => let ⟨n, r, p', a, b, d⟩ := I.wrote hd p k (e4 ▸ q); ⟨n, r, p', L.mono.runs _ _ a, b, L.mono.ilog _ d⟩⟩

theorem ready' (K : Kem1) [Tb K] : StReady K := fun c s x σ z h P u ρ cs y sum rc th ok e H hP R hk hc l G E => by
  have I := H.inv; have co := R.core; have sy := I.toInv0.says co
  have r19 : P.round = (c.U.par P.hd).k + 10 := by rw [sy.round, csOf_some hc, l]; omega
  have hr : P.round = lastRound (c.U.par P.hd) := r19.trans (last_ba hk).symm
  have kk := k_batchL (R := c.U.par P.hd) hk
  have nr : P.hd.kind ≠ .reshare := by rw [hk]; decide
  obtain ⟨Q, m, ρ', A, tp, T, er, _, nb, hA, C⟩ := la_partySlot I co G hr
  obtain ⟨b1, b2, b3, b4, b5, b6, eP⟩ : ∃ b1 b2 b3 b4 b5 b6, P = { Q with pk := b1, sv := b2, sk := b3, cts := b4, rk := b5, seeds := b6 } :=
    ⟨_, _, _, _, _, _, T.rest⟩
  have eh : Q.hd = P.hd := by rw [eP]
  have ei : Q.i = P.i := by rw [eP]
  have ec : Q.cs = some cs := by rw [← hc, eP]
  obtain ⟨li, cl, tg⟩ := la_lists I co G hr nr (sy.ent (by rw [hc]; simp) (.inr (by rw [hk]; decide))) (.inr rfl) E
  obtain ⟨a1, a2, _, _, _, ee, _⟩ := E.says
  have eG : (P.at c.U).G = (c.U.par P.hd).S := if_neg nr
  have ef : (P.at c.U).f = (c.U.par P.hd).f := if_neg nr
  have la : Last c s x σ ρ.rid P.hd (bare y.x.com) := ⟨a1, a2, rfl, by rw [if_pos hk]; exact cl, by rw [hk]; rw [r19, ef] at li; exact li⟩
  have est : readLong ptP (P.at c.U).f (P.at c.U).G (fun j => (e j).p) 2816 = stOf c P.hd (bare y.x.com) := by rw [ef, eG, ee]; rfl
  have ewh : readLong ptQ (P.at c.U).f (P.at c.U).G (fun j => (e j).q) (1536 * P.hd.K) = whOf c P.hd (bare y.x.com) := by rw [ef, eG, ee]; rfl
  obtain ⟨_, cq⟩ := tp.1.core
  have kq : (c.U.par Q.hd).keeps Q.i := cq.keeps (by rw [ec]; simp)
  refine Tri.bindR (la_once (fun b v => RInv c s x b v ∧ (ρ.rid, P.i) ∈ b.fin ∧ Mono s x σ z s x b v) (fun a => ⟨H, a, .refl ..⟩)
    fun nf ω => ?_) ?_
  · rw [← er, ← ei] at nf ⊢
    obtain ⟨l1, l2, l3, l4, l5, l6⟩ := C.live nf
    let A' : Proc := { A with cs := some (cs ++ [bare y.x.com]), st := stOf c P.hd (bare y.x.com)
                              wh := whOf c P.hd (bare y.x.com), unused := (c.U.par P.hd).codes cs }
    let σ' : Sh K := { σ with fin := (ρ'.rid, Q.i) :: σ.fin }
    let z' : RW K := { z with w := (z.w.1.put (σ.proc ρ'.rid Q.i) A', z.w.2) }
    have M : Mono s x σ z s x σ' z' := { Mono.refl s x σ z with fin := fun _ a => List.mem_cons_of_mem _ a }
    have nl : ∀ κ ∈ σ.lau, κ.1 ≠ ρ'.rid := fun κ a q => by
      obtain ⟨B, t1, _, t3⟩ := I.lau.2.2 κ a
      rw [(la_two_hd I.toInv0 cq (q ▸ t1)).1] at t3
      have := la_inG cq.static kq; rw [show (Q.at c.U).G = (c.U.par Q.hd).S from if_neg (eh ▸ nr)] at this
      obtain ⟨_, _, _, _, _, _, _, _, _, _, g, g', _⟩ := I.beg _ _ (t3 _ (tw_mem_hon.2 ⟨this, cq.static.hon⟩))
      exact nf (by have := g.2.2.1; rwa [g', q] at this)
    have fl : σ.lau.filter (·.1 = ρ'.rid) = [] := List.filter_eq_nil_iff.2 fun κ a => by simpa using nl κ a
    obtain ⟨k, kh⟩ := Option.isSome_iff_exists.1 (sy.static.kh (by rw [hk]; decide)).1
    have C' : Cur c s x σ' z' Q ρ'.rid A' := by
      refine ⟨C.alike.kept ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, C.key, ?_, C.out, fun v => absurd List.mem_cons_self v, fun _ =>
        ⟨bare y.x.com, by rw [eh, er]; exact M.last I.toInv0.ground la, by rw [csOf_some ec], fun _ => l1, ?_⟩⟩
      · obtain ⟨ω₀, p, t, J, J', g1, g2, g3, g4, g5, g6, g7, _⟩ := C.eng
        exact ⟨ω₀, p, t, J, J', g1, g2, g3, g4, g5, g6, g7, fun _ v => absurd List.mem_cons_self v⟩
      · rw [if_pos (eh ▸ hk), show σ'.lau = σ.lau from rfl, fl, csOf_some ec, eh]
        exact ⟨k, kh, ⟨rfl, rfl⟩, fun a => ⟨fun q => ⟨.inl q, fun κ b e => absurd e (nl κ b)⟩,
          fun q => q.1.resolve_right fun b => nf (I.ret _ _ _ b)⟩, congrArg _ l6, fun t κ φ q => by cases q⟩
    have L : LStep c s s x σ σ' z z' Q ρ'.rid :=
      ⟨M, I.toInv0.base, rfl, rfl, rfl, rfl, rfl, rfl, fun a q => (List.mem_cons.1 q).symm, fun _ q => .inl q,
        fun a q => List.getElem?_set_ne (Ne.symm q), fun B q => by
          rw [hA] at q; cases q; exact ⟨A', la_get_set hA, C', .inr nl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        ⟨rfl, rfl, fun _ _ _ => rfl⟩, .refl .., fun _ _ _ _ _ q => q⟩
    refine ⟨.out .quiet, _, _, ⟨⟨L.inv I tp nb (fun _ => ⟨by rw [eP] at hr; exact hr, kq⟩)
      (la_own I L rfl rfl rfl rfl (fun q => absurd (I.marked _ _ q).1 nf) fun _ _ q => .inl q), H.shadow,
      fun B b => M.pinv I.toInv0.ground (H.procs B b), H.len⟩, List.mem_cons_self, M⟩, ?_⟩
    have at' := la_at I.toInv0 cq C.alike (σ.num ρ'.rid) (cs, none)
    have pa : c.W.par A.hd = c.U.par P.hd := by rw [C.alike.2.1, ← eh]; exact av_parI I.toInv0 cq
    have := does_ready (c := c) (u := z.w.2) (x := ⟨bare y.x.com, { y.x.prv with ok := ok }⟩) (e := e)
      ⟨hA, l1, C.alike.2.2.2.2.2.1, l2.trans ec⟩ (by rw [C.alike.2.1]; exact eh ▸ hk) (by rw [pa]; exact l) at'.symm (by
        rw [l3 (by rw [ec]; simp), show Q.sent = P.sent by rw [eP], show Q.at c.U = P.at c.U by rw [eP]; rfl, eh, ei,
          show A.hd.K = P.hd.K by rw [C.alike.2.1, ← eh]; rfl]
        exact la_echo E fun j a b d => by have := tg j a b d; rwa [csOf_some hc, ← er] at this) (.pure ω)
    rw [pa, show A.hd.K = P.hd.K by rw [C.alike.2.1, ← eh]; rfl, show Q.at c.U = P.at c.U by rw [eP]; rfl] at this
    dsimp only at this; rw [est, ewh] at this; exact this
  · rintro σ₁ z₁ ⟨H₁, f, M⟩
    have B := I.toInv0.ground
    obtain ⟨sl, ho⟩ := G.opened (by omega)
    refine Tri.ret ⟨rfl, H₁.put hP ⟨sy.static.congr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ fun _ _ => rfl,
      fun a => (by cases sy.rid.1.symm.trans a), fun rid a _ _ => ?_,
      fun a => (by cases sy.fresh.2.1.symm.trans a)⟩ ⟨rfl, rfl⟩ id⟩
    obtain rfl : ρ.rid = rid := Option.some.inj (sy.rid.1.symm.trans a)
    obtain ⟨ids, lst, nm, _⟩ := SealedAt.isVk sl
    have ch := sy.chain (by rw [csOf_some hc]; intro q; rw [q] at l; simp at l)
    rw [if_neg (by rcases co.shape with q | q | q; omega; exact q.2.2.1; exact absurd hk q.2.2.1)] at ch
    refine ⟨P, u, ρ, co, rfl, M.anc R.anc, R.sent.imp_right fun ⟨m, hs, g1, g2, g3⟩ => ⟨m, hs, g1, g2, twSome (M.recs _) g3⟩,
      .inr ⟨⟨hk, r19, f, by rw [nm]; exact (H₁.inv.msgs _ _ _ _).2 (nm ▸ ho), bare y.x.com, M.last B la,
        ⟨_, y.x.com, rc, rfl, ch.view ?_ ?_⟩, by rw [csOf_some hc, ← est, ← ewh]; rfl⟩, ⟨fun a q => ?_, rfl, fun t φ q => nomatch q⟩, fun k _ φ q => nomatch q⟩⟩
    · unfold WordAt; rw [csOf_some hc, l, if_neg (fun q => by omega), if_neg (fun q => by omega)]; show Word.outer y.x.com.word = true; rw [a2]; rfl
    · have := G.hth; unfold outer; dsimp only at this ⊢; rw [a2] at this ⊢; exact this
    · rw [csOf_some hc]; exact .inl q

theorem la_stored (I : Inv0 c none s x σ z) (co : Core c s x P u ρ) (hx : ρ.x = none) (h3 : 3 ≤ P.round) :
    (∃ d ∈ s.disk P.p, d.name = P.th) ∧ (ρ.rid, P.i) ∈ σ.fin ∧ idxOf σ.names (some P.th) = σ.num ρ.rid := by
  have hd : ∃ d ∈ s.disk P.p, d.name = P.th := by
    cases co with
    | first _ _ _ _ _ _ _ _ _ e => subst e; dsimp only at h3; omega
    | storedK _ _ _ _ _ _ a _ e | storedR _ _ _ _ _ a _ e => subst e; exact ⟨_, a, rfl⟩
    | _ => cases hx
  obtain ⟨d, a, b⟩ := hd
  obtain ⟨P', ρ', _, g1, _, _, _, g5, g6, _, _, g9, _, _, g12, _⟩ := I.disk _ d a
  obtain ⟨e1, e2, _⟩ := g1.same_th I.sound co (g6.trans b)
  have ei : P'.i = P.i := by rw [g1.static.idx, co.static.idx, e2, g5]
  refine ⟨⟨d, a, b⟩, by rw [← e1, ← ei]; exact g9, ?_⟩
  rw [← b, ← e1]; unfold idxOf; dsimp only; rw [g12]; rfl
theorem la_party {rid : Y} (st : Static c s x P) (no : ¬ Old P) : partyI c σ rid P = (code c.cap P.p.1 (σ.num rid), P.p.2) := by
  unfold partyI Sh.rid; dsimp only; rw [hdI_party, ← st.party]
  by_cases k : P.hd.kind = .keygen
  · simp [k]
  · rw [if_neg fun q => no ⟨k, q⟩]

theorem mark' (K : Kem1) [Tb K] : StMark K := fun c s x σ z h P u ρ y sum rc th ok e k H hP R hx h3 G E hk => by
  have I := H.inv; have co := R.core; have B := I.toInv0.ground
  obtain ⟨r1, _, nb', kp, no, _⟩ := (co.shape.resolve_left fun q => by omega).resolve_left fun q => q.2.2.1 hx
  have six := la_six (c.U.par P.hd)
  obtain ⟨Q, m, ρ', _, _, _, o, nx, er, ei, rq, _⟩ := I.toInv0.prev co (by omega) fun th i ids l _ => (I.msgs th i ids l).2
  obtain ⟨_, cq⟩ := o.core
  obtain ⟨eh, en, _⟩ := cq.same_rid I.sound co er
  have hq : Q.round = lastRound (c.U.par Q.hd) := by rw [eh]; omega
  have tp := la_top I.toInv0 o nx hq
  have nb := la_unburnt I o (Nat.le_of_eq hq.symm)
  obtain ⟨_, A, hA, C⟩ := I.top _ _ _ tp nb
  obtain ⟨hd, fn, ix⟩ := la_stored I.toInv0 co hx h3
  rw [← er, ← ei] at fn
  have pI : ∀ T : RProc K, T.hd = P.hd → T.name = P.name → T.i = P.i → ∀ b : Sh K, partyI c b ρ'.rid T = partyI c b ρ'.rid P :=
    fun T a b d _ => by unfold partyI; rw [a, b, d]
  let s' : RWorld K := { s with marks := (P.p, P.th) :: s.marks }
  have ex : Ext s s' := { Ext.refl s with marks := fun _ a => List.mem_cons_of_mem _ a }
  have fin : ∀ (b : Sh K) v, b.w = σ.w → LStep c s s' x σ { b with w := { b.w with marks := (P.p, P.th) :: b.w.marks } } z v Q ρ'.rid →
      b.names = σ.names → v.w.1.disk = z.w.1.disk → v.w.1.mark (partyI c σ ρ'.rid P) = true →
      RInv c s' x { b with w := { b.w with marks := (P.p, P.th) :: b.w.marks } } v := fun b v e0 L e1 e2 mk => by
    refine ⟨L.inv I tp nb (fun _ => ⟨hq, by rw [eh, ei]; exact kp⟩) (la_own I L e1 rfl e2 rfl (fun _ => ⟨L.mono.fin _ fn, fun T t1 t2 => ?_⟩)
      fun p y q => (List.mem_cons.1 q).symm.imp_right fun q => ?_), by rw [e0, H.shadow]; rfl,
      fun T t => L.mono.pinv B (H.procs T t), H.len⟩
    · have := la_two_hd I.toInv0 cq t1
      rw [pI T (this.1.trans eh) (this.2.trans en) (t2.trans ei), L.mono.partyI B (er ▸ (I.toInv0.says co).rid.2.1) (B.known co.static)]
      exact mk
    · cases q; exact ⟨hd, by rw [ix, ← er, ← la_party co.static no]; exact mk⟩
  rw [← er, ← ei]
  refine Tri.bindR (R := fun b v => RInv c s' x { b with w := { b.w with marks := (P.p, P.th) :: b.w.marks } } v) ?_
    fun b v H₁ => Tri.ret ⟨rfl, by rw [ei]; exact H₁.drop (h := h) hP⟩
  split
  · rename_i mk
    have M : Mono s x σ z s' x { σ with w := { σ.w with marks := (P.p, P.th) :: σ.w.marks } } z := { Mono.refl s x σ z with ext := ex }
    obtain ⟨T, t1, _, t3, t4, t5, _⟩ := I.toInv0.two_of co R.anc
    refine Tri.ret ⟨rfl, fin σ z rfl ⟨M, I.toInv0.base.grow (.refl x) I.sound rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ q => .inl q,
      fun _ q => .inl q, fun _ _ => rfl, fun A' q => ?_, ⟨rfl, rfl, fun _ _ _ => rfl⟩, .refl .., fun _ _ _ _ _ q => q⟩ rfl rfl ?_⟩
    · rw [hA] at q; cases q
      obtain ⟨cm, g1, g2⟩ := C.last fn
      exact ⟨A, hA, ⟨C.alike, C.key, C.eng, C.out, C.live, fun _ => ⟨cm, M.last B g1, by
        rw [if_neg (eh ▸ nb')] at g2 ⊢; exact g2⟩⟩, .inl rfl, .refl A⟩
    · rw [← pI T t3 t4 t5]; exact (I.marked _ _ mk).2 T (er ▸ t1) (t5.trans ei.symm)
  · rename_i mk
    obtain ⟨cm, g1, g2, g3, g4⟩ := C.last fn
    rw [if_neg (eh ▸ nb')] at g4
    obtain ⟨g4, ⟨d', g5, g6⟩, g7⟩ := g4
    have ep : A.p = partyI c σ ρ'.rid P := C.alike.1.trans (pI Q eh en ei σ)
    refine Tri.does_bind (does_last (e := e) ⟨hA, g3 (.inl mk), C.alike.2.2.2.2.2.1, g2⟩ ?_ g5 ?_) ?_
    · rw [C.alike.2.1]; show Q.hd.kind = _ ∨ Q.hd.kind = _ ∧ _
      have := (I.toInv0.says cq).round
      cases q : Q.hd.kind with
      | keygen => rw [last_kg (R := c.U.par Q.hd) q] at hq; exact .inr ⟨rfl, by simp; omega⟩
      | batch => exact absurd (eh ▸ q) nb'
      | reshare => exact .inl rfl
    · rw [la_at I.toInv0 cq C.alike, g4, show Q.at c.U = P.at c.U by unfold RProc.at; rw [eh, ei], eh, ei]
      refine la_echo E fun j a b d => ?_
      obtain ⟨T, _, ρT, oT, t1, _, t3, t4, _⟩ := la_sender I co G (by omega) E.1 a b (at_others a b) d
      obtain ⟨_, cT⟩ := oT.core
      have xT : ρT.x = none := by
        rcases cT.shape with q | q | q
        · exact q.2.1
        · have := q.2.1; rw [(cT.same_rid I.sound co t1).1] at this; omega
        · exact q.2.1
      have fT := (la_stored I.toInv0 cT xT (by omega)).2.1
      obtain ⟨nT, V, mV, ρV, tV, v1, v2, v3, _⟩ := I.fin _ _ fT
      obtain ⟨_, cV⟩ := tV.1.core
      have rv : ρV.rid = ρ'.rid := (v1.trans t1).trans er.symm
      have hV := (cV.same_rid I.sound cq rv).1
      obtain ⟨_, AV, _, CV⟩ := I.top _ _ _ tV (v1 ▸ nT)
      obtain ⟨cm', w1, _, _, w4⟩ := CV.last (by rw [v1, v2]; exact fT)
      rw [if_neg (by rw [hV, eh]; exact nb')] at w4
      have := w4.2.2 P.i (by rw [show (V.at c.U).G = (P.at c.U).G by unfold RProc.at; rw [hV, eh]]; exact la_inG co.static kp)
        (by rw [v2, t3]; exact Ne.symm b)
      rw [rv, hV] at w1
      rw [cV.same_cs I.sound cq (I.toInv0.open_same tV.1 o tV.2.1 rv (by rw [v3, hq, hV])).1, last_unique I.toInv0 cq.static.ok w1 g1,
        rv, v2, t3] at this
      rw [la_nil (E.says.2.2.1 j a)]; exact this
    · let σ' : Sh K := { σ with marked := (ρ'.rid, Q.i) :: σ.marked, w := { σ.w with marks := (P.p, P.th) :: σ.w.marks } }
      let z' : RW K := z.world { z.w.1.put (σ.proc ρ'.rid Q.i) { A with dead := true } with mark := upd z.w.1.mark A.p true }
      have M : Mono s x σ z s' x σ' z' := { Mono.refl s x σ z with
        ext := ex, marked := fun _ a => List.mem_cons_of_mem _ a
        mark := fun p a => by show upd _ _ _ p = true; unfold upd; split; rfl; exact a }
      refine Tri.ret ⟨rfl, fin { σ with marked := (ρ'.rid, Q.i) :: σ.marked } z' rfl
        ⟨M, I.toInv0.base.grow (.refl x) I.sound rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ q => .inl q, fun a q => (List.mem_cons.1 q).symm,
          fun a q => List.getElem?_set_ne (Ne.symm q), fun A' q => ?_, ⟨rfl, rfl, fun _ _ _ => rfl⟩, .refl .., fun _ _ _ _ _ q => q⟩
        rfl rfl (by rw [← ep]; exact av_upd _ _ _)⟩
      rw [hA] at q; cases q
      exact ⟨{ A with dead := true }, la_get_set hA, ⟨C.alike.kept ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, C.key, C.eng, C.out,
        fun v => absurd fn v, fun _ => ⟨cm, M.last B g1, g2, fun v => (v.elim (fun v => v List.mem_cons_self) (eh ▸ nb')).elim, by
          rw [if_neg (eh ▸ nb')]; exact ⟨g4, ⟨d', g5, g6⟩, g7⟩⟩⟩, .inr (la_no_lau I.toInv0 cq (eh ▸ nb')), rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end E2E.TR
