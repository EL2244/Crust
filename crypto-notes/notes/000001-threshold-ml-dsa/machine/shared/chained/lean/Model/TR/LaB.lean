import Model.TR.LaA
import Model.TR.FmA
import Model.TR.AvA
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
set_option linter.unusedVariables false
variable {K : Kem1} [Tb K] {c : Cx} {x : SB K} {z z' : RW K} {σ σ' : Sh K} {s s' : RWorld K} {P Q T : RProc K} {m : Inner} {ρ : Rec K}

theorem la_pinned (B : Ground c s x σ) {rid r l} (h : Two σ T rid) {p : Pin}
    (hp : ∀ y, Reads T.i (kix l x.1 T) y → y.2.2.1 ∈ (c.U.par T.hd).hon (c.U.par T.hd).places →
      y.2.2.2 ∈ (c.U.par T.hd).hon (c.U.par T.hd).places → y.2.2.1 ≠ y.2.2.2 → p.s y = true) {e} (he : e ∈ planS c.U l x.1 T r) :
    match e.2 with | .p k l a b => p.s (k, l, a, b) = true | .q k l a b => p.s (k, l, a, b) = true | .b j _ => p.b j = true := by
  obtain ⟨d, hd, he⟩ := List.mem_flatMap.1 he
  have hd := List.mem_filter.1 hd
  obtain ⟨f1, f2, f3⟩ := B.far_others h.1 hd.1
  obtain ⟨P, _, _, sy, _, _, _, eq⟩ := B.two_says h
  have me : T.i ∈ (c.U.par T.hd).hon (c.U.par T.hd).places := by rw [eq]; exact tw_mem_hon.2 ⟨sy.static.place, sy.static.hon⟩
  have fa : far T.i d ∈ (c.U.par T.hd).hon (c.U.par T.hd).places := tw_mem_hon.2 ⟨(av_others.1 f1).1, by simpa using hd.2⟩
  have pin : p.s (kix l x.1 T (far T.i d), d.2.1, d.2.2.1, d.2.2.2) = true := by
    refine hp _ ⟨f2, rfl⟩ ?_ ?_ f3 <;> unfold far at fa <;> dsimp only <;> split at fa <;> rename_i q
    · rw [q]; exact me
    · exact fa
    · exact fa
    · rw [f2.resolve_left q]; exact me
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> exact pin
theorem la_planB {b : ISt K} {e} (he : e ∈ planB b ρ) : ∃ a, e.2 = .b ρ.P.i a := by
  unfold planB at he; split at he
  · rw [List.mem_singleton.1 he]; exact ⟨_, rfl⟩
  · split at he
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 he; exact ⟨_, rfl⟩
    · cases he

structure LOwn (c : Cx) (s' : RWorld K) (x : SB K) (σ σ' : Sh K) (z z' : RW K) (Q : RProc K) (rid : Y) : Prop where
  marked : (rid, Q.i) ∈ σ'.marked → (rid, Q.i) ∈ σ'.fin ∧ ∀ T, Two σ T rid → T.i = Q.i → z'.w.1.mark (partyI c σ' rid T) = true
  names : ∀ y t n, look σ'.names y = some (t, n) → look σ.names y = some (t, n) ∨ NameAt c s' x σ' z' y t n
  disk : ∀ p, ∀ d ∈ s'.disk p, DiskOk c s' x σ' z' p d
  idisk : ∀ p d', z'.w.1.disk p = some d' → z.w.1.disk p = some d' ∨ (d'.link = (fun _ => true) ∧
    (∃ h n l, d'.name = .at h d'.old n l) ∧ (rid, Q.i) ∈ σ'.fin ∧ Q.hd.kind ≠ .batch ∧ p = partyI c σ rid Q)
  marks : ∀ p y, (p, y) ∈ s'.marks → (∃ d ∈ s'.disk p, d.name = y) ∧ z'.w.1.mark (code c.cap p.1 (idxOf σ'.names (some y)), p.2) = true
  wrote : ∀ hd p k, .wrote hd p k ∈ s'.log → ∃ (n : Nat) (r : Rid) (p' : Party), z'.w.1.runs[n]? = some r ∧ r.hd.kind = hd.kind ∧
    .wrote n p' k ∈ z'.w.1.log

theorem LStep.inv (I : Inv c none s x σ z) (L : LStep c s s' x σ σ' z z' Q ρ.rid) (tp : Top c s x σ Q m ρ) (nb : ρ.rid ∉ σ.burnt)
    (hr : (ρ.rid, Q.i) ∈ σ'.fin → Q.round = lastRound (c.U.par Q.hd) ∧ (c.U.par Q.hd).keeps Q.i)
    (O : LOwn c s' x σ σ' z z' Q ρ.rid) : Inv c none s' x σ' z' := by
  have B := I.toInv0.ground; have M := L.mono
  have eR := L.reg I; have eO := L.opn I; have eT := L.top I; have e2 := L.two; have eN := L.num; have eP := L.proc; have eA := L.aud I
  obtain ⟨uq, cq⟩ := tp.1.core
  have sq := I.toInv0.says cq
  obtain ⟨hq, A, qA, CA⟩ := I.top _ _ _ tp nb
  obtain ⟨A', qA', CA', phA, kA⟩ := L.own A qA
  have hn : ∃ u, z.w.2.2.2[σ.num ρ.rid]? = some (some u) := let ⟨_, _, _, _, _, a, _⟩ := CA.eng; ⟨_, a⟩
  have kept : ∀ (a : Nat) C, z.w.1.procs[a]? = some C → ∃ C', z'.w.1.procs[a]? = some C' ∧ Kept C C' := fun a C h => by
    by_cases e : a = σ.proc ρ.rid Q.i
    · subst e; rw [qA] at h; cases h; exact ⟨A', qA', kA⟩
    · exact ⟨C, (L.other a e).trans h, .refl C⟩
  have back : ∀ (a : Nat) C', z'.w.1.procs[a]? = some C' → ∃ C, z.w.1.procs[a]? = some C ∧ Kept C C' ∧
      (C' = C ∨ (a = σ.proc ρ.rid Q.i ∧ ∀ κ ∈ σ.lau, κ.1 ≠ ρ.rid)) := fun a C' h => by
    by_cases e : a = σ.proc ρ.rid Q.i
    · subst e; rw [qA'] at h; cases h; exact ⟨A, qA, kA, phA.imp_right fun q => ⟨rfl, q⟩⟩
    · exact ⟨C', (L.other a e).symm.trans h, .refl _, .inl rfl⟩
  have pj : ∀ {r i}, (look σ.hs (r, i)).isSome → σ.proc r i = σ.proc ρ.rid Q.i → (r, i) = (ρ.rid, Q.i) := fun a q => by
    obtain ⟨h1, u1⟩ := Option.isSome_iff_exists.1 a; obtain ⟨h2, u2⟩ := Option.isSome_iff_exists.1 hq
    simp only [Sh.proc, u1, u2, Option.getD_some] at q
    exact av_hs_inj I.toInv0 u1 (q ▸ u2)
  have tw : ∀ {T rid}, Two σ T rid → rid ∈ s.rids ∧ ∀ a, T.name = some a → (look σ.names a).isSome := fun h =>
    ⟨(B.two_lt h.1).2.2.2.1 _ h.2, (B.two_lt h.1).2.2.2.2⟩
  obtain ⟨f1, f2, f3, f4, f5⟩ : z'.used = z.used ∧ z'.Γ = z.Γ ∧ z'.x = z.x ∧ z'.known = z.known ∧ True := by rw [L.rw]; simp
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ : s'.procs = s.procs ∧ s'.rids = s.rids ∧ s'.kgs = s.kgs ∧ s'.bats = s.bats ∧ s'.blocks = s.blocks ∧
    s'.appr = s.appr := by rw [L.world]; simp
  obtain ⟨i1, i2, i3, i4, i5⟩ : z'.w.1.runs = z.w.1.runs ∧ z'.w.1.kgs = z.w.1.kgs ∧ z'.w.1.bats = z.w.1.bats ∧
    z'.w.1.blocks = z.w.1.blocks ∧ z'.w.1.okRun = z.w.1.okRun := by rw [L.ideal]; simp
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14⟩ : σ'.recs = σ.recs ∧ σ'.msgs = σ.msgs ∧ σ'.line = σ.line ∧
    σ'.shown = σ.shown ∧ σ'.beg = σ.beg ∧ σ'.lau = σ.lau ∧ σ'.pm = σ.pm ∧ σ'.two = σ.two ∧ σ'.frecs = σ.frecs ∧ σ'.burnt = σ.burnt ∧
    σ'.alts = σ.alts ∧ σ'.rest = σ.rest ∧ σ'.blk = σ.blk ∧ σ'.hs = σ.hs := by rw [L.sig]; simp
  have kn : ∀ {P m hs ρ}, Known c none s x σ P m hs ρ → Known c none s' x σ' P m hs ρ := fun h => M.knownS B (.inl rfl) h
  have S : InvS c none s' x σ' z' :=
    { same := ⟨L.tau ▸ I.same.tau, by rw [f3]; exact I.same.rest, by rw [f3]; exact I.same.pend, by rw [f3]; exact I.same.fail,
        by rw [f2]; exact I.same.gam⟩
      sound := I.sound, rids := by rw [L.rids, w2]; exact I.rids
      stat := fun T h => (I.stat T (w1 ▸ h)).grow M.ext M.grow
      two := fun T h => let ⟨P, u, ρ, a, b⟩ := I.two T (g8 ▸ h); ⟨P, u, ρ, a.grow M.ext M.grow, b⟩
      recs := by rw [eR, g1]; exact I.recs, vk := by rw [g1]; exact I.vk, true_msg := by rw [eR, g2]; exact I.true_msg
      pend := by rw [eR, e2]; exact I.pend, waits := by rw [eR]; exact I.waits, line := by rw [eO, g3]; exact I.line
      vtag := fun k i j th v h => let ⟨P, m, hs, ρ, a, b⟩ := I.vtag k i j th v h; ⟨P, m, hs, ρ, kn a, b⟩
      ftag := fun k i j y v h => let ⟨T, a1, a2, a3, a4, a5, a6⟩ := I.ftag k i j y v h; ⟨T, e2 ▸ a1, a2, a3, a4, a5, M.ext.log _ a6⟩
      echo := fun k nm i j th v u h => (I.echo k nm i j th v u h).imp (fun ⟨P, m, hs, ρ, a, b⟩ => ⟨P, m, hs, ρ, kn a, g4 ▸ b⟩)
        (Or.imp (fun ⟨a, b⟩ => ⟨g4 ▸ a, M.phTag B b fun _ q => g6 ▸ q⟩) (M.pecho B))
      nonce := by rw [w1]; exact I.nonce, shown := by rw [g4]; exact I.shown
      logged := fun P m ρ o e he => by
        rw [g4, g10, eN]; have := I.logged P m ρ (eO ▸ o) e he; exact ⟨this.1, fun a b => M.logged (this.2 a b)⟩
      fvk := fun y i ids l h => let ⟨T, sk, a1, a2, a3, a4, a5, a6, a7⟩ := I.fvk y i ids l h
        ⟨T, sk, e2 ▸ a1, a2, a3, a4, a5, g9 ▸ a6, M.ext.log _ a7⟩
      burnt := fun r h => by
        obtain ⟨T, a, b, d, e⟩ := I.burnt r (g10 ▸ h)
        rw [g3, e2]; exact ⟨T, a, b, d, fun i hi => ⟨M.ext.log _ (e i hi).1, (e i hi).2⟩⟩
      link := by rw [e2]; exact I.link, expo := by rw [e2, g10, eA]; exact I.expo, src := I.src
      ps := PS.keep I.toInv0 M (by rw [L.sig]) (fun _ _ _ _ h => h) (fun _ h _ => h) fun _ _ _ _ _ h => h }
  have G : InvG c s' x σ' z' :=
    { alts := by rw [g11, e2, w1]; exact I.alts
      eng := fun T r h => by
        rw [e2] at h
        obtain ⟨a, ω, p, t, a1, a2, a3⟩ := I.eng T r h
        obtain ⟨ω', t', b1, _, _, b4, b5, _⟩ := L.engs.at a1
        rw [eN, g11, g12, f1, f2]
        exact ⟨M.runAt B a, ω', p, t', b1, a2, fun e he => let ⟨d1, v, d2, d3, d4⟩ := a3 e he
          ⟨d1, v, d2, la_has b4 b5 (la_pinned B h a2 he) d3, d4⟩⟩
      pins := fun r hr' R ω' p t' h => by
        rw [eN] at h; rw [w2] at hr'
        obtain ⟨ω, t, a⟩ := L.engs.back hn h
        obtain ⟨_, _, b1, _, b3, _, _, b6⟩ := L.engs.at a
        rw [h] at b1; cases b1
        obtain ⟨d1, d2⟩ := I.pins r hr' R ω p t a
        rw [e2, g11, g14, b3]
        refine ⟨d1, fun i => ⟨(d2 i).1, fun q => ?_⟩⟩
        have ne : (σ.num r, i) ≠ (σ.num ρ.rid, Q.i) := fun e => by
          injection e with e1 e3; rw [la_num_inj I.rids hr' sq.rid.2.1 e1] at d2; rw [e3] at q
          exact (d2 Q.i).1.2 hq q
        rw [(b6 i ne).1, (b6 i ne).2]; exact (d2 i).2 q
      blk := fun r i l h => by
        obtain ⟨⟨P, m, ρ₁, a1, a2, a3, a4, a5⟩, b⟩ := I.blk r i l (g13 ▸ h)
        refine ⟨⟨P, m, ρ₁, eO ▸ a1, a2, a3, a4, a5⟩, fun R ω' p t' q e he => ?_⟩
        rw [eN] at q
        obtain ⟨ω, t, a⟩ := L.engs.back hn q
        obtain ⟨_, _, b1, _, _, b4, b5, _⟩ := L.engs.at a
        rw [q] at b1; cases b1
        obtain ⟨d1, d2, v, d3, d4, d5⟩ := b R ω p t a e he
        obtain ⟨k, ek⟩ := la_planB (a5 ▸ he)
        obtain ⟨_, co⟩ := a1.core
        rw [(I.toInv0.says co).entry, show (eraseP P).i = i from a3] at ek
        exact ⟨f1 ▸ d1, d2, v, f2 ▸ d3, la_has b4 b5 (by rw [ek]; exact d2) d4, g12 ▸ d5⟩
      blk_of := by rw [eO, g10, g13]; exact I.blk_of, wides := by rw [eO, f1]; exact I.wides
      used := by rw [eO, f1, e2, g11, g13]; exact I.used, known := by rw [f1, f4, g10, e2]; exact I.known
      taught := by rw [f1, f4, g10, eA, g13]; exact I.taught }
  have H : InvI c s' x σ' z' :=
    { ridok := by rw [w2, e2]; exact I.ridok
      hs := fun r i h q => by
        obtain ⟨T, C, a1, a2, a3, a4, a5⟩ := I.hs r i h (g14 ▸ q)
        obtain ⟨C', b1, b2⟩ := kept h C a3
        rw [e2, g10, eO]
        exact ⟨T, C', a1, a2, b1, (M.alike B a4 (tw a1).1 (tw a1).2).kept b2, a5⟩
      iproc := fun h C' q => by
        obtain ⟨C, a, b, _⟩ := back h C' q
        rw [g14, b.2.2.1]; exact I.iproc h C a
      top := fun T m₁ ρ₁ t n => by
        rw [eT] at t; rw [g10] at n; rw [g14, eP]
        obtain ⟨a, C, b, d⟩ := I.top T m₁ ρ₁ t n
        by_cases e : (ρ₁.rid, T.i) = (ρ.rid, Q.i)
        · injection e with e1 e3
          have r := Nat.le_antisymm (tp.2.2 _ _ _ t.1 t.2.1 e1 e3) (t.2.2 _ _ _ tp.1 tp.2.1 e1.symm e3.symm)
          obtain ⟨rfl, rfl, rfl⟩ := (I.toInv0.open_same t.1 tp.1 t.2.1 e1 r).2 e3
          exact ⟨a, A', qA', CA'⟩
        · exact ⟨a, C, (L.other _ fun q => e (pj a q)).trans b, L.cur I t.1 d e sq.rid.2.1⟩
      fin := fun r i q => by
        rw [g10, eT]
        rcases L.fin _ q with a | a
        · exact I.fin r i a
        · cases a; exact ⟨nb, Q, m, ρ, tp, rfl, rfl, hr q⟩
      marked := fun r i q => by
        rw [e2]
        rcases L.marked _ q with a | a
        · exact ⟨M.fin _ (I.marked r i a).1, fun T u v => by
            rw [M.partyI B (tw u).1 (tw u).2]; exact M.mark _ ((I.marked r i a).2 T u v)⟩
        · cases a; exact O.marked q
      runs := by rw [i1, w2, L.engs.1, L.vault.2.1]; exact I.runs
      unused := fun n a b => by
        have := I.unused n (w2 ▸ a) b
        rw [L.engs.2.1 n fun e => by obtain ⟨_, q⟩ := hn; rw [e, q] at this; cases this]; exact this
      kgs := by rw [i2, w3, w2, eN]; exact I.kgs, bats := by rw [i3, i4, w4, w5, w2, eN, e2]; exact I.bats
      names := fun y t n q => (O.names y t n q).elim (fun a => M.nameAt B (I.names y t n a)) id
      disk := O.disk
      idisk := fun p d' q => by
        rw [e2]
        rcases O.idisk p d' q with a | ⟨a1, ⟨h, n, l, a2⟩, a3, a4, a5⟩
        · obtain ⟨b1, b2, T, r, b3, b4, b5, b6⟩ := I.idisk p d' a
          exact ⟨b1, b2, T, r, b3, M.fin _ b4, b5, by rw [M.partyI B (tw b3).1 (tw b3).2]; exact b6⟩
        · obtain ⟨_, _, _, an⟩ := tp.1.sent
          obtain ⟨T, b1, _, b3, b4, b5, _⟩ := I.toInv0.two_of cq an
          refine ⟨a1, ⟨h, _, n, l, a2, rfl⟩, T, ρ.rid, b1, b5 ▸ a3, b3 ▸ a4, ?_⟩
          rw [M.partyI B (tw b1).1 (tw b1).2, a5]; unfold partyI; rw [b3, b4, b5]
      marks := O.marks, quiet := i5 ▸ I.quiet, appr := w6 ▸ I.appr
      beg := fun κ i q => M.began B (I.beg κ i (g5 ▸ q)), lau := by rw [g6, g5, e2]; exact I.lau
      pm := by rw [g7, g6, g5]; exact I.pm
      begun := fun n i cs J u q => by rw [g6, eN]; exact I.begun n i cs J u (L.begun _ _ _ _ _ q)
      wrote := O.wrote
      ret := fun r i a q => M.fin _ (I.ret r i a (by rw [L.sig] at q; exact q))
      ptags := by
        unfold PTagsOk; rw [eP, g14, g6, eN, L.pent]
        intro r i C' a b t κ φ cs d e f j g1' g2' k v g3' g4'
        obtain ⟨C, u, _, w⟩ := back _ C' a
        rcases w with rfl | ⟨w1, w2⟩
        · exact M.ptags _ (I.ptags r i C' u b t κ φ cs d e f j g1' g2' k v g3' g4')
        · have := List.mem_filter.1 (List.mem_of_getElem? d)
          exact absurd ((_root_.of_decide_eq_true this.2).trans (Prod.mk.inj (pj b w1)).1) (w2 κ this.1) }
  exact { toInvS := S, toInvG := G, toInvI := H, msgs := by rw [g2]; exact I.msgs, burns := by rw [g10]; exact I.burns }

end E2E.TR
