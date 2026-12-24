import Model.TR.LaE
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
open MM.Share (groups)
set_option linter.unusedVariables false
attribute [local irreducible] valV readLong
variable {K : Kem1} [Tb K] {c : Cx} {x : SB K} {z : RW K} {σ : Sh K} {s : RWorld K} {P Q : RProc K} {m : Inner} {ρ ρ' : Rec K} {u : Msg}
  {y : RReply} {sum : Bytes} {rc : List Y} {th : Y}

noncomputable def wroteσ (c : Cx) (b : Sh K) (P : RProc K) (rid th : Y) (cs : List Common) (d : RDisk) : Sh K :=
  { b with names := b.names ++ [(th, .at (b.rid c.cap P.hd P.name rid).hd (termOf b.names P.name) (fun _ => b.num rid) cs, b.num rid)]
           w := wroteS b.w P (eraseD d) }
theorem la_look_app {X A : Type} [DecidableEq X] {l : Table X A} {a b : X} {v : A} :
    look (l ++ [(a, v)]) b = (look l b).or (if a = b then some v else none) := by
  induction l with
  | nil => simp [look]
  | cons e l ih => obtain ⟨k, w⟩ := e; simp only [List.cons_append, look]; split <;> simp [ih]
structure Writes (c : Cx) (s : RWorld K) (x : SB K) (σ : Sh K) (P : RProc K) (u : Msg) (ρ : Rec K) (y : RReply) (th : Y) (d : RDisk)
    (P₃ : RProc K) (ρ₃ : Rec K) : Prop where
  core : Core c s x P u ρ
  anc : Anc σ P
  got : ∃ sum rc, Got c x P y sum rc th
  round : P.round = lastRound (c.U.par P.hd)
  nb : P.hd.kind ≠ .batch
  keeps : (c.U.par P.hd).keeps P.i
  last : Last c s x σ ρ.rid P.hd (bare y.x.com)
  disk : ∃ dv, d = diskOf P th (keyLast c P (bare y.x.com)) P₃.out dv ∧ d.share = shareLast c P ∧
    dv = ((csOf P ++ [bare y.x.com]).getD (if P.hd.kind = .keygen then 22 else 2) .nil).sum
  next : Core c (wroteS s P d) x P₃ {} ρ₃
  rec3 : ρ₃.x = none ∧ ρ₃.rid = ρ.rid
  same : P₃.p = P.p ∧ P₃.hd = P.hd ∧ P₃.name = P.name ∧ P₃.i = P.i ∧ P₃.rid = P.rid ∧ P₃.sv = P.sv ∧ P₃.pk = P.pk ∧ P₃.rk = P.rk ∧
    P₃.seeds = P.seeds ∧ P₃.th = th ∧ P₃.key = some d.key ∧ csOf P₃ = csOf P ++ [bare y.x.com] ∧ P₃.round = P.round + 1

theorem la_wrote {d P₃ ρ₃ A} {b : Sh K} {z' : RW K} (H : RInv c s x σ z) (W : Writes c s x σ P u ρ y th d P₃ ρ₃)
    (S : LPartySlot c s x σ z P u ρ.rid Q m ρ' A) (eb : b = { σ with fin := b.fin }) (fn : (ρ'.rid, Q.i) ∈ b.fin)
    (L : LStep c s (wroteS s P d) x σ (wroteσ c b P ρ.rid th (csOf P ++ [bare y.x.com]) d) z z' Q ρ'.rid)
    (hd : ∀ p d', z'.w.1.disk p = some d' → z.w.1.disk p = some d' ∨ (d'.link = (fun _ => true) ∧ (∃ h n l, d'.name = .at h d'.old n l) ∧
      p = partyI c σ ρ'.rid Q)) (hm : (ρ'.rid, Q.i) ∈ σ.marked → (ρ'.rid, Q.i) ∈ σ.fin) :
    RInv c (wroteS s P d) x (wroteσ c b P ρ.rid th (csOf P ++ [bare y.x.com]) d) z' := by
  have I := H.inv; have B := I.toInv0.ground; have M := L.mono; have co := W.core; have sy := I.toInv0.says co
  have six := la_six (c.U.par P.hd); have hr := W.round
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ := W.same
  obtain ⟨dv, d1, d2, d3⟩ := W.disk
  obtain ⟨b1, b2, b3, b4, b5, b6, eP⟩ : ∃ b1 b2 b3 b4 b5 b6, P = { Q with pk := b1, sv := b2, sk := b3, cts := b4, rk := b5, seeds := b6 } :=
    ⟨_, _, _, _, _, _, S.twin.rest⟩
  have eh : Q.hd = P.hd := by rw [eP]
  have en : Q.name = P.name := by rw [eP]
  have ei : Q.i = P.i := by rw [eP]
  have er := S.rid
  generalize eσ : wroteσ c b P ρ.rid th (csOf P ++ [bare y.x.com]) d = σ' at L M ⊢
  have ra := I.toInv0.runAt co
  have e1 : σ'.names = σ.names ++ [(th, .at (σ.rid c.cap P.hd P.name ρ.rid).hd (termOf σ.names P.name) (fun _ => σ.num ρ.rid)
    (csOf P ++ [bare y.x.com]), σ.num ρ.rid)] := by rw [← eσ, eb]; rfl
  have fn' : (ρ.rid, P.i) ∈ σ'.fin := by rw [← eσ, ← er, ← ei]; exact fn
  have ri := L.ridI I co; have tm := M.term ra.2.2; have nu := L.num
  have dn : d.name = th := by rw [d1]; rfl
  have nt : look σ'.names th = some (.at (σ.rid c.cap P.hd P.name ρ.rid).hd (termOf σ.names P.name) (fun _ => σ.num ρ.rid)
      (csOf P ++ [bare y.x.com]), σ.num ρ.rid) := by
    rw [e1, la_look_app]
    cases q : look σ.names th with
    | none => simp
    | some v =>
      obtain ⟨P', ρ₁, g1, _, _, g4, _, g6, _, g8, _⟩ := I.names th v.1 v.2 q
      have g1' := g1.grow M.ext M.grow
      obtain ⟨a1, a2, a3, _⟩ := g1'.same_th I.sound W.next (g4.trans s10.symm)
      rw [a1, a2, a3, g1'.same_cs I.sound W.next (g4.trans s10.symm), W.rec3.2, s2, s3, s12, g6, a1, W.rec3.2] at g8
      rw [a1, W.rec3.2] at g6
      show some v = _; rw [← g8, ← g6]
  obtain ⟨A', hA', C', _⟩ := L.own A S.here
  obtain ⟨cm, g1, _, _, g4⟩ := C'.last (by rw [er, ei]; exact fn')
  rw [if_neg (eh ▸ W.nb)] at g4
  obtain ⟨_, ⟨d', g5, g6, g7, g8, g9⟩, _⟩ := g4
  have la' := M.last B W.last
  have ecm : cm = bare y.x.com := by
    have I' : ∀ {r hd a}, Last c (wroteS s P d) x σ' r hd a → Last c s x σ r hd a := fun h => by
      unfold Last Lists Ent at h ⊢; rwa [L.opn I] at h
    exact last_unique I.toInv0 co.static.ok (by have := I' g1; rwa [er, eh] at this) W.last
  subst ecm
  have pa : A'.p = partyI c σ' ρ.rid P₃ := by rw [C'.alike.1, er]; unfold partyI; rw [eh, en, ei, s2, s3, s4]
  have kl : keyLast c Q (bare y.x.com) = d.key := by rw [d1, eP]; rfl
  have dk : DiskOk c (wroteS s P d) x σ' z' P.p d := by
    obtain ⟨T, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := W.anc
    refine ⟨P₃, ρ₃, d', W.next, W.rec3.1, by omega, ⟨T, M.two _ t1, s1 ▸ t2, s2 ▸ t3, s3 ▸ t4, s4 ▸ t5, s5 ▸ t6, s6 ▸ t7, s7 ▸ t8, s8 ▸ t9,
      s9 ▸ t10⟩, s1, s10.trans dn.symm, by rw [s3, d1]; rfl, s11, by rw [W.rec3.2, s4]; exact fn', by rw [s2, s7, d1]; rfl,
      by rw [s2, s12, ← d3, d1]; rfl, by rw [dn, nt, W.rec3.2, nu]; rfl, by rw [W.rec3.2, ← pa]; exact g5, ?_, g7.trans kl,
      by rw [W.rec3.2, ← pa, g8, d2, eP]; rfl⟩
    rw [g6, dn, C'.alike.2.1, C'.alike.2.2.2.2.1, er, eh, en, ri, tm, nu, show csOf Q = csOf P by rw [eP]; rfl]
    unfold termOf; simp only [nt]; rfl
  refine ⟨L.inv I S.top S.nb (fun _ => ⟨by rw [eP] at hr; exact hr, by rw [eh, ei]; exact W.keeps⟩)
    ⟨fun q => ?_, fun a t n q => ?_, fun p d₁ q => ?_, fun p d₁ q => (hd p d₁ q).imp_right fun ⟨a1, a2, a3⟩ =>
      ⟨a1, a2, by rw [er, ei]; exact fn', eh ▸ W.nb, a3⟩, fun p a q => ?_, fun hd p k q => ?_⟩,
    ?_, fun T t => M.pinv B (H.procs T t), H.len⟩
  · have q : (ρ'.rid, Q.i) ∈ σ.marked := by rw [← eσ, eb] at q; exact q
    refine ⟨M.fin _ (hm q), fun T t1 t2 => ?_⟩
    rw [M.partyI B ((B.two_lt t1.1).2.2.2.1 _ t1.2) (B.two_lt t1.1).2.2.2.2]; exact M.mark _ ((I.marked _ _ q).2 T t1 t2)
  · cases q' : look σ.names a with
    | some v => rw [M.names _ _ q'] at q; exact .inl q
    | none =>
      have ea : th = a := Classical.byContradiction fun ne => by rw [e1, la_look_app, q', if_neg ne] at q; cases q
      subst ea; rw [nt] at q; cases q
      refine .inr ⟨P₃, ρ₃, W.next, W.rec3.1, by omega, s10, by rw [W.rec3.2, s2, s3]; exact M.runAt B ra, by rw [W.rec3.2, nu],
        by rw [W.rec3.2, s4]; exact fn', by rw [W.rec3.2, s2, s3, ri, tm, s12], ⟨_, _, s12, by rw [W.rec3.2, s2]; exact la'⟩, ?_⟩
      unfold Name.root; split
      · exact ⟨_, rfl, List.mem_of_getElem? (M.runs _ _ ra.2.1)⟩
      · rename_i k
        obtain ⟨_, p, d₀, a, e⟩ := co.static.kh k
        obtain ⟨v, q⟩ := Option.isSome_iff_exists.1 (B.named p d₀ a)
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, r, u1, u2⟩ := I.names _ v.1 v.2 q
        obtain ⟨n, u2⟩ := List.mem_iff_getElem?.1 u2
        exact ⟨r, by rw [← e]; unfold termOf; simp only [q]; exact u1, List.mem_of_getElem? (M.runs _ _ u2)⟩
  · rcases la_mem_upd.1 q with ⟨rfl, rfl⟩ | q
    · exact dk
    · exact M.diskOk B (I.disk p d₁ q)
  · obtain ⟨⟨d₀, u1, u2⟩, u3⟩ := I.marks p a q
    exact ⟨⟨d₀, M.ext.disk _ _ u1, u2⟩, by rw [M.idx fun a' e => by cases e; exact u2 ▸ B.named p d₀ u1]; exact M.mark _ u3⟩
  · rcases List.mem_cons.1 q with q | q
    · cases q; exact ⟨_, _, _, M.runs _ _ ra.2.1, rfl, by rw [← kl, ← g7, ← nu, ← er]; exact g9⟩
    · obtain ⟨n, r, p', a1, a2, a3⟩ := I.wrote hd p k q; exact ⟨n, r, p', M.runs _ _ a1, a2, M.ilog _ a3⟩
  · rw [← eσ, eb]
    show wroteS σ.w P (eraseD d) = erase (wroteS s P d)
    rw [H.shadow]; simp only [erase, wroteS]
    congr 1; funext p; unfold upd; split <;> rfl

theorem Last.cast {r r' hd hd' a} (h : Last c s x σ r hd a) (e : r' = r) (e' : hd' = hd) : Last c s x σ r' hd' a := by subst e e'; exact h
theorem la_names (b : Sh K) (eb : b = { σ with fin := b.fin }) {rid cs d} :
    ∀ a v, look σ.names a = some v → look (wroteσ c b P rid th cs d).names a = some v := fun a v h => by
  rw [eb]; show look (σ.names ++ _) a = _; rw [la_look_app, h]; rfl
theorem la_again {d P₃ ρ₃ A} (H : RInv c s x σ z) (W : Writes c s x σ P u ρ y th d P₃ ρ₃) (S : LPartySlot c s x σ z P u ρ.rid Q m ρ' A)
    (fn : (ρ'.rid, Q.i) ∈ σ.fin) : RInv c (wroteS s P d) x (wroteσ c σ P ρ.rid th (csOf P ++ [bare y.x.com]) d) z := by
  have I := H.inv; have B := I.toInv0.ground
  obtain ⟨sum, rc, G⟩ := W.got
  obtain ⟨dv, d1, d2, _⟩ := W.disk
  have M : Mono s x σ z (wroteS s P d) x (wroteσ c σ P ρ.rid th (csOf P ++ [bare y.x.com]) d) z :=
    { Mono.refl s x σ z with ext := wroteS_ext d, names := la_names σ rfl }
  refine la_wrote H W S rfl fn ⟨M, d1 ▸ la_base I W.core G W.round W.nb W.keeps (by rw [d1] at d2; exact d2), rfl, rfl, rfl, rfl, rfl, rfl,
    fun _ q => .inl q, fun _ q => .inl q, fun _ _ => rfl, fun A' q => ?_, ⟨rfl, rfl, fun _ _ _ => rfl⟩, .refl .., fun _ _ _ _ _ q => q⟩
    (fun _ _ q => .inl q) fun _ => fn
  rw [S.here] at q; cases q
  obtain ⟨_, cq⟩ := S.top.1.core
  have C := S.cur
  obtain ⟨cm, g1, g2⟩ := C.last fn
  have nb : Q.hd.kind ≠ .batch := by have := W.nb; rw [S.twin.rest] at this; exact this
  exact ⟨A, S.here, ⟨M.alike B C.alike (I.toInv0.says cq).rid.2.1 (B.known cq.static), C.key, C.eng, C.out, C.live,
    fun _ => ⟨cm, M.last B g1, by rw [if_neg nb] at g2 ⊢; exact g2⟩⟩, .inl rfl, .refl A⟩
theorem la_first {d P₃ ρ₃ A o L' dv} (H : RInv c s x σ z) (W : Writes c s x σ P u ρ y th d P₃ ρ₃) (S : LPartySlot c s x σ z P u ρ.rid Q m ρ' A)
    (nf : (ρ'.rid, Q.i) ∉ σ.fin) (o1 : stored Q.hd.kind (o (σ.num ρ'.rid) Q.i) dv = shareLast c Q)
    (o2 : ∀ a j, (a, j) ≠ (σ.num ρ'.rid, Q.i) → o a j = z.w.2.1.out a j) (o3 : Q.cs ≠ none → o (σ.num ρ'.rid) Q.i = Q.out)
    (St : Stp z.w.2.2.2 L' (σ.num ρ'.rid) Q.i) :
    RInv c (wroteS s P d) x (wroteσ c { σ with fin := (ρ'.rid, Q.i) :: σ.fin } P ρ.rid th (csOf P ++ [bare y.x.com]) d)
      { z with w := (wroteW c z.w.1 (σ.proc ρ'.rid Q.i) (σ.num ρ'.rid) (fun _ => σ.num ρ'.rid) A (csOf Q ++ [bare y.x.com])
        (keyLast c Q (bare y.x.com)), wroteV { z.w.2.1 with out := o } (σ.num ρ'.rid) A dv, z.w.2.2.1, L') } := by
  have I := H.inv; have B := I.toInv0.ground
  obtain ⟨sum, rc, G⟩ := W.got
  obtain ⟨dv', d1, d2, _⟩ := W.disk
  obtain ⟨_, cq⟩ := S.top.1.core
  have C := S.cur; have T := S.twin.rest
  have eh : Q.hd = P.hd := by rw [T]
  have nb : Q.hd.kind ≠ .batch := eh ▸ W.nb
  have kp : (c.U.par Q.hd).keeps Q.i := by have := W.keeps; rw [T] at this; exact this
  have em : z.w.1.disk A.p = none := C.alike.1 ▸ la_empty I.toInv0 cq (la_notOld cq.static kp nb) nf
  generalize ez : ({ z with w := (wroteW c z.w.1 (σ.proc ρ'.rid Q.i) (σ.num ρ'.rid) (fun _ => σ.num ρ'.rid) A (csOf Q ++ [bare y.x.com])
    (keyLast c Q (bare y.x.com)), wroteV { z.w.2.1 with out := o } (σ.num ρ'.rid) A dv, z.w.2.2.1, L') } : RW K) = z'
  have ne : ∀ p d₀, z.w.1.disk p = some d₀ → p ≠ A.p := fun p d₀ a e => by rw [e, em] at a; cases a
  have M : Mono s x σ z (wroteS s P d) x
      (wroteσ c { σ with fin := (ρ'.rid, Q.i) :: σ.fin } P ρ.rid th (csOf P ++ [bare y.x.com]) d) z' := by
    subst ez
    exact { Mono.refl s x σ z with
      ext := wroteS_ext d, names := la_names _ rfl, fin := fun _ a => List.mem_cons_of_mem _ a
      ptags := fun _ a => List.mem_append_right _ a
      etags := fun n R ω p t a => let ⟨ω', t', b1, b2, _⟩ := St.at a; ⟨ω', p, t', b1, fun _ q => b2 ▸ q⟩
      disk := fun p d₀ a => ⟨(av_upd_ne _ _ (ne p d₀ a)).trans a, av_upd_ne _ _ (ne p d₀ a)⟩
      ilog := fun _ a => List.mem_cons_of_mem _ a }
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := C.live nf
  have al := M.alike B C.alike (I.toInv0.says cq).rid.2.1 (B.known cq.static)
  have kd : z.w.2.1.kinds.getD (σ.num ρ'.rid) .batch = Q.hd.kind := by
    rw [I.runs.2.2.1, List.getD_eq_getElem?_getD, List.getElem?_map, (I.toInv0.runAt cq).2.1]; rfl
  refine la_wrote H W S rfl List.mem_cons_self ⟨M, d1 ▸ la_base I W.core G W.round W.nb W.keeps (by rw [d1] at d2; exact d2), rfl, rfl,
    by rw [← ez], by rw [← ez], rfl, by rw [← ez]; rfl, fun a q => (List.mem_cons.1 q).symm, fun _ q => .inl q,
    fun a q => by rw [← ez]; exact List.getElem?_set_ne (Ne.symm q), fun A' q => ?_, by rw [← ez]; exact ⟨rfl, rfl, o2⟩,
    by rw [← ez]; exact St, fun _ _ _ _ _ q => by rw [← ez] at q; exact (List.mem_cons.1 q).resolve_left nofun⟩
    (fun p d₀ q => ?_) fun q => (I.marked _ _ q).1
  · rw [S.here] at q; cases q
    refine ⟨{ A with cs := some (csOf Q ++ [bare y.x.com]), sent := .nil }, by rw [← ez]; exact la_get_set S.here,
      ⟨al.kept ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by rw [← ez]; exact C.key, ?_, fun q => by rw [← ez]; exact o3 q,
        fun v => absurd List.mem_cons_self v, fun _ => ⟨bare y.x.com, (M.last B W.last).cast S.rid eh, rfl, fun _ => l1, ?_⟩⟩,
      .inr (la_no_lau I.toInv0 cq nb), rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨ω₀, p, t, J, J', g1, g2, g3, g4, g5, g6, g7, _⟩ := C.eng
      obtain ⟨ω', t', b1, _, b3, b4, _⟩ := St.at g1
      exact ⟨ω', p, t', J, J', by rw [← ez]; exact b1, g2, b3 ▸ g3, g4, g5, g6, by rw [la_view_s g4 g6 b4]; exact g7,
        fun _ v => absurd List.mem_cons_self v⟩
    · rw [if_neg nb, ← ez]
      refine ⟨rfl, ⟨_, av_upd _ _ _, rfl, rfl, (av_upd _ _ _).trans ?_, List.mem_cons_self⟩, fun j a b => List.mem_append_left _ ?_⟩
      · show stored (z.w.2.1.kinds.getD _ _) (o _ A.i) dv = _; rw [kd, C.alike.2.2.1]; exact o1
      · rw [la_at I.toInv0 cq C.alike]; exact List.mem_map.2 ⟨j, List.mem_filter.2 ⟨a, by simpa using b⟩, rfl⟩
  · rw [← ez] at q
    by_cases e : p = A.p
    · subst e
      have q := (av_upd _ _ _).symm.trans q; cases q
      exact .inr ⟨by rw [C.alike.2.2.2.2.2.2]; funext j; simp, ⟨_, _, _, rfl⟩, C.alike.1⟩
    · exact .inl ((av_upd_ne _ _ e).symm.trans q)

end E2E.TR
