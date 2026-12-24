import LedgerRules.HonestClassReruns
import LedgerRules.SlotTypedClosure
import LedgerRules.StrangerStepsOpen
import LedgerRules.LikeWireKey
import LedgerRules.QuadSlotGames
/-! The end theorem on the byte machine with the concrete history slot, for adversaries that write nothing. Boxes ideal. A pack that fails the pool's door (sorted by txid; under em, not empty) claims only noFact, a statement without proof. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option exponentiation.threshold 300
namespace LedgerRules.Law.EndedOrderLaw
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.PassiveSlot LedgerRules.Criterion.UnseenMerges LedgerRules.Priv LedgerRules.Sort LedgerRules.Priv.TallyMatch LedgerRules.Priv.DeliverySim List Classical MachineLibrary
variable {P : Par} {two em : Bool} {d0 m0 R : Nat}
section
variable {W : Type} [DecidableEq W] {E : Env W} {o : Ops W} {Q : W → Prop}
theorem chS (z : Closed o Q) {ch} : ClChain (c := dQuadS P two false d0 m0 R W o) Q ch ↔ ClChain (c := designQuad P two false d0 m0 R W o) Q ch :=
  forall₂_congr fun _ _ => cl_map.trans ((forall₂_congr fun _ _ => clS z).trans cl_map.symm)
theorem dutyS (z : Closed o Q) (D : Duty (designQuad P two false d0 m0 R W o) E Q) : Duty (dQuadS P two false d0 m0 R W o) E Q :=
  have pk : ∀ {l}, ClPacks (c := dQuadS P two false d0 m0 R W o) Q l → ClPacks (c := designQuad P two false d0 m0 R W o) Q l := fun h k m => (clS z).1 (h k m)
  { D with
    part := fun p dk ch q co y a b => D.part p dk ch q co y a ((chS z).1 b)
    prove := fun p dk ch pl ss hs f d t y a b e g h k => (D.prove p dk ch pl ss hs f d t y a ((chS z).1 b) e g (pk h) k).imp (clS z).2 (.imp_left fun h s m => by have := h s m; cases s <;> exact this)
    claims := fun k a => D.claims k ((clS z).1 a)
    job := fun p ch pl ss f d a => D.job p ch pl ss f d ((chS z).1 a)
    agg := fun ch op ks t y a b e => (clS z).2 (D.agg ch op ks t y ((chS z).1 a) (pk b) e)
    mkBlk := fun _ _ _ b => cl_map.2 fun k m => b k (mem_mergeSort.1 m)
    ask := fun p dk ch y pol q t x a b => D.ask p dk ch y pol q t x a ((chS z).1 b)
    serve := fun _ _ _ _ _ _ => nofun
    absorb := fun _ _ _ _ _ _ _ => cl_nil
    accept := fun _ _ _ _ _ _ _ _ _ => cl_nil }
theorem dutyV {em} (z : Q (zero o)) (D : Duty (dQuadS P two false d0 m0 R W o) E Q) : Duty (dQuadV P two false d0 m0 R em W o) E Q :=
  { D with
    claims := fun k a f m => by
      change f ∈ ite _ _ _ at m; generalize Pack.door o P em k = b at m; cases b; rotate_left; exact D.claims k a f m
      cases mem_singleton.1 m; show (dFact (noFact o P)).Cl Q
      simp only [noFact, dFact, ChainCircuits.dl, db, dn, cl_tup, cl_map, cl_cons, cl_ws, forall_mem_cons, mem_replicate, not_mem_nil, false_imp_iff, implies_true, z, cl_n, and_self, true_and, and_true]
      rintro _ ⟨_, rfl⟩; exact ⟨z, z⟩
    prove := fun p dk ch pl ss hs f d t y a b e g h k => (D.prove p dk ch pl ss hs f d t y a b e g h k).imp_right (.imp_left fun h s m => by have := h s m; cases s <;> exact this) }
end
open LedgerRules.ChainCircuits.TypedClosure in
theorem dutyP {W} [DecidableEq W] {o : Ops W} {em E} {Q : W → Prop} (z : Q (zero o)) (s : Duty (dQuadS P two false d0 m0 R W o) E Q) (cap) : Duty (node P (hQuad P two false d0 m0 R) em cap W o) E Q :=
  have pc : ∀ {y : Piece W}, DQ Q y.doc ↔ Q y.word ∧ AllQ Q y.live ∧ AllQ Q y.dead := fun {y} => by
    show DQ Q (.list [.w y.word, .n y.rank, .n y.anc, .ws y.live, .ws y.dead]) ↔ _; simp
  have id : ∀ k : Pack W, DQ Q (dPackS o P k) → AllQ Q (Doc.sortOn o.lt .w ((k.map (·.1)).map (·.m o P))) := fun k h x m => by
    obtain ⟨_, u, rfl⟩ := mem_map.1 (mem_sortOn.1 m); obtain ⟨y, v, rfl⟩ := mem_map.1 u; exact (dq_S.1 h y v).1.1
  have fs : ∀ {l}, ClPacks (c := node P (hQuad P two false d0 m0 R) em cap W o) Q l → ClPacks (c := dQuadS P two false d0 m0 R W o) Q (l.map (·.1)) := fun h =>
    forall_mem_map.2 fun k m => (dq_cons.1 (h k m)).1
  { s with
    prove := fun p dk ch x ss hs f d t z a b k g h e0 => by
      obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 e0
      have := s.prove p dk ch x ss _ f d t _ a b k g (fs h) e
      exact ⟨dq_cons.2 ⟨this.1, dq_dl.2 (forall_mem_singleton.2 (pc.2 ⟨s.coin .., id _ this.1, nofun⟩))⟩, fun s m => by have := this.2.1 s m; cases s <;> exact this, this.2.2⟩
    claims := fun k h => (dutyV (em := em) z s).claims _ (dq_cons.1 h).1
    agg := fun ch op l t z h k e0 => by
      obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 e0
      have := s.agg ch op _ t _ h (fs k) e
      refine dq_cons.2 ⟨this, dq_dl.2 fun x m => ?_⟩
      rcases ite_mem m with m | m
      · exact mem_singleton.1 m ▸ pc.2 ⟨s.coin .., id _ this, nofun⟩
      · obtain ⟨u, v, rfl⟩ := mem_map.1 (mem_sortOn.1 m)
        obtain ⟨w, a, b⟩ := mem_flatMap.1 (mem_filter.1 v).1
        have := pc.1 (dq_dl.1 (dq_cons.1 (k w ((ite_mem a).elim (fun a => a) mem_of_mem_take))).2 u b)
        exact pc.2 ⟨this.1, fun x m => this.2.1 x (mem_filter.1 m).1, fun x m => (mem_append.1 (mem_sortOn.1 m)).elim (this.2.2 x) fun m => this.2.1 x (mem_filter.1 m).1⟩
    mkBlk := fun ch l h k => s.mkBlk _ _ h (fs k)
    serve := fun _ _ _ _ _ _ e => nomatch e }
section
variable {accts roles} (hP : P.Ok) (hv : P.vt = .empty) (hl : ∀ lt, StrictTotal lt → ChainCircuits.Sound (symOps lt) P (hQuad P two false d0 m0 R))
include hP hv hl
theorem store_ok {lt} (t : StrictTotal lt) {ch : List (Blk Term)} (h : ClChain (c := dQuadS P two false d0 m0 R Term (symOps lt)) word ch) (r) :
    ∀ s ∈ (arch (symOps lt) P (hQuad P two false d0 m0 R) ch).store (symOps lt) P (hQuad P two false d0 m0 R), let k := ch.flatMap (fun b => ((dQuadS P two false d0 m0 R Term (symOps lt)).docBlk b).words) ++ r
    ∃ f x, s = .own f x ∧ can (symEnv accts roles lt) k (dWit x) = true ∧ can (symEnv accts roles lt) k (dFact f) = true ∧ ChainCircuits.R (symOps lt) P (hQuad P two false d0 m0 R) box f x = some [] := by
  intro s m k
  have kn := knows_sym (accts := accts) (roles := roles) (lt := lt)
  have q := archQ (o := symOps lt) (P := P) (Hs := hQuad P two false d0 m0 R) ((chS (two := two) (d0 := d0) (m0 := m0) (R := R) (kn.cl k)).1 fun b u x v => kn.mem k x (mem_append_left _ (mem_flatMap.2 ⟨b, u, v⟩)) (h b u x v))
  obtain ⟨i, l, rfl, a⟩ := (archOk hP (hl _ t) ch).storeQ (kn.cl k) (hQuad_pub two false d0 m0 R) q.1 q.2 s m
  exact ⟨_, _, rfl, rfl, can_iff.2 (cl_tup.2 (forall_mem_cons.2 ⟨cl_n, all_one (cl_ws.2 a)⟩)), rfl⟩
theorem duty_word {lt} (t : StrictTotal lt) : Duty (dQuadS P two false d0 m0 R Term (symOps lt)) (symEnv accts roles lt) word :=
  have k := knows_sym (accts := accts) (roles := roles) (lt := lt)
  dutyS k.good (k.duty (hQuad_pub two false d0 m0 R) (virtPub_empty hv) hP (hl _ t))
theorem open_V {em} (p : Play (dQuadV P two false d0 m0 R em) accts roles) (a : p.x.all aggE = true) : Open p := by
  rw [MachineLibrary.Open, ← reverse_reverse p.ms]; exact run_opn (fun _ _ r => ⟨fun _ _ _ => rfl, fun n m x => rs_own (store_ok hP hv hl p.ord
    ((run_clean (dutyV ((knows_sym (accts := accts) (roles := roles) (lt := p.lt)).good.num _) (duty_word hP hv hl p.ord)) r fun _ _ => trivial).nodes n m) x)⟩) p.ms.reverse (by rw [reverse_reverse]; exact p.ok) (all_reverse ▸ a)
theorem open_N {cap} (p : Play (node P (hQuad P two false d0 m0 R) em cap) accts roles) (a : p.x.all aggE = true) : Open p := by
  rw [MachineLibrary.Open, ← reverse_reverse p.ms]; exact run_opn (fun _ _ r => ⟨fun _ _ _ => rfl, fun n m x => rs_own (store_ok hP hv hl p.ord
    ((run_clean (dutyP ((knows_sym (accts := accts) (roles := roles) (lt := p.lt)).good.num _) (duty_word hP hv hl p.ord) cap) r fun _ _ => trivial).nodes n m) x)⟩) p.ms.reverse (by rw [reverse_reverse]; exact p.ok) (all_reverse ▸ a)
end
/-- the order of numbers -/
def lwK (a b : W256) : Bool := decide (a < b)
theorem lwK_ord : StrictTotal lwK := ⟨fun a => by simp [lwK], fun a b c => by simp only [lwK, decide_eq_true_eq]; exact Fin.lt_trans,
  fun a b => by simp only [lwK, decide_eq_true_eq]; exact (lt_trichotomy a b).elim (.inr <| .inl ·) (·.imp_right .inr)⟩
theorem lwK_ends (F) : Ends (opsR codeK lwK F) := fun x => by
  have a : (zero (opsR codeK lwK F)).val = 0 := by rfl
  have b : (oneQuad (val (opsR codeK lwK F))).val = 2 ^ 256 - 1 := by show (codeK.c topT).val = _; decide +kernel
  have := x.isLt; generalize zero _ = u at a ⊢; generalize oneQuad _ = v at b ⊢
  show (_ → lwK u x = true) ∧ (_ → lwK x v = true)
  simp only [lwK, decide_eq_true_eq, Fin.lt_def, Ne, Fin.ext_iff]; omega
variable {accts : List Acct} {roles : List Role} {D : Design} {mde : Mode} {B : List Ev → Bool}
theorem AnyOrd.flat {W A} [DecidableEq W] {Rd lw} {s : Strat W A} {w Sm} (h : AnyOrd D mde B accts roles) : Exp.Flat ⟨D, accts, roles, mde, B, Rd, lw, s, w, Sm⟩ :=
  ⟨fun p g => (h p (gdE_iff.1 g).1 (gdE_iff.1 g).2).2, fun p r g a k => ((h p (gdE_iff.1 g).1 (gdE_iff.1 g).2).1 r a k).imp_right fun z n => gdE_iff.2 ⟨z n, k⟩⟩
open LedgerRules.ChainCircuits.TypedClosure in
variable (P D accts roles mde B) in
/-- The adversary b requests, reads, calls and has secrets revealed, writes nothing and keeps the check; 256-bit words, a random function, the order of numbers.
    Term machine in byte order: Adv ≤ 2 M (N + 2^64 + 2) / 2^256. The code is natural (image, where strangers' steps succeed).
    Given a trace of the words compared (PREMISE), the code on bytes: Adv ≤ (4 M (N + 2^64 + 2) + 2 M' N') / 2^256. -/
def SafeWords (L : Leak) : Prop := ∀ (A : Type) (b : BAdv W256 A) w w' n M N,
  let X : Exp W256 A := ⟨D, accts, roles, mde, B, fun _ _ => False, lwK, codeK.strat b, w, SmQuad P⟩
  (∀ a ∈ accts, a.2 < 2 ^ 64) → (∀ o g ws, b o = .inl (g, ws) → g < 256 ∧ ws.length ≤ aK) → X.Quiet L (fun _ => w') →
  (∀ v, v = w ∨ v = w' → ({ X with w := v, Sm := fun _ => False } : Exp W256 A).Size codeK.c n M N) →
  X.Adv w' L codeK n M (N + (2 ^ 64 + 2)) (fun _ => 0) ∧ (Prog D ∧ ∀ p : X.Pl, p.x.all aggE = true → MachineLibrary.Open p) ∧ ∀ Ex Ex' J M' N',
    ∃ U0 : Finset Term, ∀ U, U0 ⊆ U → X.Trace codeK Ex J n M' N' U → (X.other w').Trace codeK Ex' J n M' N' U →
      X.AdvB w' L codeK b n U (4 * (M * (N + (2 ^ 64 + 2))) + 2 * (M' * N'))
theorem machine_of {L} (d : P.QuadOk two false d0 m0 R) (e0 : D = dQuadV P two false d0 m0 R em ∨ D = node P (hQuad P two false d0 m0 R) em none) (wi : ∀ W [DecidableEq W] o, Wire (D W o))
    (nd : ∀ x, B x = true → noDisk x = true) (lc : Loc D accts roles mde B fun _ _ => False) (cnt : CountAt D mde B L accts roles) (wh : WholeAt D mde B L accts roles)
    (fl : ∀ A lw s w, Exp.Flat (⟨D, accts, roles, mde, B, fun _ _ => False, lw, s, w, SmQuad P⟩ : Exp W256 A)) : SafeWords P accts roles D mde B L := by
  intro A b w w' n M N X ac hb q sz
  have sd := fun lt (t : StrictTotal lt) => (hQuad_plaw d.ok d.start).sound (symOps lt) (Safe.ord_of t) (numInj_sym _)
  have e : InFamily P two false d0 m0 R D := ⟨em, e0.imp_right (⟨_, ·⟩)⟩
  have ok : X.Ok := ⟨fun _ => wi .., lc, rdOk_nil, lwK_ord, smQuad_cst⟩
  have b0 : X.Byte codeK n M _ := byte_Q (w := w) d.ok d.live.vt sd ac nd e b hb (sz w (.inl rfl)); have b1 : (X.other w').Byte codeK n M _ := byte_Q (w := w') d.ok d.live.vt sd ac nd e b hb (sz w' (.inr rfl))
  have sy : ∀ r, X.Check L (fun _ => w') r ↔ (X.other w').Check L (fun _ => X.w) r := fun r =>
    ⟨fun ⟨p, q, x, y, z⟩ => ⟨q, p, y, x, Obs.Iso.symm z⟩, fun ⟨p, q, x, y, z⟩ => ⟨q, p, y, x, Obs.Iso.symm z⟩⟩
  have q' : (X.other w').Quiet L fun _ => X.w := ⟨(sy _).1 q.1, fun o h => by have := q.2 o ((sy _).2 h); simp only [sy] at this; exact this⟩
  have r0 := Exp.quiet_run ok (fun _ _ => id) (fl ..) q; have r1 := Exp.quiet_run (ok.other w') (fun _ _ => id) (fl ..) q'
  have ad := Exp.bytes_quiet ok cnt b0 b1 (fun _ _ => id) (fl ..) wh q
  refine ⟨ad, ⟨?_, fun p this => ?_⟩, fun Ex Ex' J M' N' => ?_⟩
  · have := progsQuad d.live.vt two false d0 m0 R; rcases e0 with rfl | rfl; exact this.2.1 _; exact this.2.2 _ _
  · rcases e0 with rfl | rfl; exact open_V d.ok d.live.vt sd p this; exact open_N d.ok d.live.vt sd p this
  exact Exp.code0 lwK_ends ok (wi _) rfl b0 b1 (fun l k => let ⟨t, p, u, s, _⟩ := r0 l k; ⟨t, p, u, s.2.1⟩) (fun l k => let ⟨t, p, u, s, _⟩ := r1 l k; ⟨t, p, u, s.2.1⟩) ad
variable (h : P.QuadOk two false d0 m0 R) [fl : Flo P (hQuad P two false d0 m0 R)] (em mde accts roles)
include h
theorem machine_tw {L} (s : ∀ x, B x = true → inPool (dialOf P two R) x = true)
    (hk : ∀ C x y, B x = true → B y = true → x.map PostAnswers.hbit = y.map PostAnswers.hbit → LeakEq (L C x) (L C y) → HK (dialOf P two R) C x y) :
    SafeWords P accts roles (dQuadV P two false d0 m0 R em) mde (cook em B) L ∧ SafeWords P accts roles (node P (hQuad P two false d0 m0 R) em none) mde (chain roles (cook em B)) L := by
  have an := @Bool.and_eq_true_iff
  have k := (QuadSorting.honest em h mde accts roles (.inl rfl) s hk).2
  let _ : BuiltQuadSlot.Dm := ⟨d0, m0⟩
  have dl : ∀ lt, StrictTotal lt → ends lt → QuadFileSlot.Dials (dialOf P two R) lt P two R := fun lt t e => by
    have := (hQuad_start h.start).1; have := h.live.win; have : 2 ^ 24 ≤ life (QuadFileSlot.cD lt P two R) := fl.life; have : _ ∧ Ends (symOps lt) := ⟨h.start, e⟩
    constructor <;> first | assumption | repeat' constructor
  have t : Tw P (hQuad P two false d0 m0 R) mde B := Criterion.PlanWorlds.twQuad h (dial_ok h.ok h.live.vt R) dl (fun x b => (an.1 (s x b)).1) fun x b => .inr (an.1 (s x b)).2
  have d : Dl P (hQuad P two false d0 m0 R) := ⟨h.ok, h.live.vt, hQuad_plaw h.ok h.start, TwoOrders.BlindTight.TagSlotCore.llQuad ..⟩
  have nd : ∀ x, cook em B x = true → noDisk x = true := fun x b => calm_disk (t.cls x (an.1 b).1)
  have wv : ∀ W [DecidableEq W] o, Wire (dQuadV P two false d0 m0 R em W o) := fun W _ o => Safe.X.wireS (designQuad_wire (W := W) (o := o) (P := P) (two := two) (cv := false) (d := d0) (m := m0) (R := R))
  exact ⟨machine_of h (.inl rfl) (wv) nd ((loc_V em accts roles d t.cls).loc mde) (count_of k.1.1.2 fun p q g a e => ((any_V em accts roles mde d t p (gdE_iff.1 g).1 (gdE_iff.1 g).2).1 q a e).1) k.1.2 fun _ _ _ _ => (any_V em accts roles mde d t).flat,
    machine_of h (.inr rfl) (fun W _ o => Safe.X.wireP (wv W o) _) (fun x b => nd x (an.1 b).1) ((loc_N em accts roles d t.cls).loc mde) (count_of k.2.1.2 fun p q g a e => ((any_N em accts roles mde d t p (gdE_iff.1 g).1 (gdE_iff.1 g).2).1 q a e).1) k.2.2 fun _ _ _ _ => (any_N em accts roles mde d t).flat⟩
/-- at the design's leak, and, when P.own = false, at L0 on the class of QuadSorting.exact; the node for coalitions shown no pool pack -/
theorem quiet_Q (dc) : let g := dialOf P two R
    let S B L := SafeWords P accts roles (dQuadV P two false d0 m0 R em) mde (cook em B) L ∧ SafeWords P accts roles (node P (hQuad P two false d0 m0 R) em none) mde (chain roles (cook em B)) L
    S (inPool g) (leakK g) ∧
    (P.own = false → S (fun x => inPool g x && decl g dc x && pAll g dc x.reverse && AllowedLeakage.rounded dc x) (leakBaseD dc)) := by
  intro g S; have an := @Bool.and_eq_true_iff; have mx := P.MAX.toNat_lt
  exact ⟨machine_tw em accts roles mde h (fun _ => id) fun _ _ _ _ _ _ => kk_of_iso ⟨rfl, rfl, fun _ => rfl⟩,
    fun ow => machine_tw em accts roles mde h (fun _ b => (an.1 (an.1 (an.1 b).1).1).1) fun C x y p q n l =>
      hk_of_A ⟨rfl, rfl, fun _ => rfl⟩ (cor_of_decl mx ow (an.1 (an.1 (an.1 p).1).1).2) (cor_of_decl mx ow (an.1 (an.1 (an.1 q).1).1).2) n
        (plain_of_decl mx ow (an.1 (an.1 (an.1 p).1).1).2 (an.1 (an.1 p).1).2) (plain_of_decl mx ow (an.1 (an.1 (an.1 q).1).1).2 (an.1 (an.1 q).1).2)
        (by rw [AllowedLeakage.round_eq (an.1 p).2, AllowedLeakage.round_eq (an.1 q).2]; exact l)⟩
omit h fl in
example : dQuadV P two false d0 m0 R em = QuadSorting.designQuadV P two d0 m0 R em := rfl
end LedgerRules.Law.EndedOrderLaw
#print axioms LedgerRules.Law.EndedOrderLaw.quiet_Q
