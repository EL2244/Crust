import LedgerRules.SpanHistoryDepth
import LedgerRules.SpanDeviceJoins
import LedgerRules.SpanBackEndIds
/-! One end for the recursive design with the hash signer, from raw blocks to the device, across rows. -/
set_option maxRecDepth 20000
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits CompiledCircuits.FrameRows List
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {a : Nat} {v0 : Nat → Dial} {sg : Nat → W4 → W4 → Bool} {s : St W4 (Win W4 × Ch W4)} {hon : Hon W4} {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {B : Cs W4} {dp : Nat} {D : Cs W4}
variable (k : DialOk P v0)
/-- bytes_HY with a blob store, the premise at the node's digest only -/
theorem bytes_HZ (ha : a < 64) (bl : Bytes → Bytes) {cv re L Check xs lk rr} {g : Nat → Rgy} {Vf : Nat → _} (ob : Nat × Pack W4 × Bytes → List O2) (au : Nat × Pack W4 × Bytes → _)
    (tk : ∀ t, (g t).ka = kA) (ti : ∀ q, Tied net chid (ob q))
    (h : AcceptedO (opsQuadK net chid pk Kp) P ((v0 0).h P) (famQ net chid pk Kp a k).sch L Ln Check xs ch s) :
    let o := opsQuadK net chid pk Kp; let Pt := fun t => upP P (v0 t).par; let Q := stamps Pt xs ch; let vs := viewsM o P (ch.map (Fam.mb o)); let as := (archS o P ((v0 0).h P) (famQ net chid pk Kp a k).sch (ch.map (Fam.mb o))).ancs
    let st := fun q => (ob q).flatMap (·.2.2)
    (∀ t, 2 ^ a ≤ (v0 t).r ∧ 16 < (g t).n) → (∀ q ∈ Q, nodeR o (Pt q.1) (g q.1) true (bl q.2.2) (Vf q.1) q.2.1) → NC o.H (zero o) D → (∀ j < 3 + dp, ca (emp o j) (emp o j) ∈ D) →
    (∀ t, ancsC o (Pt t) as ⊆ D ∧ filesCQuad o false (setOf (Pt t) false vs) ((Pt t).x vs.length) ⊆ D ∧ (∀ y, (setOf (Pt t) false vs y).length / 3 < 4 ^ ((v0 t).d + 1)) ∧ (Pt t).C ≤ (v0 t).m) →
    (∀ q ∈ Q, let z := digest o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) (bl q.2.2); let t := q.1; let H := outQuad (Pt t) true (v0 t).d (v0 t).m
      (∀ x ∈ ob q, GoodFrame ⟨o, cv, re, opsQuad_num _ _ _ _⟩ (Pt t) H (sg t) lk rr a 1 (g t).ka x) ∧ Links ((ob q).map (·.1)) ∧ (∃ y ∈ (ob q).map (·.1), z = Leaf.d4 y.2 169) ∧ Files o (Pt t) H (sg t) a 1 (au q) (st q) ∧
      TwoLoose o (Pt t) (v0 t).d (v0 t).m dp D vs as ((st q).flatMap (·.base)) ∧ (evH o (Pt t) q.2.1 (st q) (au q)).own o (Pt t) 4094 q.2.1 ++ (st q).flatMap (·.calls o a 1) ⊆ D) →
    (∃ q ∈ Q, LostP net chid ((g q.1).n, hdr o (g q.1) true (anc o q.2.1) (opens o (Pt q.1) q.2.1) (bl q.2.2)) (ob q)) ∨
    ∃ R0, ∀ R ≥ R0, EndY net chid pk Kp P a v0 sg ch s D vs Q (fun q => (st q).flatMap (·.base)) R ⟨k.base, k.each⟩ := by
  intro o Pt Q vs as st r c nc z f e
  refine Classical.or_iff_not_imp_left.2 fun n => bytes_GY k _ h nc z f fun q m => ?_
  have c := c q m; simp only [nodeR, Bool.and_eq_true, all_eq_true, beq_iff_eq] at c
  obtain ⟨e1, e2, ⟨y, u, e3⟩, e4, e5, e6⟩ := e q m
  have d := (derivedHeader (m := (_, _)) e1 e2 u (by rw [kx, ite_eq_right (by have := (r q.1).2; omega)]; exact digest_eq.symm.trans e3)).resolve_left fun z => n ⟨q, m, (ti q).lost (tk _) (r _).2 z⟩
  have ok : (evH o (Pt q.1) q.2.1 (st q) (au q)).Ok o (Pt q.1) _ (sg q.1) lk rr a 1 4094 q.2.1 := ⟨d.1, e4, c.1.1, by have := d.2; rwa [show Leaf.d4 _ 6 = encW _ from rfl, re.de] at this, by
    have w : word2 o (fun _ => none) = word o := by funext f; cases f <;> rfl
    simp only [evH, els2, unit2, opens, w, flatten_cons, flatten_nil, append_nil, map_map, Function.comp_def]; exact Subset.refl _, nofun⟩
  refine ⟨e5, fun s i _ z => let ⟨u, i, j⟩ := mem_flatMap.1 i; e6 (mem_append_right _ (mem_flatMap.2 ⟨u, i, mem_append_right _ (mem_flatMap.2 ⟨_, j, z⟩)⟩)), fun f i => ?_⟩
  have g := (Ev.sound (k.each q.1).1 (opsQuad_num _ _ _ _) ha ⟨(r q.1).1, (k.each _).2⟩ ok).of_nc (nc.mono e6) f i
  cases f with
  | s y => obtain ⟨w, p, hd, rs, ps, a1, a2, a3, a4⟩ | ⟨_, p, -⟩ := g
           · exact ⟨w, p, hd, rs, ps, a1, a2, e6 a3, List.Subset.trans a4 e6⟩
           · cases p
  | _ => exact g
end LedgerRules.RecursiveRows.RecursiveSoundness
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List LedgerRules.ChainCircuits.TransparentLane LedgerRules.ChainCircuits.DevicePress LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits.FrameRows
section
variable {cs : ℕ → Cfg} (h : ∀ t, (cs 0).next (cs t) = true) (A : Table W4) (sg : ℕ → W4 → W4 → Bool) (ch : List (Blk W4 × List (Mt W4))) (D : List (LedgerRules.Safe.Call W4))
  (Q : List (ℕ × Pack W4 × LedgerRules.Bytes)) (us : ℕ × Pack W4 × LedgerRules.Bytes → List (Step W4))
/-- the family whose V facts read R history rows (no node rule reads R) -/
abbrev famR (R : ℕ) := fam (cs := fun t => { cs t with K := R }) h QuadByteHash.p12
/-- DevT for units X read off the steps us (FromH); WitClean keeps the height of each signature -/
def DevH (R : ℕ) : Prop := let b := cs 0; let o := (I0 h).o; let F := famR h R; let J := b.P.x ch.length + 2; let H := H0 fun t => { cs t with K := R }
  ∃ X, (∀ u ∈ X, ∃ q ∈ Q, FromH o (F.at' q.1) b.d (cs q.1).dQuad (cs q.1).m D (viewsM o b.P (ch.map (mb o))) (us q) R q.1 u) ∧
  ∀ B Rd N ms KL (I : List (Enr W4)) (L : List (DevicePress.Rel Rd)), Tg B → (A.ok = true → Lawful o A) → (∀ ρ ∈ L, RelA h A ρ ∧ Small ρ.c) → (∀ e ∈ I, e.Ok o A KL) → (∀ x ∈ N, x.1.2.pk = x.1.1.pk o b.P ∧ x.2.au o b.d = x.1.1.au) →
    let V := fun y : W4 × W4 => ∃ t < ch.length, sg t y.1 y.2 = true; let C := clear1 F ch ++ (B ++ (finC o b.d I L ++ relC F b.d (bodies (ch.map (·.1))) J N L)); let E := C ++ X.flatMap (cl1 b.d F)
    OrBreak QuadByteHash.p12 (fun c => lanesQuad b.chid c.1 c.2) o.H (zero o) (clear2 F ch) X (cl2 F) (OrBreak ByteBridge.hash (b3in b.nt b.chid) o.H (zero o) C X (cl1 b.d F)
      (WitClean F (CompiledCircuits.SgT o b.P ch E fun t => SgQ o b.d 1 (fun y => sg t y.1 y.2) E) ch E (clear2 F ch ++ X.flatMap (cl2 F)) ∧
        Screened o b.P H b.d (Kept F A J ch ms) V J ch N L ∧ More F A b.d KL 1 V J ch N I L))
variable {h A sg ch D Q us}
attribute [local irreducible] OrBreak WitClean Screened FromH in
theorem devH {s R} (w : EndY (cs 0).nt (cs 0).chid (cs 0).chid QuadByteHash.p12 (cs 0).P (cs 0).d (fun t => (cs t).dial) sg ch s D (viewsM (I0 h).o (cs 0).P (ch.map (mb (I0 h).o))) Q us R ⟨(dials h).base, (dials h).each⟩)
    (fr : LedgerRules.Safe.Fresh ch) (ok : A.ok = true) (ti : TiedBase (famR h R) A (cs 0).d 1) : DevH h A sg ch D Q us R := w.2.imp fun _ x => ⟨x.1, fun B Rd N ms KL I L y la u io nt =>
  (x.2 (B ++ (finC (I0 h).o (cs 0).d I L ++ relC (famR h R) (cs 0).d (bodies (ch.map (·.1))) _ N L))
    (Tg_app.2 ⟨y, Tg_app.2 ⟨Tg_app.2 ⟨Tg_flat fun _ => by unfold cardC; tg, Tg_flat fun _ => by unfold SingleDevice.inC LedgerRules.Safe.noteC cmC; tg⟩, Tg_app.2 ⟨Hon.tg (scQuad (dials (cs := fun t => { cs t with K := R }) h)) _ _, Tg_flat fun _ => Tg_app.2 ⟨Tg_app.2 ⟨Tg_flat fun _ => by unfold PS.fpC; tg, Tg_flat fun _ => by unfold PS.fpC; tg⟩, Tg_app.2 ⟨Tg_flat fun _ => by tg, Tg_flat fun _ => by unfold cardC; tg⟩⟩⟩⟩⟩)
    fun _ => fr).imp (·.imp fun z => ⟨z.2, dev_words (la ok) ti
      (fun ρ m => have ⟨⟨a, b, d, e, i, j⟩, n⟩ := u ρ m; ⟨⟨a, b, fun B v z => ⟨(ti B (i v)).2.2 _ (z.trans d).symm, (ti B (i v)).2.1⟩, e, i, j⟩, n⟩) io nt
      (fun _ q => mem_append_left _ (mem_append_right _ (mem_append_right _ q))) (by show (cs 0).P.x _ < _; omega) w.1 fr
      (wit_imp (fun _ ⟨_, _, _, _, _, _, r, e, _, s⟩ p a b => (s p a b).imp fun _ v => ⟨r.length, e.length_le, v⟩) z.2)⟩)⟩
end
variable {σ τ ρ : Type} (b : Ln3 σ τ ρ) (l : List (Ln3 σ τ ρ)) (sh : TowerProofs.Rows.D → Rgy) (ex : TowerProofs.Rows.D → Ex) (m : PS W4) (cap cbLn : ℕ) (L : Lim)
/-- the registry of a row: its key is the row's pin, ka is computed, sh gives lengths, rank and top id -/
def rgy (p : TowerProofs.Rows.D) : Rgy := { sh p with key := ⟨p.a, p.b, p.c, p.d⟩, ka := kA }
/-- The table test; of a row only height, dials, pin and cap are read. NO file is tested here. -/
def recRows : Bool := (rowsOk b l ex m cap .recSig cbLn L.body && (tableOf b l ex m cap).live) && (b :: l).all fun x => let c := x.2.1.c; 2 ^ c.d ≤ c.r ∧ c.C ≤ c.m ∧ 16 < (sh x.2.1.pin).n ∧ (ex x.2.1.pin).cc = false ∧ x.2.1.cap ≤ 4095 ∧ c.age = 0 ∧ ∀ y ∈ b :: l, y.2.1.c.room ≤ wideQuad b.2.1.c.P false c.dQuad
variable {b l sh ex m cap cbLn L}
attribute [local irreducible] DevH EndY rowsOk tabOk LostP GoodFrame Files TwoLoose OrBreak BrkD nodeR digest kA LedgerRules.RecursiveRows.RecursiveSoundness.Tied in
/-- End. The node on the lane accepts raw blocks; each slot holds the digest of a stored seal that nodeR accepts under the registry of its height.
    Assumed (all of the recursive design's soundness): for each stamp, objects ob (Tied, GoodFrame, linked: a valid derivation exists; no circuit, key or signer is named), one showing the digest that the node computes, with authority files au and well-formed cache calls D0.
    Then LaneSafe and DevH, or a break: SHA-256; the finder on the named list D (BrkD); a keyed header collision or the trap's preimage (LostP); TurboSHAKE128, BLAKE3. -/
theorem span_deviceH (o : recRows b l sh ex m cap cbLn L = true) : ∃ k : tabOk b l = true, let h := tab_el k; let cs := cfg b l; let I := I0 h; let c := cs 0; let F := fam h QuadByteHash.p12; let A := tableOf b l ex m cap
    let g := fun t => rgy sh (rw b l (idx l t)).pin
    (∀ R, TiedBase (famR h R) A c.d 1) ∧ ∀ ln v0 sub must, let q := laneC b l ln v0 sub must
    ∀ Ck xs ch s (st : LedgerRules.Bytes → LedgerRules.Bytes) (Vf : ℕ → _) (sg : ℕ → _) lk rr dp D0 (ob : ℕ × Pack W4 × LedgerRules.Bytes → List O2) (au : ℕ × Pack W4 × LedgerRules.Bytes → _), AcceptedN I.o c.P (H0 cs) (schC cs) (fun _ => L) (laneNet (primL ln v0) I.o q) Ck xs ch s →
    let Q := stamps F.at' (xs.map (·.2.2)) ch; let vs := viewsM I.o c.P (ch.map (mb I.o)); let as := (archS I.o c.P (H0 cs) F.sch (ch.map (mb I.o))).ancs; let sp := fun y => (ob y).flatMap (·.2.2)
    let D := ((range (3 + dp)).map fun j => ca (emp I.o j) (emp I.o j)) ++ (ancsC I.o c.P as ++ filesCQuad I.o false (setOf c.P false vs) (c.P.x vs.length)) ++
      (Q.flatMap (fun y => (evH I.o (F.at' y.1) y.2.1 (sp y) (au y)).own I.o (F.at' y.1) 4094 y.2.1 ++ (sp y).flatMap (·.calls I.o c.d 1)) ++ D0)
    (∀ y ∈ Q, sealOk I.o (F.at' y.1) (g y.1) (Vf y.1) st y.2.1 y.2.2) → (∀ a ∈ D0, domD a) → (∀ y, LedgerRules.RecursiveRows.RecursiveSoundness.Tied c.nt c.chid (ob y)) →
    (∀ y ∈ Q, let z := digest I.o (g y.1) true (anc I.o y.2.1) (opens I.o (F.at' y.1) y.2.1) (st y.2.2).tail; let t := y.1; let H := outQuad (F.at' t) true (cs t).dQuad (cs t).m
      (∀ x ∈ ob y, GoodFrame I (F.at' t) H (sg t) lk rr c.d 1 kA x) ∧ Links ((ob y).map (·.1)) ∧ (∃ x ∈ (ob y).map (·.1), z = Leaf.d4 x.2 169) ∧ Files I.o (F.at' t) H (sg t) c.d 1 (au y) (sp y) ∧
      TwoLoose I.o (F.at' t) (cs t).dQuad (cs t).m dp D vs as ((sp y).flatMap (·.base))) →
    ∀ Sh Bx, Sm Bx → let lz := (xs.map (·.2.1)).map fun x => (cutG x).1; let BL := laneB I.o q Sh Bx (lblks I.o c.P lz ch)
    OrBreak shaW (shaIn ln) (shaH ln) (zero I.o) (BL.map toW) ([] : List Unit) (fun _ => []) (LaneSafe I.o c.P q (q.lim BL) Sh lz ch s.2.1 ∧ BrkD c.nt c.chid c.chid QuadByteHash.p12 D
      ((∃ y ∈ Q, LostP c.nt c.chid ((g y.1).n, hdr I.o (g y.1) true (anc I.o y.2.1) (opens I.o (F.at' y.1) y.2.1) (st y.2.2).tail) (ob y)) ∨
      ∃ R0, ∀ R ≥ R0, DevH h A sg ch D Q (fun y => (sp y).flatMap (·.base)) R)) := by
  obtain ⟨o, r⟩ := Bool.and_eq_true_iff.1 o; replace o := (Bool.and_eq_true_iff.1 o).1; have k := (rows_tab o).1
  refine ⟨k, ?_⟩; intro h cs I c F A g
  have r := fun t => of_decide_eq_true (all_eq_true.1 r _ (row_mem b l (idx l t)))
  have d : ∀ t, (cs t).d = c.d := fun t => (own_row k o t _ (brAt_mem t) rfl).2
  have ti : ∀ R, TiedBase (famR h R) A c.d 1 := fun _ => tied_rows k o
  refine ⟨ti, fun ln v0 sub must Ck xs ch s st Vf sg lk rr dp D0 ob au ac => ?_⟩
  intro Q vs as sp D nd wd tp e Sh Bx sx; replace ac := AcceptedN.split (F := F) ac
  refine (span_lane h br_ok (net_run _ _ _ ac.2) Sh Bx sx).imp fun v => ⟨v.2, brkD (dom_all (k := dials h) ac.1.toNode wd) fun nc => ?_⟩
  have a : c.d < 64 := Nat.lt_two_pow_self.trans_le (((r 0).1.trans (next_el h 0).2.2.2.2.2.2.2.1.le).trans (by decide))
  exact (bytes_HZ (dials h) a (fun e => (st e).tail) (cv := I.cv) (re := I.real) (lk := lk) (rr := rr) (g := g) (Vf := Vf) (sg := sg) (dp := dp) (D := D) ob au (fun _ => rfl) tp ac.1 (fun t => ⟨d t ▸ (r t).1, (r t).2.2.1⟩)
    (fun y u => (Bool.and_eq_true_iff.1 (nd y u)).2) nc (fun j u => mem_append_left _ (mem_append_left _ (mem_map_of_mem (mem_range.2 u))))
    (fun t => ⟨fun _ u => mem_append_left _ (mem_append_right _ (mem_append_left _ u)), fun _ u => mem_append_left _ (mem_append_right _ (mem_append_right _ u)), fitD (k := dials h) ac.1.toNode fun u => by rw [cfg0 k]; exact (r t).2.2.2.2.2.2 _ (row_mem b l _), (r t).2.1⟩)
    fun y u => have ⟨e1, e2, e3, e4, e5⟩ := e y u; ⟨e1, e2, e3, e4, e5, fun _ n => mem_append_right _ (mem_append_left _ (mem_flatMap.2 ⟨y, u, n⟩))⟩).imp_right
    (·.imp fun _ z R i => devH (z R i) v.1 (rows_tab o).2 (ti R))
#print axioms span_deviceH
end CompiledCircuits.Cfg
