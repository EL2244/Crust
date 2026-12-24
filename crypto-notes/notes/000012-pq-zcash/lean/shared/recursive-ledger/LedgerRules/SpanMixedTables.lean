import LedgerRules.SpanMixedFloors
import LedgerRules.SpanCheckRow
import LedgerRules.SpanDeviceIdleRows
/-! One end for tables that mix seals, towers (spread S, tested) and recursive rows (the hash-signer registry, extractor assumed), from raw blocks to the device. -/
set_option maxRecDepth 20000
set_option linter.deprecated false
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List LedgerRules.ChainCircuits.TransparentLane LedgerRules.ChainCircuits.DevicePress LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits.FrameRows TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
section
variable (cs : ℕ → Cfg) (cy : ℕ → Bool)
/-- V facts of recursive heights read R history rows (no node rule reads K) -/
abbrev csX (R t : ℕ) : Cfg := { cs t with K := if cy t then R else (cs t).K }
variable {cs} (h : ∀ t, (cs 0).next (cs t) = true)
abbrev famK (R : ℕ) := fam (cs := csX cs cy R) h QuadByteHash.p12
/-- authority: the quorum of r rows at recursive heights, the box (met under SgQ by the spread rows) elsewhere -/
abbrev famX (R : ℕ) : Fam (I0 h).o (cs 0).P (H0 (csX cs cy R)) := { famK cy h R with Au := fun t => if cy t then quorum (cs t).r (cs 0).d else box }
variable (A : Table W4) (sg : ℕ → W4 → W4 → Bool) (ch : List (Blk W4 × List (Mt W4))) (D : List (LedgerRules.Safe.Call W4)) (Q : List (ℕ × Pack W4 × LedgerRules.Bytes)) (us : ℕ × Pack W4 × LedgerRules.Bytes → List (Step W4)) (Z : ℕ → Ut)
/-- SafeT, DevT and DevH in one: units of Z at the tested heights, units Y read off the steps us at the recursive ones; in WitClean and Own each signature is under the verifier of the block that holds the txid; Safe, Screened, More take the union U -/
def DevX (R : ℕ) : Prop := let b := cs 0; let I := I0 h; let o := I.o; let F := famK cy h R; let G := famX cy h R; let J := b.P.x ch.length + 2
  (∀ l r, l :: r <:+ ch → ∀ y ∈ l.1.flatten, y.1.branch = (cs r.length).P.branch) ∧ ∃ B ⊆ liftS (I := I) (fam h QuadByteHash.p12) ch, B.length ≤ (b.lgE + 4) * cellsN ch ∧
  ∃ Y : List (Ub W4), (∀ u ∈ Y, ∃ q ∈ Q, FromH o (F.at' q.1) b.d (cs q.1).dQuad (cs q.1).m D (viewsM o b.P (ch.map (mb o))) (us q) R q.1 u) ∧
  let X := (((range ch.length).filter (!cy ·)).flatMap fun t => (Z t).map (t, ·.1)).map .inl ++ Y.map .inr
  let f := Sum.elim (cs1 (I := I) F (fun t => (cs t).r) b.d) (cl1 b.d F); let g := Sum.elim (cs2 (I := I) F) (cl2 F)
  let V := fun t (y : W4 × W4) => if cy t then sg t y.1 y.2 = true else ∃ z ∈ Z t, ∃ σ ∈ z.2, (cs t).Ver σ y; let U := fun y => ∃ t < ch.length, V t y
  ((∀ c ∈ clear2 F ch, WfQuad c.1 c.2) ∧ ∀ x ∈ X, ∀ c ∈ g x, WfQuad c.1 c.2) ∧ ∀ B' (hon : Hon W4), B ⊆ B' → Tg B' → hon.Ok b.d F →
    let C := clear1 F ch ++ (stmtC (o := o) F.at' (fun _ => {}) ch ++ B' ++ hon.calls b.d F J); let E := C ++ X.flatMap f; let H := H0 (csX cs cy R)
    OrBreak QuadByteHash.p12 (fun c => lanesQuad b.chid c.1 c.2) o.H (zero o) (clear2 F ch) X g (OrBreak ByteBridge.hash (b3in b.nt b.chid) o.H (zero o) C X f
      ((WitClean G (CompiledCircuits.SgT o b.P ch E fun t => SgQ o b.d 1 (V t) E) ch E (clear2 F ch ++ X.flatMap g) ∧ hon.Safe o b.P H b.d U J ch ∧ Own o b.P H ch hon V J) ∧
        ∀ Rd N ms KL (En : List (Enr W4)) (L : List (DevicePress.Rel Rd)), finC o b.d En L ++ relC F b.d (bodies (ch.map (·.1))) J N L ⊆ B' → (A.ok = true → Lawful o A) → (∀ ρ ∈ L, RelA h A ρ ∧ Small ρ.c) → (∀ e ∈ En, e.Ok o A KL) →
          (∀ x ∈ N, x.1.2.pk = x.1.1.pk o b.P ∧ x.2.au o b.d = x.1.1.au) → Screened o b.P H b.d (Kept F A J ch ms) U J ch N L ∧ More G A b.d KL 1 U J ch N En L))
variable {cy h A sg ch D Q us Z}
/-- the devices' calls may stand in B' -/
theorem dev_tg {R bs J N Rd En} {L : List (DevicePress.Rel Rd)} : Tg (finC (I0 h).o (cs 0).d En L ++ relC (famK cy h R) (cs 0).d bs J N L) :=
  Tg_app.2 ⟨Tg_app.2 ⟨Tg_flat fun _ => by unfold cardC; tg, Tg_flat fun _ => by unfold SingleDevice.inC LedgerRules.Safe.noteC cmC; tg⟩, Tg_app.2 ⟨Hon.tg (scQuad (dials (cs := csX cs cy R) h)) _ _, Tg_flat fun _ =>
    Tg_app.2 ⟨Tg_app.2 ⟨Tg_flat fun _ => by unfold PS.fpC; tg, Tg_flat fun _ => by unfold PS.fpC; tg⟩, Tg_app.2 ⟨Tg_flat fun _ => by tg, Tg_flat fun _ => by unfold cardC; tg⟩⟩⟩⟩
theorem uok_eq {c c' : Cfg} (e : c' = c) {n n' y u s} (a : UOkS (c.instQ n c.chid QuadByteHash.p12) c.P c.Hs c.G c.r c.d y u s) : UOkS (c'.instQ n' c'.chid QuadByteHash.p12) c'.P c'.Hs c'.G c'.r c'.d y u s := by subst e; exact a
theorem lifted_imp {o : LedgerRules.Ops W4} {P D e e' b a k} (i : ∀ z, e z → e' z) (x : Lifted o P D e b a k) : Lifted o P D e' b a k := x.imp fun _ => .imp fun _ ⟨p, q, r, s⟩ => ⟨p, q, r, i _ s⟩
attribute [local irreducible] UOkS OrBreak WitClean RS Ver Screened Hon.Safe Own FromH Owed LedgerRules.Safe.AllTrue Backed Lifted in
/-- The floor -/
theorem floorMain {L Lb Ck ls s Ak dp} {As : ℕ → List Ask} (a : AccS (I0 h) (cs 0).P (H0 cs) (schC cs) L Lb Ck ls ch s Ak) (i : ∀ q ∈ Ak, q.2 ∈ As q.1)
    (u : ∀ t < ch.length, cy t = false → (cs t).UnitsS (next_el h t).2.1 (As t) (Z t)) (fr : LedgerRules.Safe.Fresh ch) (ok : A.ok = true) (ti : ∀ R, TiedBase (famX cy h R) A (cs 0).d 1)
    (qc : ∀ q ∈ Q, cy q.1 = true) (cv : ∀ l r, l :: r <:+ ch → cy r.length → ∀ p ∈ l.1, ∃ e, (r.length, p, e) ∈ Q) {as} : let o := (I0 h).o; let Pt := (fam h QuadByteHash.p12).at'; let vs := viewsM o (cs 0).P (ch.map (mb o))
    (Q ≠ [] → NC o.H (zero o) D) → (∀ q ∈ Q, let t := q.1; Ctx o (Pt t) (cs t).dQuad (cs t).m dp D vs as ∧ (∀ y ∈ q.2.1, Can o (Pt t) as y.2.2) ∧ Owed o (Pt t) (sg t) (cs 0).d (cs t).r (cs t).dQuad (cs t).m dp D vs as (us q) q.2.1) →
    ∃ R0, ∀ R ≥ R0, DevX cy h A sg ch D Q us Z R := by
  intro o Pt vs nc ow
  have ⟨a1, a2, _⟩ := AccS.node (I := I0 h) (F := fam h QuadByteHash.p12) a
  refine (heldX (v0 := fun t => (cs t).dial) (a := (cs 0).d) (sg := sg) us nc ow).imp fun R0 hx R le => ?_
  have k := dials (cs := csX cs cy R) h
  obtain ⟨Y, p, bk⟩ := hx R le (fun t => if cy t then R else (cs t).K) k fun q m => if_pos (qc q m)
  generalize eX : (((range ch.length).filter (!cy ·)).flatMap fun t => (Z t).map (t, ·.1)) = X
  have mX : ∀ t < ch.length, cy t = false → ∀ z ∈ Z t, (t, z.1) ∈ X := fun t l c z m => eX ▸ mem_flatMap.2 ⟨t, mem_filter.2 ⟨mem_range.2 l, by simp [c]⟩, mem_map_of_mem m⟩
  let V := fun t (y : W4 × W4) => if cy t then sg t y.1 y.2 = true else ∃ z ∈ Z t, ∃ σ ∈ z.2, (cs t).Ver σ y
  have tr : ∀ x ∈ X, (∀ i l, x.2.1 ≠ .d i l) ∧ ∃ l, RS o ((famK cy h R).at' x.1) (upH (H0 (csX cs cy R)) ((famK cy h R).h x.1)) (cs x.1).r (cs 0).d 1 x.2.1 x.2.2 = some l ∧ ∀ y ∈ l, V x.1 y := by
    subst eX; refine forall_mem_flatMap.2 fun t m => forall_mem_map.2 fun z v => ?_
    obtain ⟨m, c⟩ := mem_filter.1 m; replace c : cy t = false := by simpa using c
    have e : csX cs cy R t = cs t := by simp only [csX, c]; rfl
    obtain ⟨_, w⟩ := (u t (mem_range.1 m) c).1 z v; obtain ⟨-, n, l, q, w⟩ := unitS (cs := csX cs cy R) h (uok_eq e w)
    exact ⟨n, l, q, fun y j => (if_neg (by simp [c])).mpr ⟨z, v, e ▸ w y j⟩⟩
  have a3 := a2.mono (d := fun t => HasTop (I0 h) fun _ y => cy t = false → ∃ v, (t, v) ∈ X ∧ v.1.item o = decW y) fun t q ⟨e, m⟩ => by
    cases c : cy t; swap; exact fun _ _ => ⟨nofun, .inl nofun⟩
    exact (((u t (a1 _ m).2 c).2 _ (i _ m)).mono fun _ _ ⟨z, v, w⟩ _ => ⟨z.1, mX t (a1 _ m).2 c z v, (unitS h w).1⟩).ops (by
      have e := (next_el h t).2.2.2.2.2; show opsQuadK _ _ _ _ = opsQuadK _ _ _ _; rw [e.2.1, e.1])
  obtain ⟨B, b1, b2, b3⟩ := a3.led
  have nd : NodeO o (cs 0).P (H0 (csX cs cy R)) (famK cy h R).sch lane_ ch s.1 := (node_re (G := H0 (csX cs cy R)) (c := (fam h QuadByteHash.p12).sch) (c' := (famK cy h R).sch) (fun _ => rfl) a3.toO :)
  have tY : LedgerRules.Safe.AllTrue (famK cy h R) (fun _ => True) Y := by unfold LedgerRules.Safe.AllTrue at p ⊢; exact fun t y m x i => ((p _ m).1 t y (.head _) x i).imp fun _ z => ⟨z.1, fun _ _ => trivial⟩
  refine ⟨a3.branch, B, b1, b2, Y, fun y m => (p y m).2, ?_⟩
  rw [eX]; intro X' f g _ _
  have w6 : ∀ x ∈ X', ∀ c ∈ g x, WfQuad c.1 c.2 := forall_mem_append.2 ⟨forall_mem_map.2 fun x m c q => by
    obtain ⟨-, _, g, -⟩ := tr x m; obtain ⟨_, g⟩ := rs_bare g
    obtain ⟨hr, e, ps, rs, ok, q⟩ := slot_ok ((famK cy h R).ok x.1) g q
    exact rows_wf (P := upP _ (cs x.1).dial.par) (d := (cs x.1).dial.d) (m := (cs x.1).dial.m) (hr := hr) (x := e) (ps := ps) (rs := rs) (k.each x.1).1 ok c q, forall_mem_map.2 (rowsWf k tY)⟩
  refine ⟨⟨filesQuad k nd, w6⟩, ?_⟩; intro B' hon sb tb ho C E _
  have sE : ∀ x ∈ X', f x ⊆ E ∧ g x ⊆ clear2 (famK cy h R) ch ++ X'.flatMap g := fun x m => ⟨fun _ q => mem_append_right _ (mem_flatMap.2 ⟨x, m, q⟩), fun _ q => mem_append_right _ (mem_flatMap.2 ⟨x, m, q⟩)⟩
  have s1 := fun x (m : x ∈ X) => sE (.inl x) (mem_append_left _ (mem_map_of_mem m)); have s2 := fun x (m : x ∈ Y) => sE (.inr x) (mem_append_right _ (mem_map_of_mem m))
  refine (node_break (F := famX cy h R) (X := X') (cl := f) (cl2 := g) k.base.1 (LedgerRules.Safe.readsQuad ..)
    (Tg_app.2 ⟨Tg_app.2 ⟨stmtC_tg _ _ _, tb⟩, Hon.tg (scQuad k) _ _⟩)
    (fun | .inl x, _ => Tg_app.2 ⟨Tg_app.2 ⟨factC_tg _, witC_tg (scQuad k x.1) _⟩, spTg _⟩ | .inr x, _ => tgCl k x) (filesQuad k nd)
    w6 nd fun ne => ⟨fr, fun l t e y my w mw => ?_⟩).imp (·.imp fun z => ⟨safe_own (F := famX cy h R) ho (fun _ q => mem_append_left _ (mem_append_right _ (mem_append_right _ q))) (by show (cs 0).P.x _ < _; omega) z,
      fun Rd N ms KL En L dc la rl io nt => dev_words (la ok) (ti R)
      (fun ρ m => have ⟨⟨a, b, d, e, i, j⟩, n⟩ := rl ρ m; ⟨⟨a, b, fun B v z => ⟨(ti R B (i v)).2.2 _ (z.trans d).symm, (ti R B (i v)).2.1⟩, e, i, j⟩, n⟩) io nt
      (fun _ q => mem_append_left _ (mem_append_right _ (mem_append_left _ (mem_append_right _ (dc q))))) (by show (cs 0).P.x _ < _; omega) nd.split.1 fr
      (wit_imp (fun _ ⟨_, _, _, _, _, _, r, e, _, s⟩ p a b => (s p a b).imp fun _ v => ⟨r.length, e.length_le, v⟩) z)⟩)
  show ∃ v, True1 _ _ _ (if cy t.length then _ else _) _ _ ∧ _
  cases c : cy t.length
  · exact blkS (I := I0 h) (F := famK cy h R) (V := V) (r := fun t => (cs t).r) ((next_el h _).2.2.2.2.2.2.2.1.trans (by decide)) e my (NodeO.short (F := famK cy h R) nd l (e.subset (.head _)) y my) ne tr s1
      (fun _ q => mem_append_left _ (mem_append_right _ (mem_append_left _ (mem_append_left _ q))))
      (fun j n => lifted_imp (fun _ z => ⟨z.1 c, z.2 c⟩) (b3 E (fun _ q => mem_append_left _ (mem_append_right _ (mem_append_left _ (mem_append_right _ (sb q))))) l t e y my j n)) w mw
  · obtain ⟨p', j, m'⟩ := mem_flatten.1 my; obtain ⟨_, j⟩ := cv l t e c p' j
    exact blkY (sg := sg) (V := V) k ne (fun x m => (p x m).1) (fun _ z => (if_pos c).mpr z) (fun _ q => have ⟨x, m, q⟩ := mem_flatMap.1 q; (s2 x m).1 q) (fun _ q => have ⟨x, m, q⟩ := mem_flatMap.1 q; (s2 x m).2 q) e my mw
      (bk _ j w (mem_flatMap.2 ⟨y, m', mw⟩))
/-- R is idle in Screened and Kept: they are those of the node's own family -/
theorem screened_X {R J ms d V N Rd} {L : List (DevicePress.Rel Rd)} (s : Screened (I0 h).o (cs 0).P (H0 (csX cs cy R)) d (Kept (famK cy h R) A J ch ms) V J ch N L) :
    Screened (I0 h).o (cs 0).P (H0 cs) d (Kept (fam h QuadByteHash.p12) A J ch ms) V J ch N L := by
  have e : ∀ l, archS (I0 h).o (cs 0).P (H0 (csX cs cy R)) (famK cy h R).sch l = archS (I0 h).o (cs 0).P (H0 cs) (fam h QuadByteHash.p12).sch l :=
    (arch_re (o := (I0 h).o) (P := (cs 0).P) (Hs := H0 cs) (G := H0 (csX cs cy R)) (c := (fam h QuadByteHash.p12).sch) (c' := (famK cy h R).sch) (fun _ => rfl) :)
  have k : Kept (famK cy h R) A J ch ms = Kept (fam h QuadByteHash.p12) A J ch ms := by funext au vr g; unfold Kept; dsimp only; erw [e]; rfl
  exact k ▸ s
end
variable {σ τ ρ : Type} (b : Ln3 σ τ ρ) (l : List (Ln3 σ τ ρ)) (g : TowerProofs.Rows.D → Option Crt) (sh : TowerProofs.Rows.D → Rgy) (ex : TowerProofs.Rows.D → Ex) (m : PS W4) (cap cbLn : ℕ) (L : Lim)
def isC (x : Ln3 σ τ ρ) : Bool := (ex x.2.1.pin).au = .recSig
/-- tabOk, but r may fall (Table.ok tests tmax); a tested row after a recursive row starts while a full cell of notes from epoch 0 fits its rows -/
def tabX : Bool := (b.1 = 0 && (b :: l).Pairwise fun x y => follows (x.1, { x.2.1.c with r := 1 }) (y.1, y.2.1.c) ∧ (isC ex x ∧ !isC ex y → y.2.1.c.C * (y.2.1.c.P.x y.1 + 1) ≤ y.2.1.c.K)) &&
  (b :: l).all fun x => b.2.1.c.next x.2.1.c && LedgerRules.ChainCircuits.start x.2.1.c.P x.2.1.c.Hs
/-- the records: a row is a recursive row (NO file is tested; the files of every row's blocks fit its depth) or names the spread file; no cc row -/
def rowsX : Bool := (tabX b l ex && ((tableOf b l ex m cap).ok && (tableOf b l ex m cap).live)) && (b :: l).all fun x => let c := x.2.1.c
  (c.exOk (if isC ex x then .recSig else .spread) cbLn L.body (ex x.2.1.pin) && !(ex x.2.1.pin).cc) &&
    (!isC ex x || decide ((2 ^ c.d ≤ c.r ∧ c.C ≤ c.m ∧ 16 < (sh x.2.1.pin).n) ∧ x.2.1.cap ≤ 4095 ∧ c.age = 0 ∧ ∀ y ∈ b :: l, y.2.1.c.room ≤ wideQuad b.2.1.c.P false c.dQuad))
/-- The test: the records, and the release test of every row that is no recursive row -/
def mixX : Bool := rowsX b l sh ex m cap cbLn L && ((b :: l).map fun x => Task.spawn (prio := .dedicated) fun _ => isC ex x || okKS x (g x.2.1.pin)).all (·.get)
variable {b l g sh ex m cap cbLn L}
theorem cfgX (o : tabX b l ex = true) : cfg b l 0 = b.2.1.c := by
  simp only [tabX, Bool.and_eq_true, decide_eq_true_eq, pairwise_cons, follows] at o
  rw [cfg, idx, countP_eq_zero.2 fun x m => by have := (o.1.2.1 x m).1; simp only [decide_eq_true_eq]; omega]; rfl
theorem tab_ex (o : tabX b l ex = true) (t) : (cfg b l 0).next (cfg b l t) = true := by
  rw [cfgX o]; exact (Bool.and_eq_true_iff.1 (all_eq_true.1 (Bool.and_eq_true_iff.1 o).2 _ (row_mem b l (idx l t)))).1
theorem tiedX (k : tabX b l ex = true) (o : (tableOf b l ex m cap).ok = true) : TiedBase (fam (tab_ex k) QuadByteHash.p12) (tableOf b l ex m cap) (cfg b l 0).d 1 := fun B v => by
  have y := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 o).1).2
  simp only [Table.ok, Bool.and_eq_true, all_eq_true, beq_iff_eq] at o
  have z := (o.2.1.1.1.1 B v _ (brAt_mem 0)).1.1.1.1.1
  refine ⟨z.1, z.2, fun t e => ?_⟩
  have p := find_own y v; rw [← e] at p
  cases p.symm.trans (find_own y (brAt_mem t)); exact (next_el (tab_ex k) t).2.2.1.symm
attribute [local irreducible] DevX NestKS GivesKS okKS ckK UnitsS tabX BrkD LostP FrameRows.GoodFrame Files TwoLoose OrBreak nodeR kA LedgerRules.RecursiveRows.RecursiveSoundness.Tied Owed Table.ok Table.live in
/-- End. The node (checkRow at the record of the height, the lane) asks Ck, at least ckK, on tested rows, and sealOk under the row's registry on recursive rows; st = the blob behind a slot.
    Tested rows: digest = pin, rare steps, named logs (GivesKS). Recursive rows: assumed, a valid derivation with well-formed cache calls D0 and authority rows passing sg (no circuit or signer is named), at the node's digest, for the stamps of those heights only (the proof holds for any Vf). The assumption stands beside NC D, so that a join can discharge it there. -/
theorem span_mixX (o : mixX b l g sh ex m cap cbLn L = true) : ∃ k : tabX b l ex = true, let h := tab_ex k; let cs := cfg b l; let W := rw b l; let I := I0 h; let c := cs 0; let F := fam h QuadByteHash.p12; let A := tableOf b l ex m cap
    let kc := fun r => isC ex ((b :: l).getD r b); let cy := fun t => kc (idx l t); let gy := fun t => rgy sh (W (idx l t)).pin
    (∀ R, TiedBase (famX cy h R) A c.d 1) ∧ ∃ (n : ∀ r, (W r).c.ts = 1) (Dn : ℕ → _), (∀ r, kc r = false → TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB (W r).m = (W r).pin ∧ GivesKS ((b :: l).getD r b) (n r) (Dn r) (g (W r).pin)) ∧
    ∀ ptr pa (st : LedgerRules.Bytes → LedgerRules.Bytes) (Ck : ℕ → Ask → Bool) (Vf : ℕ → _), (∀ t q, let r := W (idx l t); cy t = false → Ck t q = true → ckK ptr pa st r.cap r.m (g r.pin).isSome q = true) →
    ∀ ln v0 sub must, let q := laneC b l ln v0 sub must
    ∀ ls ch s Ak Q0, AccX I c.P (H0 cs) (schC cs) (brAt b l ex) (fun _ => L) (laneNet (primL ln v0) I.o q) Ck (fun t y => !cy t || sealOk I.o (cs t).P (gy t) (Vf t) st y.1 y.2) ls ch s Ak Q0 →
    ∀ (sg : ℕ → _) lk rr dp D0 (ob : ℕ × Pack W4 × LedgerRules.Bytes → List O2) (au : ℕ × Pack W4 × LedgerRules.Bytes → _),
    let Q := Q0.filter (cy ·.1); let vs := viewsM I.o c.P (ch.map (mb I.o)); let as := (archS I.o c.P (H0 cs) F.sch (ch.map (mb I.o))).ancs; let sp := fun y => (ob y).flatMap (·.2.2)
    let D := ((range (3 + dp)).map fun j => ca (emp I.o j) (emp I.o j)) ++ (ancsC I.o c.P as ++ filesCQuad I.o false (setOf c.P false vs) (c.P.x vs.length)) ++
      (Q.flatMap (fun y => (evH I.o (F.at' y.1) y.2.1 (sp y) (au y)).own I.o (F.at' y.1) 4094 y.2.1 ++ (sp y).flatMap (·.calls I.o c.d 1)) ++ D0)
    (∀ a ∈ D0, domD a) → ∀ Sh Bx, Sm Bx → let lz := ls.map fun x => (cutG x).1; let BL := laneB I.o q Sh Bx (lblks I.o c.P lz ch); let As := fun r => (Ak.filter (idx l ·.1 = r)).map (·.2)
    OrBreak shaW (shaIn ln) (shaH ln) (zero I.o) (BL.map toW) ([] : List Unit) (fun _ => []) (LaneSafe I.o c.P q (q.lim BL) Sh lz ch s.2.1 ∧ BrkD c.nt c.chid c.chid QuadByteHash.p12 (if Q = [] then [] else D) ((Q ≠ [] → NC I.o.H (zero I.o) D) ∧ (
      (∀ y ∈ Q, LedgerRules.RecursiveRows.RecursiveSoundness.Tied c.nt c.chid (ob y) ∧
      let t := y.1; let H := outQuad (F.at' t) true (cs t).dQuad (cs t).m
      (∀ x ∈ ob y, FrameRows.GoodFrame I (F.at' t) H (sg t) lk rr c.d 1 kA x) ∧ Links ((ob y).map (·.1)) ∧ (∃ x ∈ (ob y).map (·.1), digest I.o (gy t) true (anc I.o y.2.1) (opens I.o (F.at' t) y.2.1) (st y.2.2).tail = Leaf.d4 x.2 169) ∧ Files I.o (F.at' t) H (sg t) c.d 1 (au y) (sp y) ∧
      TwoLoose I.o (F.at' t) (cs t).dQuad (cs t).m dp D vs as ((sp y).flatMap (·.base))) →
      (∃ y ∈ Q, LostP c.nt c.chid ((gy y.1).n, hdr I.o (gy y.1) true (anc I.o y.2.1) (opens I.o (F.at' y.1) y.2.1) (st y.2.2).tail) (ob y)) ∨
      NestKS (fun r => Dn r ptr pa st (As r)) (fun r => (W r).c.UnitsS (n r) (As r)) (fun Y => ∃ R0, ∀ R ≥ R0, DevX cy h A sg ch D Q (fun y => (sp y).flatMap (·.base)) (Y ∘ idx l) R)
        ((range (l.length + 1)).filter (!kc ·)) fun _ => []))) := by
  obtain ⟨o, a⟩ := Bool.and_eq_true_iff.1 o; obtain ⟨o, r⟩ := Bool.and_eq_true_iff.1 o; obtain ⟨k, ok⟩ := Bool.and_eq_true_iff.1 o; replace ok := (Bool.and_eq_true_iff.1 ok).1
  refine ⟨k, ?_⟩; intro h cs W I c F A kc cy gy
  replace a := fun r => forall_mem_map.1 (all_eq_true.1 a) _ (row_mem b l r); replace r := fun t => Bool.and_eq_true_iff.1 (all_eq_true.1 r _ (row_mem b l (idx l t)))
  have n : ∀ r, (W r).c.ts = 1 := fun r => by
    unfold tabX at k; have := all_eq_true.1 (Bool.and_eq_true_iff.1 k).2 _ (row_mem b l r)
    simp only [next, Bool.and_eq_true, decide_eq_true_eq, cons.injEq] at this; exact this.1.1.1.2.1
  have gv : ∀ r, ∃ Dn, (kc r = false → TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB (W r).m = (W r).pin ∧ GivesKS ((b :: l).getD r b) (n r) Dn (g (W r).pin)) ∧
      ∀ ptr pa st A Φ, (kc r = false → ∀ q ∈ A, ckK ptr pa st (W r).cap (W r).m (g (W r).pin).isSome q = true) → (∀ Z, (W r).c.UnitsS (n r) A Z → Φ Z) → Dn ptr pa st A Φ := fun r => by
    cases e : kc r; swap; exact ⟨fun _ _ _ _ _ => True, nofun, fun _ _ _ _ _ _ _ => trivial⟩
    obtain ⟨p, _, Dn, q, z⟩ := gives_kS ((Bool.or_eq_true_iff.1 (a r)).resolve_left (by rw [show isC ex _ = false from e]; nofun))
    exact ⟨Dn, fun _ => ⟨p, q⟩, fun _ _ _ _ _ x => z _ _ _ _ _ (x rfl)⟩
  choose Dn p z using gv
  have ti : ∀ R, TiedBase (famX cy h R) A c.d 1 := fun _ => tiedX k ok
  refine ⟨ti, n, Dn, p, fun ptr pa st Ck Vf ck ln v0 sub must ls ch s Ak Q0 ac sg lk rr dp D0 ob au => ?_⟩
  intro Q vs as sp D wd Sh Bx sx lz BL As
  obtain ⟨u, q1, q2⟩ := AccX.split (I := I) (F := F) (fun t => ⟨(next_el h t).2.2.1.symm, (Bool.not_eq_true' _).mp (Bool.and_eq_true_iff.1 (r t).1).2⟩) ac
  have y := AccS.node (I := I) (F := F) u
  refine (span_lane h br_ok (net_run _ _ _ y.2.2) Sh Bx sx).imp fun v => ⟨v.2, brkD (by split; nofun; exact dom_all (k := dials h) y.2.1.toO wd) fun nc => ?_⟩
  replace nc : Q ≠ [] → NC I.o.H (zero I.o) D := fun z => by rwa [if_neg z] at nc
  refine ⟨nc, fun e => Classical.or_iff_not_imp_left.2 fun nl => ?_⟩
  refine nestKS (U := fun r => (W r).c.UnitsS (n r) (As r)) (S := (· ∈ (range (l.length + 1)).filter (!kc ·))) (fun r Φ => z r _ _ _ _ Φ fun j => forall_mem_map.2 fun x w => ?_)
    (fun Y w => floorMain (Z := Y ∘ idx l) (As := fun t => As (idx l t)) (dp := dp) (as := as) u (fun y v => mem_map_of_mem (mem_filter.2 ⟨v, decide_eq_true rfl⟩))
      (fun t _ j => w (idx l t) (mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le countP_le_length), by rw [show kc _ = false from j]; rfl⟩)) v.1 ok ti (fun _ j => (mem_filter.1 j).2)
      (fun l r j i p w => ((q2 l r j).2 p w).imp fun _ w => mem_filter.2 ⟨w, i⟩) nc fun x j => ?_) _ _ fun _ => .inl
  · obtain ⟨w1, w2⟩ := mem_filter.1 w; obtain rfl := of_decide_eq_true w2; exact ck _ _ j (y.1 x w1).1
  obtain ⟨j0, i⟩ := mem_filter.1 j; obtain ⟨s1, l', r', s2, -, s3⟩ := q1 x j0; obtain ⟨e2, e3⟩ := e x j
  have nx := node_ctx (k := dials h) y.2.1.toO x.1; have el := next_el h x.1
  have r0 := of_decide_eq_true ((Bool.or_eq_true_iff.1 (r x.1).2).resolve_left (by rw [show isC ex _ = true from i]; nofun))
  have rr : 2 ^ (cs x.1).d ≤ (cs x.1).r ∧ (cs x.1).C ≤ (cs x.1).m ∧ 16 < (gy x.1).n := r0.1
  have e1 := fitD (k := dials h) (d := (cs x.1).dQuad) y.2.1.toO fun u => by rw [cfgX k]; exact r0.2.2.2 _ (row_mem b l _)
  have d : (cs x.1).d = c.d := (ti 0 _ (brAt_mem x.1)).2.1
  rw [show cy x.1 = true from i, ← el.2.2.1] at s1; rw [d] at rr
  exact ⟨⟨F.ok _, nx.1, fun _ u => mem_append_left _ (mem_append_right _ (mem_append_left _ u)), fun _ u => mem_append_left _ (mem_append_right _ (mem_append_right _ u)),
      fun j u => mem_append_left _ (mem_append_left _ (mem_map_of_mem (mem_range.2 u))), e1, rr.2.1, (dials h).base.2⟩, fun b p => nx.2 l' r' s2 b (mem_flatten.2 ⟨_, s3, p⟩),
    owed_of (cv := I.cv) (re := I.real) (g := gy x.1) (F.ok _) (Nat.lt_two_pow_self.trans_le ((rr.1.trans el.2.2.2.2.2.2.2.1.le).trans (by decide))) ⟨rr.1, ((dials h).each _).2⟩ rr.2.2 rfl e2
      (Bool.and_eq_true_iff.1 s1).2 (nc (ne_nil_of_mem j)) e3 (fun _ n => mem_append_right _ (mem_append_left _ (mem_flatMap.2 ⟨x, j, n⟩))) fun w => nl ⟨x, j, w⟩⟩
#print axioms span_mixX
end CompiledCircuits.Cfg
