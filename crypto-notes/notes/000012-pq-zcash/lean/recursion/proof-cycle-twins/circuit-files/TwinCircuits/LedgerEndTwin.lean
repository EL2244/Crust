import TwinCircuits.LedgerViews
/-! The ledger end of the twin for a table of one row of the recursive design: from raw blocks whose stamps Check accepts over the oracle, on logs with the ends of Gt.twinK, to the ledger model's end. No probability is involved. -/
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
theorem LedgerRules.Safe.OrBreak.pre {W U V β} [DecidableEq W] {G : β → W} {enc H z B P} {us : List V} {i : V → U} {f} (h : OrBreak G enc H z B (us.map i) f P) : OrBreak G enc H z B us (f ∘ i) P := h.imp_right fun ⟨J, s, l, q⟩ => by
  obtain ⟨J, s', rfl⟩ : ∃ T ⊆ us, J = T.map i := by
    clear l q; induction J with
    | nil => exact ⟨[], nofun, rfl⟩
    | cons _ _ j => obtain ⟨T, a, rfl⟩ := j fun _ m => s (.tail _ m); obtain ⟨x, b, rfl⟩ := List.mem_map.1 (s (.head _)); exact ⟨x :: T, List.cons_subset.2 ⟨b, a⟩, rfl⟩
  exact ⟨J, s', List.length_map i ▸ l, by rwa [List.flatMap_map] at q⟩
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits CompiledCircuits.FrameRows List
/-- owed_of from a derivation: no header is hashed -/
theorem owed_der {net chid pk Kp P a dp D} {sg : W4 → W4 → Bool} {r d m vs as lk rr p au} {st : List (StStep W4)} (hP : P.Ok) (ha : a < 64) (rl : 2 ^ a ≤ r ∧ r < 2 ^ 64) : let o := opsQuadK net chid pk Kp; let H := outQuad P true d m
    (∀ y ∈ p, y.2.2 = anc o p) → NC o.H (zero o) D → RecursiveSoundness.valid o P H sg a 1 lk rr st ∧ o.H DomainTagNumber.it [tree1 o (opens o P p), anc o p] ∈ st.map (·.root o) → Files o P H sg a 1 au st ∧ TwoLoose o P d m dp D vs as (st.flatMap (·.base)) →
    (evH o P p st au).own o P 4094 p ++ st.flatMap (·.calls o a 1) ⊆ D → Owed o P sg a r d m dp D vs as (st.flatMap (·.base)) p := by
  intro o H c nc d e e6
  have ok : (evH o P p st au).Ok o P _ sg lk rr a 1 4094 p := ⟨d.1, e.1, c, d.2, by
    have w : word2 o (fun _ => none) = word o := by funext f; cases f <;> rfl
    simp only [evH, els2, unit2, opens, w, flatten_cons, flatten_nil, append_nil, map_map, Function.comp_def]; exact Subset.refl _, nofun⟩
  refine ⟨e.2, fun s i _ z => let ⟨u, i, j⟩ := mem_flatMap.1 i; e6 (mem_append_right _ (mem_flatMap.2 ⟨u, i, mem_append_right _ (mem_flatMap.2 ⟨_, j, z⟩)⟩)), fun f i => ?_⟩
  have g := (Ev.sound hP (opsQuad_num _ _ _ _) ha rl ok).of_nc (nc.mono e6) f i
  cases f with
  | s y => obtain ⟨w, p, hd, rs, ps, a1, a2, a3, a4⟩ | ⟨_, p, -⟩ := g
           · exact ⟨w, p, hd, rs, ps, a1, a2, e6 a3, List.Subset.trans a4 e6⟩
           · cases p
  | _ => exact g
end LedgerRules.RecursiveRows.RecursiveSoundness
namespace CompiledCircuits.Cfg.Lo
attribute [-instance] CompiledCircuits.DerivationTables.shpBuilt
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List LedgerRules.ChainCircuits.TransparentLane LedgerRules.ChainCircuits.DevicePress LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits.FrameRows CompiledCircuits.DerivationTables
open RecursiveGate hiding Asg Rg
abbrev Stamp := ℕ × Pack W4 × LedgerRules.Bytes
variable [Shp] (v : Lo) (kg : Bool)
abbrev cs (_ : ℕ) : Cfg := v.c
variable (h : ∀ t, (v.cs 0).next (v.cs t) = true)
/-- The validator: the ledger model's checkRow at the row, and Cy on each stamp; Q = all stamps with their heights -/
inductive Acc (Lb : LaneB W4) (Cy : Pack W4 × LedgerRules.Bytes → Bool) : List LedgerRules.Bytes → List (Blk W4 × List (Mt W4)) → St W4 ((H0 v.cs).S W4) × Lb.S → List Stamp → Prop
  | nil : Acc Lb Cy [] [] (genesis (I0 h).o v.c.P (H0 v.cs), Lb.init) []
  | cons {ls ch s Q hd lb x b s'} : Acc Lb Cy ls ch s Q → (checkRow ((H0 v.cs).re (schC v.cs s.1.n).2) v.br (I0 h).o v.L Lb (fun _ _ _ => true) s hd lb x).toOption = some (s', b) → (b.1.zip (evs v.c.P x)).all Cy = true →
      Acc Lb Cy (lb :: ls) (b :: ch) s' ((b.1.zip (evs v.c.P x)).map (s.1.n, ·) ++ Q)
/-- authority: the quorum of r rows -/
abbrev famC (R : ℕ) : Fam (I0 h).o v.c.P (H0 fun t => { v.cs t with K := R }) := { famR h R with Au := fun _ => quorum v.c.r v.c.d }
/-- the ledger model's DevX for one rule set, the recursive design: units Y read off the steps us -/
def Dev (sg : ℕ → W4 → W4 → Bool) (ch : List (Blk W4 × List (Mt W4))) (D : List (LedgerRules.Safe.Call W4)) (Q : List Stamp) (us : Stamp → List (Step W4)) (R : ℕ) : Prop :=
  let b := v.c; let A := v.tb; let I := I0 h; let o := I.o; let F := famR h R; let G := v.famC h R; let J := b.P.x ch.length + 2
  (∀ l r, l :: r <:+ ch → ∀ y ∈ l.1.flatten, y.1.branch = b.P.branch) ∧ ∃ B ⊆ liftS (I := I) (fam h QuadByteHash.p12) ch, B.length ≤ (b.lgE + 4) * cellsN ch ∧
  ∃ Y : List (Ub W4), (∀ u ∈ Y, ∃ q ∈ Q, FromH o (F.at' q.1) b.d b.dQuad b.m D (viewsM o b.P (ch.map (mb o))) (us q) R q.1 u) ∧
  let V := fun t (y : W4 × W4) => sg t y.1 y.2 = true; let U := fun y => ∃ t < ch.length, V t y
  ((∀ c ∈ clear2 F ch, WfQuad c.1 c.2) ∧ ∀ x ∈ Y, ∀ c ∈ cl2 F x, WfQuad c.1 c.2) ∧ ∀ B' (hon : Hon W4), B ⊆ B' → Tg B' → hon.Ok b.d F →
    let C := clear1 F ch ++ (stmtC (o := o) F.at' (fun _ => {}) ch ++ B' ++ hon.calls b.d F J); let E := C ++ Y.flatMap (cl1 b.d F); let H := H0 fun t => { v.cs t with K := R }
    OrBreak QuadByteHash.p12 (fun c => lanesQuad b.chid c.1 c.2) o.H (zero o) (clear2 F ch) Y (cl2 F) (OrBreak ByteBridge.hash (b3in b.nt b.chid) o.H (zero o) C Y (cl1 b.d F)
      ((WitClean G (CompiledCircuits.SgT o b.P ch E fun t => SgQ o b.d 1 (V t) E) ch E (clear2 F ch ++ Y.flatMap (cl2 F)) ∧ hon.Safe o b.P H b.d U J ch ∧ Own o b.P H ch hon V J) ∧
        ∀ Rd N ms KL (En : List (Enr W4)) (L : List (DevicePress.Rel Rd)), finC o b.d En L ++ relC F b.d (bodies (ch.map (·.1))) J N L ⊆ B' → (A.ok = true → Lawful o A) → (∀ ρ ∈ L, RelA h A ρ ∧ Small ρ.c) → (∀ e ∈ En, e.Ok o A KL) →
          (∀ x ∈ N, x.1.2.pk = x.1.1.pk o b.P ∧ x.2.au o b.d = x.1.1.au) → Screened o b.P H b.d (Kept F A J ch ms) U J ch N L ∧ More G A b.d KL 1 U J ch N En L))
def lane (ln v0 sub : ℕ) (must : List (_root_.Lane.Out ℕ)) : TransparentLane.Cf W4 LedgerRules.Bytes := cfBr (primL ln v0) sub must fun _ => v.c.branch
open Classical in
/-- the ledger model's end on the lists X and tables tb. Bad events, all on code: SHA-256, the finder on the list D, a 40-byte keyed value, TurboSHAKE128, BLAKE3; signatures are those that the tables verify -/
def End (ln v0 sub must) (ls : List LedgerRules.Bytes) (ch s) (Q : List Stamp) (tb : ℕ → Asg → ℕ → ℕ → UInt64) (X : Stamp → List (ℕ × Asg)) :=
    let I := I0 h; let c := v.c; let F := fam h QuadByteHash.p12; let q := v.lane ln v0 sub must; let vs := viewsM I.o c.P (ch.map (mb I.o)); let as := (archS I.o c.P (H0 v.cs) F.sch (ch.map (mb I.o))).ancs
    let sp := fun y => (DerivationTables.pool c v.w I (X y)).flatMap (·.2.2); let sg := fun t a u => decide (∃ y ∈ Q, y.1 = t ∧ ∃ x ∈ X y, ∃ σ ∈ sgs c v.w.d x.1 x.2, c.Ver σ (a, u))
    let Ds := Q.flatMap fun y => ((X y).filter (·.1 = 3)).flatMap fun x => rt I.x.o ChildRows.KA0 ((c.tabSv (tb 3 x.2)).calls I.x.o)
    let D := ((range (3 + 5)).map fun j => ca (emp I.o j) (emp I.o j)) ++ (ancsC I.o c.P as ++ filesCQuad I.o false (setOf c.P false vs) (c.P.x vs.length)) ++
      (Q.flatMap (fun y => (evH I.o (F.at' y.1) y.2.1 (sp y) []).own I.o (F.at' y.1) 4094 y.2.1 ++ (sp y).flatMap (·.calls I.o c.d 1)) ++ (Q.flatMap (fun y => cal c v.w I tb (X y)) ++ Ds))
    ∀ Sh Bx, Sm Bx → let lz := ls.map fun x => (cutG x).1; let BL := laneB I.o q Sh Bx (lblks I.o c.P lz ch)
    OrBreak shaW (shaIn ln) (shaH ln) (zero I.o) (BL.map toW) ([] : List Unit) (fun _ => []) (LaneSafe I.o c.P q (q.lim BL) Sh lz ch s ∧ BrkD c.nt c.chid c.chid QuadByteHash.p12 D
      (KeyHit I (rt I.x.o (cE c 9) D) ∨ ∃ R0, ∀ R ≥ R0, v.Dev h sg ch D Q (fun y => (sp y).flatMap (·.base)) R))
variable {v h}
theorem tied (R) : TiedBase (v.famC h R) v.tb v.c.d 1 := forall_mem_singleton.2 ⟨rfl, rfl, fun t _ => (next_el h t).2.2.1.symm⟩
open Classical in
attribute [local irreducible] FrameRows.GoodFrame Files TwoLoose kA ledOk DerivationTables.Der cal Svc Ver sgs DerivationTables.pool rt cE KeyHit tabSv RecursiveSoundness.valid BrkD Owed Table.ok Table.live OrBreak WitClean Screened Hon.Safe Own FromH in
theorem of_der (o : v.rowOk = true) (t : ledOk v.c v.w v.r v.sv = true) {ln v0 sub must Cy ls ch s Q tb X} : let I := I0 h
    v.Acc h (laneNet (primL ln v0) I.o (v.lane ln v0 sub must)) Cy ls ch s Q → (∀ y ∈ Q, Cy y.2 = true → (∀ u ∈ y.2.1, u.2.2 = anc I.o y.2.1) ∧ DerivationTables.Der v.c v.w v.r v.sv tb (X y) (encW (I.o.H DomainTagNumber.it [tree1 I.o (opens I.o v.c.P y.2.1), anc I.o y.2.1]))) →
    v.End h ln v0 sub must ls ch s.2.1 Q tb X := by
  intro I0' ac e; simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at o; obtain ⟨⟨-, ok, -⟩, ⟨-, cc⟩, r1, r2, r3, -⟩ := o
  obtain ⟨Ak, ac⟩ : ∃ Ak, AccX I0' v.c.P (H0 v.cs) (schC v.cs) (fun _ => v.br) (fun _ => v.L) _ (fun _ _ => true) (fun _ => Cy) ls ch s Ak Q := by
    clear e; induction ac with
    | nil => exact ⟨_, .nil⟩
    | cons _ a b i => exact ⟨_, .cons i.choose_spec (Option.filter_eq_some_iff.2 ⟨a, Bool.and_eq_true_iff.2 ⟨all_eq_true.2 fun _ _ => rfl, b⟩⟩)⟩
  unfold End; intro I c F q vs as sp sg Ds D Sh Bx sx lz BL; have el := next_el h; have p : ∀ t, c.P = F.at' t := fun t => (el t).2.2.1.symm
  obtain ⟨u, q1, q2⟩ := AccX.split (I := I) (F := F) (fun t => ⟨p t, cc⟩) ac
  have y := AccS.node (I := I) (F := F) u; replace e := fun y m => e y m (q1 y m).1
  have gd := fun y (u : y ∈ Q) => goodT (el 0).2.1 t (e y u).2
  have wd : ∀ a ∈ Q.flatMap (fun y => cal c v.w I tb (X y)) ++ Ds, domD a := forall_mem_append.2 ⟨forall_mem_flatMap.2 fun y u a m => ((gd y u).1.1 a m).elim (fun _ => .inl (by omega)) fun w => (w a (.head _)).imp_left (by omega),
    forall_mem_flatMap.2 fun y u => forall_mem_flatMap.2 fun x _ a m => (svL_wf (el 0).2.1 _ a m).imp_left fun ⟨_, _, _, q⟩ => q ▸ ⟨.inr (by decide : 68 < 1044), (by decide : 1044 < 2 ^ 64)⟩⟩
  refine (span_lane h br_ok (net_run _ _ _ y.2.2) Sh Bx sx).imp fun w => ⟨w.2, brkD (dom_all (k := dials h) y.2.1.toO wd) fun nc => or_iff_not_imp_left.2 fun bad => ?_⟩
  refine (floorMain (cy := fun _ => true) (Z := fun _ => []) (As := fun _ => Ak.map (·.2)) (dp := 5) (as := as) (sg := sg) (D := D) (us := fun y => (sp y).flatMap (·.base)) u (fun _ => mem_map_of_mem) nofun w.1 ok tied (fun _ _ => rfl)
    (fun l r j _ => (q2 l r j).2) (fun _ => nc) fun x j => ?_).imp fun _ z R i => ?_
  · obtain ⟨-, l', r', s2, -, s3⟩ := q1 x j; have nx := node_ctx (k := dials h) y.2.1.toO x.1
    have cx : Ctx I.o (F.at' x.1) c.dQuad c.m 5 D vs as := ⟨F.ok _, nx.1, fun _ u => mem_append_left _ (mem_append_right _ (mem_append_left _ u)), fun _ u => mem_append_left _ (mem_append_right _ (mem_append_right _ u)),
      fun j u => mem_append_left _ (mem_append_left _ (mem_map_of_mem (mem_range.2 u))), fitD (k := dials h) y.2.1.toO fun _ => r3, r2, (dials h).base.2⟩
    refine ⟨cx, fun b m => nx.2 l' r' s2 b (mem_flatten.2 ⟨_, s3, m⟩), (?_ : ∀ P, c.P = P → P.Ok → Ctx I.o P c.dQuad c.m 5 D vs as → (evH I.o P x.2.1 (sp x) []).own I.o P 4094 x.2.1 ++ (sp x).flatMap (·.calls I.o c.d 1) ⊆ D →
      Owed I.o P (sg x.1) c.d c.r c.dQuad c.m 5 D vs as ((sp x).flatMap (·.base)) x.2.1) _ (p x.1) (F.ok _) cx fun _ n => mem_append_right _ (mem_append_left _ (mem_flatMap.2 ⟨x, j, n⟩))⟩
    rintro _ rfl hP cx sb
    have k := (gd x j).2 D vs as (sg x.1) (fun _ _ => false) (fun _ _ => false) nc (nc_x (nc.mono rt_sub) bad) (fun _ v => mem_append_right _ (mem_append_right _ (mem_append_left _ (mem_flatMap.2 ⟨x, j, v⟩)))) cx
      (fun w v _ q => mem_append_right _ (mem_append_right _ (mem_append_right _ (mem_flatMap.2 ⟨x, j, mem_flatMap.2 ⟨_, mem_filter.2 ⟨v, rfl⟩, q⟩⟩)))) fun y a v i _ w => decide_eq_true ⟨x, j, rfl, y, a, v, i, w⟩
    have k1 := k.1 [] (by unfold RecursiveSoundness.valid; trivial); rw [append_nil, I.real.de] at k1
    exact owed_der hP (Nat.lt_two_pow_self.trans_le ((r1.trans (el 0).2.2.2.2.2.2.2.1.le).trans (by decide))) ⟨r1, ((dials h).each 0).2⟩ (e x j).1 nc k1 k.2 sb
  obtain ⟨a, B, b1, b2, Y, y1, y2⟩ := z R i; refine ⟨a, B, b1, b2, Y, y1, ?_⟩
  simp only [Bool.not_true, filter_false, flatMap_nil, map_nil, nil_append, forall_mem_map, flatMap_map, Sum.elim_inr, if_true] at y2
  exact y2.imp_right fun y B' hon u1 u2 u3 => (y B' hon u1 u2 u3).pre.imp (·.pre)
variable (v h) (D : Finset (RecursiveVerifier.WholeMessageStep.Wi × TowerProofs.ChildLayoutSteps.Cell)) (G : Lg) (ω : RootCheck.Orc) (kk : ℕ → ℕ → ℕ → ℕ → Leaf.Dg) (st : LedgerRules.Bytes → LedgerRules.Bytes)
/-- a stamp: the slot is the digest of a stored blob, one anchor, and Check over the oracle ω accepts -/
def stamp (y : Pack W4 × LedgerRules.Bytes) : Bool := let o := (I0 h).o; (((LedgerRules.BackendDecider.bytes (LedgerRules.BackendDecider.hsh ⟨(st y.2).toArray⟩)).toList = y.2 && (st y.2).head? = some 1) && y.1.all (·.2.2 == anc o y.1)) &&
  RootCheck.checkW ω (st y.2).tail o v.sh 0 0 (RootCheck.Vf ω v.g.R (v.g.VT kk)) true (anc o y.1) (opens o v.c.P y.1)
open Classical in
/-- D, G = the two kinds of cells of the log. If the validator accepts, Check's calls are logged and each stamp's name lies in a closed set, then the named tables below give the ledger model's end, or one of them opens the trapdoor call (code) -/
def EndsL : Prop := let o := (I0 h).o; let g := v.g; let Ex := g.ExM v.h G; ∃ tb, ∀ ω kk st ln v0 sub must ls ch s Q, v.Acc h (laneNet (primL ln v0) o (v.lane ln v0 sub must)) (v.stamp h ω kk st) ls ch s Q →
    let O := RootCheck.xh ω; let nm := fun y : Stamp => RootCheck.name ω g.R (g.VT kk) (st y.2.2).tail o v.sh 0 0 true (anc o y.2.1) (opens o v.c.P y.2.1)
    (∀ y ∈ Q, (∀ x ∈ RootCheck.calls ω g.R (g.VT kk) (st y.2.2).tail o v.sh 0 0 true (anc o y.2.1) (opens o v.c.P y.2.1), RootCheck.Has ω (· ∈ D) x) ∧ ∃ C, g.Closed kg O Ex D C ∧ C (nm y)) →
    ∃ M : Stamp → List Nm, let X := fun y => ((M y).map (g.seen D v.r)).dedup
      (∀ y ∈ Q, (X y).length ≤ D.card ∧ ∀ x ∈ M y, Relation.ReflTransGen (fun a b => b ∈ (g.rdT kg O Ex).kd a.id (g.tab D a)) (nm y) x ∧ g.Fine kg O Ex D x ∧
        let w := (g.seen D v.r x).2; ∃ u, DerivationTables.fix (v.r x.id) u = w ∧ Gt.DecT v.c v.h G x.id u (tb x.id w)) ∧
      ((∃ y ∈ Q, ∃ x ∈ M y, g.Tp x.id (g.tab D x)) ∨ v.End h ln v0 sub must ls ch s.2.1 Q tb X)
variable {v kg D G} (t : v.ok kg = true)
include t
omit h in
attribute [local irreducible] ledOk testGates seeOk next in
theorem row (_ : ℕ) : v.c.next v.c = true := by simp only [ok, led, rowOk, Bool.and_eq_true] at t; exact t.1.1.1.1.1.1
open Classical in
attribute [local irreducible] rowOk ledOk End DerivationTables.Der AllK AllSK Gt.okT seeOk Gt.stays Gt.closedH recWide Gt.alone Gt.ExM fitB Gt.Ends Gt.Closed Gt.Fine Gt.Tp Gt.DecT His RootCheck.calls RootCheck.checkW RootCheck.name RootCheck.Vf Gt.VT Gt.top Gt.FitT RecursiveGate.Rg.Acc Gt.R reg hxH Gt.tab DerivationTables.fix Gt.rdT in
theorem lo_chain (en : v.g.Ends kg D) (ak : AllK v.c.chid G) (as : AllSK v.c.chid G) : v.EndsL kg h D G := by
  simp only [ok, led, testGates, Bool.and_eq_true, decide_eq_true_eq] at t; obtain ⟨⟨⟨o, l⟩, ⟨f, k⟩, ⟨s, p⟩, i⟩, -, q⟩ := t; have ok := (Gt.spH q).1.1
  let Φ := fun i w T => (∃ u, DerivationTables.fix (v.r i) u = w ∧ Gt.DecT v.c v.h G i u T) ∧ His v.c v.w v.sv i w T
  refine ⟨fun i w => epsilon (Φ i w), fun ω kk st ln v0 sub must ls ch z Q ac => ?_⟩; intro O nm e
  have φ := fun x (f : v.g.Fine kg O (v.g.ExM v.h G) D x) => epsilon_spec (p := Φ x.id (DerivationTables.fix (v.r x.id) (v.g.tab D x))) ((Gt.kid q s ak as _ f).imp fun _ y => ⟨⟨_, rfl, y.1⟩, y.2⟩)
  have c : ∀ y ∈ Q, v.stamp h ω kk st y.2 = true := by
    clear e; induction ac with | nil => nofun | cons _ _ b j => exact forall_mem_append.2 ⟨forall_mem_map.2 (all_eq_true.1 b), j⟩
  have a := fun y u => Gt.stamp ok p i (Bool.and_eq_true_iff.1 (c y u)).2 (e y u).1
  choose! M m1 m2 m3 using fun y (u : y ∈ Q) => have ⟨_, j, w⟩ := (e y u).2
    Gt.der (c := v.c) (tb := fun i w => epsilon (Φ i w)) (Gt.fitT f ok ⟨congrArg reg (funext fun i => by simp only [tw, Lo.w, Gt.vw]; split <;> rfl), rfl, rfl⟩) k en j w (a y u).1 (a y u).2.1 fun x f => (φ x f).2
  refine ⟨M, fun y u => ⟨m2 y u, fun x w => ⟨(m1 y u x w).1, (m1 y u x w).2, (φ x (m1 y u x w).2).1⟩⟩, or_iff_not_imp_left.2 fun nt => of_der o l ac fun y u w => ⟨fun b m => beq_iff_eq.1 (all_eq_true.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 w).1).2 b m), ?_⟩⟩
  have j := (m3 y u).resolve_left fun w => nt ⟨y, u, w⟩; rwa [show dg (nm y).m 6 = _ from (a y u).2.2] at j
#print axioms of_der
#print axioms lo_chain
end CompiledCircuits.Cfg.Lo
