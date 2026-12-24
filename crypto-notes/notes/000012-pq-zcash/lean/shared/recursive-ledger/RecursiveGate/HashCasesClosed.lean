import RecursiveGate.ClosedChain
/-! The two cases inside DevX that rest on the hash, closed by a test: all calls that units read off the steps can name are listed. -/
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace CompiledCircuits.Cfg
attribute [-instance] CompiledCircuits.DerivationTables.shpBuilt
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List LedgerRules.ChainCircuits.TransparentLane LedgerRules.ChainCircuits.DevicePress LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits.FrameRows TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes CompiledCircuits.DerivationTables
open RecursiveGate hiding Asg Rg
variable {σ τ ρ : Type} (b : Ln3 σ τ ρ) (g : TowerProofs.Rows.D → Option Crt) (sh : TowerProofs.Rows.D → Rgy) (ex : TowerProofs.Rows.D → Ex) (m : PS W4) (cap cbLn : ℕ) (L : Lim) (S : TowerProofs.Rows.D → Shp) (z : TowerProofs.Rows.D → Fs) (ct : TowerProofs.Rows.D → ℕ → LedgerRules.BackendDecider.CarryBlocks.Ct) (sv : TowerProofs.Rows.D → AdQ) (ad : TowerProofs.Rows.D → ℕ → RecursiveVerifier.NodeText.S → GenericNodeText.AdC)
section
variable (o : LedgerRules.Ops W4) (d m : ℕ) (fl : ℕ → List W4)
/-- the calls of every row that buildQuad can make from the files below n -/
def rowsN (n : ℕ) : Cs W4 := rowCQuad o d (idleQuad o d m) ++ (rowCQuad o d ⟨[], [], [], []⟩ ++ (range n).flatMap fun j => let ks := sortW o (fl j)
  (range (ks.length + 1)).flatMap fun i => rowCQuad o d (mkRowQuad o d m (chQuad o false fl (nxt false j)) (zero o) (.ofNat j) (.ofNat (nxt false j)) false none ks i))
variable {o d m fl} {P : Par}
theorem row_eq {c k k' w l g g' e e' s i} : rowCQuad o d (mkRowQuad o d m c k w l g e s i) = rowCQuad o d (mkRowQuad o d m c k' w l g' e' s i) := by
  have h : ∀ j < 4 * d + 9, (mkRowQuad o d m c k w l g e s i).w (val o) j = (mkRowQuad o d m c k' w l g' e' s i).w (val o) j := fun j u => by
    simp only [Row.w, mkRowQuad, getD_eq_getElem?_getD, getElem?_map, getElem?_range (show j < 4 * d + 10 by omega), Option.map_some, if_neg u.ne]
  have q : ∀ j < d + 2, (mkRowQuad o d m c k w l g e s i).q (val o) j = (mkRowQuad o d m c k' w l g' e' s i).q (val o) j := fun j u => by rw [Row.q, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]; rfl
  rw [rowCQuad, h 0 (by omega), q _ (by omega), map_congr_left fun j u => by rw [q j (by have := mem_range.1 u; omega)]]; rfl
theorem run_sub {k b j N} : ∀ n ≤ N, ∀ g rs, runQuad o P false true d m fl k b j g n = some rs → ∀ r ∈ rs, rowCQuad o d r ⊆ rowsN o d m fl N
  | 0, _, _, _, h => by rw [LedgerRules.ChainCircuits.runQuad] at h; cases h; nofun
  | n + 1, u, _, _, h => by
    rw [LedgerRules.ChainCircuits.runQuad] at h; split at h; cases h; nofun
    dsimp only at h; split at h; swap; cases h
    obtain ⟨_, y, rfl⟩ := Option.map_eq_some_iff.1 h
    exact forall_mem_cons.2 ⟨fun _ a => mem_append_right _ (mem_append_right _ (mem_flatMap.2 ⟨n, mem_range.2 u, mem_flatMap.2 ⟨_, mem_range.2 (Nat.lt_succ_of_le (takeWhile_sublist _).length_le), row_eq ▸ a⟩⟩)), run_sub n (by omega) _ _ y⟩
theorem pool_rows {n} : ∀ ps rs, poolQuad o P false true d m fl n ps = some rs → ∀ r ∈ rs, rowCQuad o d r ⊆ rowsN o d m fl n
  | [], _, h => by cases h; nofun
  | _ :: ps, _, h => by
    obtain ⟨a, x, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨_, y, rfl⟩ := Option.map_eq_some_iff.1 h
    refine forall_mem_append.2 ⟨?_, pool_rows ps _ y⟩; split at x; exact run_sub n le_rfl _ _ x
    cases x; nofun
theorem build_sub {R n ps rs C} (h : buildQuad o P false true d m R fl n ps = some rs) : rowsC o d (rs.drop (m + C)) ⊆ rowsN o d m fl n := fun a u => by
  obtain ⟨s, x, h⟩ := Option.bind_eq_some_iff.1 h; split at h; swap; cases h
  cases h; obtain ⟨r, u, v⟩ := mem_flatMap.1 u; rw [← drop_drop, drop_left' (by simp)] at u
  obtain u | u := mem_append.1 (mem_of_mem_drop u); obtain ⟨_, -, rfl⟩ := mem_map.1 u; exact mem_append_right _ (mem_append_left _ v)
  exact (mem_append.1 u).elim (pool_rows _ _ x r · v) fun u => mem_append_left _ (eq_of_mem_replicate u ▸ v)
theorem no_brkOr {U β H z f L G enc B} {us : List U} {g Q} (h : ncB H z f L = true) (s : B ⊆ L) (t : ∀ u ∈ us, g u ⊆ L) (b : OrBreak (β := β) G enc H z B us g Q) : Q := b.resolve_right fun ⟨J, j, _, _, e, _⟩ => by
  rw [no_find (append_subset.2 ⟨s, fun _ a => let ⟨u, x, y⟩ := mem_flatMap.1 a; t u (j x) y⟩) h] at e; cases e
end
section
variable {cs : ℕ → Cfg} (cy : ℕ → Bool) (h : ∀ t, (cs 0).next (cs t) = true)
variable (A : Table W4) (sg : ℕ → W4 → W4 → Bool) (ch : List (Blk W4 × List (Mt W4))) (D : List (LedgerRules.Safe.Call W4)) (Q : List (ℕ × Pack W4 × LedgerRules.Bytes)) (us : ℕ × Pack W4 × LedgerRules.Bytes → List (Step W4)) (Z : ℕ → Ut)
/-- DevX with no break, for callers whose calls lie in Lc -/
def DevS (Lc : Cs W4) (R : ℕ) : Prop := let b := cs 0; let I := I0 h; let o := I.o; let F := famK cy h R; let G := famX cy h R; let J := b.P.x ch.length + 2
  (∀ l r, l :: r <:+ ch → ∀ y ∈ l.1.flatten, y.1.branch = (cs r.length).P.branch) ∧ ∃ B ⊆ liftS (I := I) (fam h QuadByteHash.p12) ch, B.length ≤ (b.lgE + 4) * cellsN ch ∧
  ∃ Y : List (Ub W4), (∀ u ∈ Y, ∃ q ∈ Q, FromH o (F.at' q.1) b.d (cs q.1).dQuad (cs q.1).m D (viewsM o b.P (ch.map (mb o))) (us q) R q.1 u) ∧
  let X := (((range ch.length).filter (!cy ·)).flatMap fun t => (Z t).map (t, ·.1)).map .inl ++ Y.map .inr
  let f := Sum.elim (cs1 (I := I) F (fun t => (cs t).r) b.d) (cl1 b.d F); let g := Sum.elim (cs2 (I := I) F) (cl2 F)
  let V := fun t (y : W4 × W4) => if cy t then sg t y.1 y.2 = true else ∃ z ∈ Z t, ∃ σ ∈ z.2, (cs t).Ver σ y; let U := fun y => ∃ t < ch.length, V t y
  ((∀ c ∈ clear2 F ch, WfQuad c.1 c.2) ∧ ∀ x ∈ X, ∀ c ∈ g x, WfQuad c.1 c.2) ∧ ∀ B' (hon : Hon W4), B ⊆ B' → Tg B' → hon.Ok b.d F → B' ++ hon.calls b.d F J ⊆ Lc →
    let C := clear1 F ch ++ (stmtC (o := o) F.at' (fun _ => {}) ch ++ B' ++ hon.calls b.d F J); let E := C ++ X.flatMap f; let H := H0 (csX cs cy R)
      ((WitClean G (CompiledCircuits.SgT o b.P ch E fun t => SgQ o b.d 1 (V t) E) ch E (clear2 F ch ++ X.flatMap g) ∧ hon.Safe o b.P H b.d U J ch ∧ Own o b.P H ch hon V J) ∧
        ∀ Rd N ms KL (En : List (Enr W4)) (L : List (DevicePress.Rel Rd)), finC o b.d En L ++ relC F b.d (bodies (ch.map (·.1))) J N L ⊆ B' → (A.ok = true → Lawful o A) → (∀ ρ ∈ L, RelA h A ρ ∧ Small ρ.c) → (∀ e ∈ En, e.Ok o A KL) →
          (∀ x ∈ N, x.1.2.pk = x.1.1.pk o b.P ∧ x.2.au o b.d = x.1.1.au) → Screened o b.P H b.d (Kept F A J ch ms) U J ch N L ∧ More G A b.d KL 1 U J ch N En L)
/-- liftS, empty blocks passed over -/
def liftF : List (Blk W4 × List (Mt W4)) → Cs W4
  | [] => []
  | l :: r => (if l.1 = [] then [] else lift1 (I0 h) ((fam h QuadByteHash.p12).at' r.length) (archS (I0 h).o (cs 0).P (H0 cs) (fam h QuadByteHash.p12).sch (r.map (mb (I0 h).o))) l.1) ++ liftF r
theorem liftF_eq : ∀ ch, liftF h ch = liftS (I := I0 h) (fam h QuadByteHash.p12) ch
  | [] => rfl
  | l :: r => by rw [liftF, liftF_eq r]; refine congrArg (· ++ _) ?_; split; exacts [by rw [‹l.1 = _›]; rfl, rfl]
/-- the chain's own calls and those of all units that the steps U give -/
def devD (U : List (Step W4)) : Cs W4 := let F := fam h QuadByteHash.p12; let o := (I0 h).o; let vs := viewsM o (cs 0).P (ch.map (mb o))
  (liftF h ch ++ (clear1 F ch ++ stmtC (o := o) F.at' (fun _ => {}) ch)) ++ (clear2 F ch ++ (liftC o (lifts U) ++ Q.flatMap fun q => U.flatMap fun
    | .v x w => cl1 (cs 0).d F (.inl (q.1, .inr (.v x, .v [] w))) ++ rowsN o (cs q.1).dQuad (cs q.1).m (setOf (F.at' q.1) false vs) w.e.toNat
    | .s y w => cl1 (cs 0).d F (.inl (q.1, .inr (.s y, .s { w with auth := [] })))
    | _ => []))
variable {cy h A sg ch D Q us Z}
attribute [local irreducible] WitClean Hon.Safe Own Screened ncB rowsN liftF in
theorem dev_shut {U L Lc f R} (c : ∀ t, cy t = true) (n : ncB (I0 h).o.H (zero (I0 h).o) f L = true) (s : D ⊆ L) (e : devD h ch Q U ⊆ L) (l : Lc ⊆ L) (u : ∀ q ∈ Q, us q ⊆ U) (x : DevX cy h A sg ch D Q us Z R) : DevS cy h A sg ch D Q us Z Lc R := by
  obtain ⟨a, B, b1, b2, Y, y, x⟩ := x; refine ⟨a, B, b1, b2, Y, y, x.1, fun B' hon p q r t => ?_⟩
  simp only [devD, append_subset] at e; obtain ⟨⟨-, e1, e2⟩, e3, e4, e5⟩ := e
  have k : ∀ v ∈ Y, cl1 (cs 0).d (famK cy h R) v ⊆ L ∧ cl2 (famK cy h R) v ⊆ L := fun v m => by
    obtain ⟨q, j, ⟨z, i, rfl⟩ | ⟨z, w, rs, ⟨i, g⟩, rfl⟩ | ⟨z, w, hd, rs, i, g1, g2, rfl⟩⟩ := y v m
    · exact ⟨fun _ a => e4 (fm _ (cons_subset.2 ⟨fm _ (u q j) i, nil_subset _⟩) a), nofun⟩
    · have := append_subset.1 fun _ a => e5 (mem_flatMap.2 ⟨q, j, mem_flatMap.2 ⟨_, u q j i, a⟩⟩); exact ⟨this.1, fun _ a => this.2 (build_sub g a)⟩
    · have := append_subset.1 fun _ a => e5 (mem_flatMap.2 ⟨q, j, mem_flatMap.2 ⟨_, u q j i, a⟩⟩); exact ⟨append_subset.2 ⟨this.1, append_subset.2 ⟨cons_subset.2 ⟨s g2, fun _ a => s (g1 a)⟩, nofun⟩⟩, nofun⟩
  have z : (range ch.length).filter (!cy ·) = [] := filter_eq_nil_iff.2 fun t _ => by rw [c]; nofun
  have w : ∀ l, archS (I0 h).o (cs 0).P (H0 (csX cs cy R)) (famK cy h R).sch l = archS (I0 h).o (cs 0).P (H0 cs) (fam h QuadByteHash.p12).sch l :=
    (arch_re (o := (I0 h).o) (P := (cs 0).P) (Hs := H0 cs) (G := H0 (csX cs cy R)) (c := (fam h QuadByteHash.p12).sch) (c' := (famK cy h R).sch) (fun _ => rfl) :)
  have v : clear1 (famK cy h R) ch = clear1 (fam h QuadByteHash.p12) ch := by unfold clear1 clear; erw [w]; rfl
  refine no_brkOr n (append_subset.2 ⟨v ▸ e1, by rw [append_assoc]; exact append_subset.2 ⟨e2, fun _ a => l (t a)⟩⟩) ?_ (no_brkOr n e3 ?_ (x.2 B' hon p q r)) <;> rw [z]
  exacts [forall_mem_map.2 fun v m => (k v m).1, forall_mem_map.2 fun v m => (k v m).2]
end
variable {b g sh ex m cap cbLn L S z ct sv ad}
set_option maxHeartbeats 800000 in
open Classical in
attribute [local irreducible] DevX DevS kidsB GivesKS UnitsS tabX LostP LostC FrameRows.GoodFrame Files TwoLoose bigD forW rootW onFile ncB keptB keptC HistoryLog.allB ServiceLog.allB RootCheck.name RootCheck.calls mixAll treeW HiddenChild.okAll ServiceTables.okAll CompiledPolyTest.omOk ServicePolyTest.omOk ckK okKS kA LedgerRules.RecursiveRows.RecursiveSoundness.Tied recOk DerivationTables.blkW DerivationTables.kept DerivationTables.Rows DerivationTables.Logs checkSv AllSK DecSK tabSv BrkD Dec cal Svc Ver sgs Links DerivationTables.pool AllK digest hdr FrameRows.trap rt cE KeyHit Gt.ok Gt.Loc Gt.Lists Gt.Vf nodeR recWide RootCheck.topB fitB mixX MaskedVerifierText.firstOk IndexedVerifierText.firstOk RootCheck.rootB RootCheck.rgy in
theorem closed_safe (o : mixAll b [] g sh ex m cap cbLn L S z ct sv ad = true) (i : isC ex b = true) : ∃ k : tabX b [] ex = true, let h := tab_ex k; let cs := cfg b []; let W := rw b []; let I := I0 h; let c := cs 0; let F := fam h QuadByteHash.p12; let A := tableOf b [] ex m cap
    let kc := fun r => isC ex ([b].getD r b); let cy := fun t => kc (idx ([] : List (Ln3 σ τ ρ)) t); let gy := fun t => rgy sh (W (idx ([] : List (Ln3 σ τ ρ)) t)).pin; let Z := fun t => z (W (idx ([] : List (Ln3 σ τ ρ)) t)).pin; let N := fun t => S (W (idx ([] : List (Ln3 σ τ ρ)) t)).pin; let Γ := fun t => gtH (S := N t) (cs t) (Z t) (ct (W (idx ([] : List (Ln3 σ τ ρ)) t)).pin) (ad (W (idx ([] : List (Ln3 σ τ ρ)) t)).pin) (decW (gy t).key)
    ∀ (st : LedgerRules.Bytes → LedgerRules.Bytes) Ck ln v0 sub must, let q := laneC b [] ln v0 sub must
    ∀ ls ch s Ak Q0, AccX I c.P (H0 cs) (schC cs) (brAt b [] ex) (fun _ => L) (laneNet (primL ln v0) I.o q) Ck (fun t y => !cy t || sealOk I.o (cs t).P (gy t) (Γ t).Vf st y.1 y.2) ls ch s Ak Q0 →
    let Q := Q0.filter (cy ·.1); let vs := viewsM I.o c.P (ch.map (mb I.o)); let as := (archS I.o c.P (H0 cs) F.sch (ch.map (mb I.o))).ancs
    let D0 := ((range (3 + 5)).map fun j => ca (emp I.o j) (emp I.o j)) ++ (ancsC I.o c.P as ++ filesCQuad I.o false (setOf c.P false vs) (c.P.x vs.length))
    let D1 := D0 ++ Q.flatMap fun y => (evH I.o (F.at' y.1) y.2.1 [] []).own I.o (F.at' y.1) 4094 y.2.1
    ∀ n Fl E find (ix : TowerField.K → ℕ) P P' (J : ℕ × Pack W4 × LedgerRules.Bytes → ℕ) f Dx, forW (Γ 0) n Fl E find (ix · % n) = true → kidsB E find c.chid P P' = true → (∀ y ∈ Q, (Fl (J y)).e = (st y.2.2).tail ∧ rootW (Γ 0) n Fl (gy 0) I.o 0 0 true (anc I.o y.2.1) (opens I.o c.P y.2.1) (J y) = true) →
    shutB (N := N 0) c (Z 0) I (onFile (Γ 0) n Fl) P P' (D1 ++ devD h ch Q (((DerivationTables.pool (S := N 0) c (Z 0) I (onFile (Γ 0) n Fl)).flatMap (·.2.2)).flatMap (·.base)) ++ Dx) (Q.map fun y => ((gy 0).n, hdr I.o (gy 0) true (anc I.o y.2.1) (opens I.o (F.at' y.1) y.2.1) (st y.2.2).tail)) f = true →
    ∃ (X : ℕ × Pack W4 × LedgerRules.Bytes → List (ℕ × Asg)) (tb : ℕ → _) (ts : ℕ → Asg → _), (let Cs := Calls (treeW (Γ 0).R Fl) E find; ∀ y ∈ Q, (Γ 0).Lists ((Γ 0).Blocks Cs) (WB realC Cs) ((Γ 0).nm (gy 0) I.o c.P y.2.1 (st y.2.2).tail).1 (X y) ∧ X y ⊆ onFile (Γ 0) n Fl) ∧
    let ob := fun y => DerivationTables.pool (S := N y.1) (cs y.1) (Z y.1) I (X y); let sp := fun y => (ob y).flatMap (·.2.2); let sg := fun t a u => decide (∃ y ∈ Q, y.1 = t ∧ ∃ x ∈ X y, ∃ v ∈ sgs (cs t) (Z t).d x.1 x.2, (cs t).Ver v (a, u))
    let Ds := Q.flatMap fun y => ((X y).filter (·.1 = 3)).flatMap fun x => rt I.x.o ChildRows.KA0 (((cs y.1).tabSv (ts y.1 x.2)).calls I.x.o)
    let D := D0 ++
      (Q.flatMap (fun y => (evH I.o (F.at' y.1) y.2.1 (sp y) []).own I.o (F.at' y.1) 4094 y.2.1 ++ (sp y).flatMap (·.calls I.o c.d 1)) ++ (Q.flatMap (fun y => cal (S := N y.1) (cs y.1) (Z y.1) I (tb y.1) (X y)) ++ Ds))
    D ⊆ D1 ++ bigD (N := N 0) c (Z 0) I (onFile (Γ 0) n Fl) P P' ∧ ∀ Sh Bx, Sm Bx → let lz := ls.map fun x => (cutG x).1; let BL := laneB I.o q Sh Bx (lblks I.o c.P lz ch)
    OrBreak shaW (shaIn ln) (shaH ln) (zero I.o) (BL.map toW) ([] : List Unit) (fun _ => []) (LaneSafe I.o c.P q (q.lim BL) Sh lz ch s.2.1 ∧ ∃ R0, ∀ R ≥ R0, DevS cy h A sg ch D Q (fun y => (sp y).flatMap (·.base)) (fun _ => []) (liftS (I := I) F ch ++ Dx) R) := by
  obtain ⟨k, e⟩ := closed_chain o i; refine ⟨k, ?_⟩; intro h cs W I c F A kc cy gy Z N Γ st Ck ln v0 sub must q ls ch s Ak Q0 ac Q vs as D0 D1 n Fl E find ix P P' J f Dx w kb r u; letI := N 0
  simp only [shutB, Bool.and_eq_true, all_append] at u; generalize f _ = y at u; have t := fun {l : Cs W4} (h : (l.all fun a => y.1.1[y.1.2 a]? = some a) = true) => show l ⊆ y.1.1.toList from fun a v => Array.mem_toList_iff.2 (Array.mem_of_getElem? (of_decide_eq_true (all_eq_true.1 h a v)))
  obtain ⟨⟨⟨⟨⟨⟨u1, u2⟩, u3⟩, u4⟩, u5⟩, u6⟩, u7⟩ := u
  obtain ⟨X, tb, ts, x, d, e⟩ := e st Ck ln v0 sub must ls ch s Ak Q0 ac n Fl E find ix P P' J (fun _ => y) w kb r (by simp only [shutB, Bool.and_eq_true]; rw [all_append, Bool.and_eq_true]; exact ⟨⟨⟨⟨u1, u4⟩, u5⟩, u6⟩, u7⟩)
  exact ⟨X, tb, ts, x, d, fun Sh Bx sm => (e Sh Bx sm).imp_left (.imp_right (.imp fun _ v R l => dev_shut (fun _ => i) u5.1 (List.Subset.trans d (append_subset.2 ⟨t u1, t u4⟩)) (t u2)
    (append_subset.2 ⟨fun _ a => t u2 (mem_append_left _ (mem_append_left _ (liftF_eq h ch ▸ a))), t u3⟩) (fun y m => fm _ (fm _ (pool_sub (x y m).2))) (v R l)))⟩
#print axioms closed_safe
end CompiledCircuits.Cfg
