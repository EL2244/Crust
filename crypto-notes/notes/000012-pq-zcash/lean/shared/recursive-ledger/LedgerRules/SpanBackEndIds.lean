import LedgerRules.SpanNarrowBlocks
import LedgerRules.SpanChildVerifier
import LedgerRules.RecursiveBytes
import LedgerRules.PayChildStep
import LedgerRules.SpanLaneNet
import LedgerRules.ChildStepFree
import TowerProofs.KeccakMachineWords
import Words.Shake
/-! A small registry of five ids, without caches of history. On three id bits: pay 5, mg 6, mv 7 as in the registry of sixteen (whose caches take 1 to 4), and sig 4. The seal, which is no child, has id 2 ^ (3 + 1) + 1 = 17, above them. One test on the circuit files, and bytes_R closed over it. Shapes, ranks, children, keys and the trapdoor words are fixed here, not read from advice. -/
namespace LedgerRules.RecursiveRows
open LedgerRules.ChainCircuits LedgerRules.Safe CompiledCircuits CompiledCircuits.FrameRows List
variable {net chid pk Kp P a} {v : Nat → Dial} (k : DialOk P v) {Ver : W4 × W4 → Prop} {X : List (Ub W4)} (tr : AllTrue (famQ net chid pk Kp a k) Ver X)
  {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {s : St W4 (Win W4 × Ch W4)} {B : Cs W4} (hB : Tg B) {hon : Hon W4} (ho : hon.Ok a (famQ net chid pk Kp a k))
include tr hB ho
/-- bytes_R with the object behind each evidence slot: bl. For each stamp the objects ob q are checked, linked, and one of them shows the digest. -/
theorem bytes_S {Lg} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → realC t lf k p q = (lo, hi)) {cv re L Check xs} {g : Nat → Rgy} {Vf : Nat → _} (bl : Bytes → Bytes) (ob : Nat × Pack W4 × Bytes → List Ob)
    (h : AcceptedO (opsQuadK net chid pk Kp) P ((v 0).h P) (famQ net chid pk Kp a k).sch L Ln Check xs ch s) :
    let o := opsQuadK net chid pk Kp; let F := famQ net chid pk Kp a k; let J := P.x ch.length + 2; let C := clear1 F ch ++ (B ++ hon.calls a F J); let Q := stamps F.at' xs ch
    let ws := fun q : Nat × Pack W4 × Bytes => opens o (F.at' q.1) q.2.1
    (∀ q ∈ Q, nodeR o (F.at' q.1) (g q.1) true (bl q.2.2) (Vf q.1) q.2.1) → (NC o.H (zero o) (C ++ X.flatMap (cl1 a F)) → Fresh ch) →
    (∀ q ∈ Q, (∀ x ∈ ob q, FrameRows.Good Lg ⟨o, cv, re, opsQuad_num _ _ _ _⟩ (F.at' q.1) (upH ((v 0).h P) (F.h q.1)) (F.Au q.1) (g q.1).n (g q.1).ka x) ∧ Links (ob q) ∧
      (∃ y ∈ ob q, digest o (g q.1) true (anc o q.2.1) (ws q) (bl q.2.2) = Leaf.d4 y.2 169) ∧ units q.1 (steps (ob q)) ⊆ X) →
    (∃ q ∈ Q, Lost (g q.1).n (g q.1).ka (hdr o (g q.1) true (anc o q.2.1) (ws q) (bl q.2.2)) (ob q)) ∨
    (∃ q ∈ Q, OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) (stC o (F.at' q.1) 4094 [(ws q).map fun l => (full o false l).1] (anc o q.2.1) q.2.1) (steps (ob q)) (·.calls o) False) ∨
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) o.H (zero o) (clear2 F ch) X (cl2 F) (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) C X (cl1 a F)
      (hon.Safe o P ((v 0).h P) a Ver J ch)) := fun c f e => Classical.or_iff_not_imp_left.2 fun n =>
  whole_R k tr hB ho h.toNode (fun q => (steps (ob q), [_], _)) (cover h) f fun q m => by
    have c := c q m; simp only [nodeR, Bool.and_eq_true, all_eq_true, beq_iff_eq] at c
    obtain ⟨e1, e2, ⟨y, u, e3⟩, e4⟩ := e q m
    have d := (derived hL e1 e2 u (digest_eq.symm.trans e3)).resolve_left fun z => n ⟨q, m, z⟩
    exact ⟨d.1, e4, c.1.1, d.2, by simp [els, opens, unit, Function.comp_def]⟩
end LedgerRules.RecursiveRows
namespace CompiledCircuits.Cfg
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.RecursiveRows LedgerRules.BackendDecider CompiledCircuits.FrameRows CompiledCircuits.MaskedVerifierText List
variable (c : Cfg) (k : ByteArray) (b : ℕ → ByteArray)
def ids5 : List ℕ := [4, 5, 6, 7, 17]
def rk5 (i : ℕ) : ℕ := if i < 6 then 0 else if i < 8 then 1 else 2
def kids5 (i : ℕ) : List (List ℕ) := if i = 6 then [[5, 6, 7, 4], [5, 6, 7, 4]] else if i = 7 then [[5, 6, 7, 4]] else if i = 17 then [[6, 7]] else []
def spShort (i : ℕ) : LedgerRules.BackendDecider.Sp := ⟨i, rk5 i, rk5 i, (kids5 i).length, 3, if i = 17 then #[11, 52, 1, 2, 0, 1, 3 * 2 ^ 32 + 496, 2, 6, 14, 36, 21, 4, 14, 14, 20, 113, 895, 4]
  else #[12, 52, 1, 3, 8, 1, 1 * 2 ^ 32 + 496, 2, 6, 13, 48, 21, 5, 13, 16, 16, 102, 862, 4], b i⟩
def regIds : Array LedgerRules.BackendDecider.Sp := (ids5.map (spShort b)).toArray
/-- SHAKE256 of (2, "td", chaining value of tag 1032) -/
def tau (j : ℕ) : TowerField.K := ((Words.shake256 8 ([2, 116, 100] ++ (tagCv c.nt c.chid 1032).bytes)).getD j 0).toBitVec
def frCfg (i : ℕ) : FrameRows.Cfg := ⟨139, (kids5 i).map (·.map (.ofNat 64)), i ≠ 17, i = 17, .ofNat 64 i, .ofNat 64 (rk5 i), .ofNat 64 (rk5 i), encW (of4 ka), encW (of4 (dk "pq shielded testtd" #[])), Leaf.d4 c.tau 0, Leaf.d4 c.tau 4⟩
def nd5 (i : ℕ) : WideChildrenModel.Nd := ⟨kids5 i, 12, 3, 12, 3, i ≠ 17⟩
def capSlot (i : ℕ) : ℕ := (spShort b i).cap - (spShort b i).zb
def g5 (key : W4) : Rgy := ⟨encW key, encW (of4 ka), 139, 0, 80576, 59552, 17⟩
def vfShort (key : W4) := Vf k (ws4 key) (par (fun s => (s, s.mats)) (regIds b))
/-- advice: frames, relations, the child's verifier (whole, cut, map), signature rows, a free variable, verifier and fold of the nodes -/
structure AdFrames where
  (f a : ℕ → Prog × Lay)
  (gh he : Prog × Lay)
  hm : HiddenVerifierText.Map
  gs : List (Prog × Lay)
  j : ℕ
  v : ℕ → Lay
variable (d : AdFrames)
def pc (p : Prog × Lay) : List ℕ := p.1.port.map (·.2)
def app5 (i : ℕ) : Bool := let F := pc (d.f i); let p := d.a i; let n := capSlot b i
  if i = 4 then (sR c.P c.Au).checkCL c.cv (replicate c.r c.G) (b i) n d.j true p.1 p.2 d.gs && (pc p).take 4 = F.take 4 else if i = 5 then c.checkR (b i) n d.j p.1 p.2 d.gh d.hm d.he && (pc p).take 4 = F.take 4
  else if i = 6 then (mgR c.P).checkC c.cv (b i) n (F.take 8 ++ (F.drop 14).take 4) p.1 p.2 else if i = 7 then (mvR c.P 912).checkC c.cv (b i) n (F.take 8) p.1 p.2 else F.take 4 = (F.drop 4).take 4
/-- copies start at even blocks (matC adds the copy) -/
def even (b : ByteArray) : Bool := wd b 4 = 0 || (range 32).all fun q => let o := (offs b)[q]!; (range (wd b (o + 1))).all fun i => let x := wd b (o + 2 + wd b o + 4 * i) / 256; x < wd b 5 ∨ x % 2 = 0
def one5 (i : ℕ) : Bool := (((spShort b i).ok && even (b i)) && (i < 6 || WideChildrenModel.check (nd5 i) (b i) (capSlot b i) (d.f i).2 (d.v i))) && FrameRows.check (c.frCfg i) (b i) (capSlot b i) (d.f i).1 (d.f i).2 && c.app5 b d i
/-- The test; c and the registry key are its parameters -/
def rec5 (key : W4) : Bool := (c.next c && c.G.port.length = 8) && ((blkOk k && blkEq k) && regKey k (regIds b) = ws4 key) && (par (c.one5 b d) ids5.toArray).all id
variable (o : LedgerRules.Ops W4) (tb : Asg → ℕ → ℕ → UInt64)
def rd5 (i : ℕ) (w : Asg) : List (Step W4) := let v := wit (d.a i).2 decW w
  if i = 4 then (let x := Tr.sin.ofVars (.blank c.P c.Au) v; [.s x.1 x.2]) else if i = 5 then [.v (c.vR (d.a i).2 d.gh (tb w) w).1 (c.vR (d.a i).2 d.gh (tb w) w).2]
  else if i = 6 then [.n mg ((mgR c.P).port (val o) v).tail (mgW c.P v)] else if i = 7 then [.n (mv 912 true) ((mvR c.P 912).port (val o) v).tail (mvW c.P v 912)] else []
def ob5 (x : ℕ × Asg) : Ob := (⟨b x.1, capSlot b x.1, c.frCfg x.1, (d.f x.1).1, (d.f x.1).2, c.rd5 d o tb x.1, true⟩, x.2)
/-- w satisfies all rows under the key: the block matrices of k on each block, the matrices of the file -/
def Rows (i : ℕ) (w : Asg) : Prop := w 168 = 1#64 ∧ (∀ j < capSlot b i, SatK k (RowChecker.blk w j)) ∧ (glueC (b i)).Sat w
/-- the hand-off: D holds the true calls of w on the child's slice -/
def Logs (D : Lg) (w : Asg) : Prop := ∀ j < capSlot b 5, Leaf.Gate Leaf.RealLg (RowChecker.blk w j) → Leaf.Gate (Hy (TowerProofs.ChildLayoutSteps.prim (· ∈ D))) (RowChecker.blk w j)
/-- on the header words of x and of its children, the text of verifier and fold has a solution over real BLAKE3 -/
def Folds (x : ℕ × Asg) : Prop := ∀ z ∈ (WideChildrenModel.stm (nd5 x.1)).zs, z.v ⟨fun i => CompiledCircuits.ev x.2 ((WideChildrenModel.over (d.f x.1).2 (d.v x.1)).var i), realC, fun _ _ => []⟩ = 0
/-- the node's test of a stamp: the slot holds the digest of a stored blob 1 | seal, and nodeR accepts the seal -/
def sealOk (P : Par) (g : Rgy) (vf : ℕ → ℕ → Leaf.Dg → LedgerRules.Bytes → Bool) (st : LedgerRules.Bytes → LedgerRules.Bytes) (p : Pack W4) (e : LedgerRules.Bytes) : Bool :=
  ((bytes (hsh ⟨(st e).toArray⟩)).toList = e && (st e).head? = some 1) && nodeR o P g true (st e).tail vf p
def schDial : Sched := fun _ => (upP c.P c.dial.par, upH (c.dial.h c.P) (c.dial.h (upP c.P c.dial.par)))
instance {ch : List (Blk W4 × List (Mt W4))} : Decidable (LedgerRules.Safe.Fresh ch) := by unfold LedgerRules.Safe.Fresh OneUse; infer_instance
/-- blocks (header, lane bytes, body), newest first -/
def replayA (o P Hs sch L Lb Ck) : (xs : List (((W4 × W4) × W4) × LedgerRules.Bytes × LedgerRules.Bytes)) → Option {r : _ × _ // AcceptedN o P Hs sch L Lb Ck xs r.1 r.2}
  | [] => some ⟨(_, _), .nil⟩
  | x :: l => (replayA o P Hs sch L Lb Ck l).bind fun r => match e : checkNode (P.re (sch r.1.2.1.n).1) o (Hs.re (sch r.1.2.1.n).2) (L r.1.2.1.n) Lb (Ck r.1.2.1.n) r.1.2 x.1 x.2.1 x.2.2 with
    | .ok (_, _) => some ⟨(_, _), .cons r.2 e⟩ | .error _ => none
variable {c k b d} {key : W4} (t : c.rec5 k b d key = true)
include t
theorem partsRegistry : (c.next c = true ∧ c.G.port.length = 8) ∧ (blkEq k = true ∧ regKey k (regIds b) = ws4 key) ∧ ∀ i ∈ ids5, FrameRows.check (c.frCfg i) (b i) (capSlot b i) (d.f i).1 (d.f i).2 = true ∧ c.app5 b d i = true := by
  simp only [rec5, par, one5, Bool.and_eq_true, decide_eq_true_eq, Task.spawn, List.map_toArray, List.all_toArray, List.all_map, all_eq_true, Function.comp, id] at t
  exact ⟨t.1.1, ⟨t.1.2.1.2, t.1.2.2⟩, fun i m => ⟨(t.2 i m).1.2, (t.2 i m).2⟩⟩
omit t in
/-- any node of any registry -/
theorem kid_rows {g b cap F L w} (h : WideChildrenModel.check g b cap F L = true) (one : w 168 = 1#64) (bk : ∀ j < cap, Leaf.BK Leaf.RealLg (RowChecker.blk w j)) (s : (glueC b).Sat w) :
    ∀ z ∈ (WideChildrenModel.stm g).zs, z.v ⟨fun i => CompiledCircuits.ev w ((WideChildrenModel.over F L).var i), realC, fun _ _ => []⟩ = 0 := by
  unfold WideChildrenModel.check at h; generalize WideChildrenModel.stm g = S at h ⊢; generalize (WideChildrenModel.build g).prog = p at h
  exact (check_sound real_graph _ h one bk (tableC_holds s)).1
attribute [local irreducible] WideChildrenModel.check WideChildrenModel.stm in
theorem folds_ok {x : ℕ × Asg} (m : x.1 ∈ ids5) (l : 5 < x.1) (s : Rows k b x.1 x.2) : Folds d x := by
  have bq := (partsRegistry t).2.1.1
  simp only [rec5, par, one5, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Task.spawn, List.map_toArray, List.all_toArray, List.all_map, all_eq_true, Function.comp, id] at t
  exact kid_rows ((t.2 _ m).1.1.2.resolve_left (by omega)) s.1 (fun j l => blk_bk bq (s.2.1 j l)) s.2.2
attribute [local irreducible] Folds Rel.checkCL Rel.checkC checkR FrameRows.check vR DecC glueC tau ka dk
theorem good5 (n : c.ts = 1) {D} (dn : DownR (b 5) (capSlot b 5) (d.a 5).2 d.gh D n) : let I := c.instQ n c.chid QuadByteHash.p12; ∃ tb, ∀ x : ℕ × Asg, x.1 ∈ ids5 → Rows k b x.1 x.2 → (x.1 = 5 → Logs b D x.2) →
    FrameRows.Good Leaf.RealLg I c.P c.Hs c.Au 139 (encW (of4 ka)) (c.ob5 b d I.o tb x) ∧ (x.1 = 5 → c.DecC D (CompiledCircuits.ev x.2 (d.gh.2.var 247)) (tb x.2)) ∧
    ∀ y w, .s y w ∈ c.rd5 d I.o tb x.1 x.2 → x.1 = 4 ∧ ∀ p ∈ SIn.ports (val I.o) c.P c.Au (y, w), ∃ σ ∈ sigs d.gs x.2, c.Ver σ p := by
  intro I; obtain ⟨⟨-, g8⟩, ⟨bq, -⟩, a⟩ := partsRegistry t
  have a5 := (a 5 (by decide)).2; simp only [app5, Nat.reduceEqDiff, ite_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at a5
  obtain ⟨tb, h⟩ := pay_app n real_graph a5.1 dn
  refine ⟨tb, fun ⟨i, w⟩ m s u => ?_⟩
  obtain ⟨f, e⟩ := a i m
  have s : (c.ob5 b d I.o tb (i, w)).Sat Leaf.RealLg := ⟨s.1, fun j l => blk_bk bq (s.2.1 j l), s.2.2⟩
  simp only [ids5, mem_cons, not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl <;> simp only [app5, Nat.reduceEqDiff, ite_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at e
  · refine ⟨⟨s, f, s_app real_graph s f c.au_nat e.1 e.2 rfl, rfl, rfl⟩, nofun, fun y z q => ⟨rfl, fun p r => ?_⟩⟩
    cases mem_singleton.1 q
    exact ver (forall_mem_singleton.2 (s_ver (I := I) real_graph s f c.au_nat g8 e.1 e.2 p r))
  · have z := h _ rfl rfl s ⟨s.1, fun j l => ⟨u rfl j l (s.2.1 j l).1, (s.2.1 j l).2⟩, s.2.2⟩ f e.2 rfl
    exact ⟨⟨s, f, z.2, rfl, rfl⟩, fun _ => z.1, fun _ _ q => nomatch mem_singleton.1 q⟩
  · exact ⟨⟨s, f, mg_app real_graph s f rfl rfl e rfl, rfl, rfl⟩, nofun, fun _ _ q => nomatch mem_singleton.1 q⟩
  · exact ⟨⟨s, f, mv_app (m := 911) real_graph s f rfl rfl e rfl, rfl, rfl⟩, nofun, fun _ _ q => nomatch mem_singleton.1 q⟩
  · exact ⟨⟨s, f, seal_app real_graph s f rfl rfl e rfl, rfl, rfl⟩, nofun, nofun⟩
omit t in
theorem inl_units {u t e} {l : List Ob} (m : Sum.inl (u, e) ∈ LedgerRules.RecursiveRows.units t (FrameRows.steps l)) : ∃ x ∈ l, Sum.inl (u, e) ∈ LedgerRules.RecursiveRows.units t (x.1.read x.2) ∧ ∃ s ∈ x.1.read x.2, (∃ a b, s = .v a b) ∨ ∃ a b, s = .s a b := by
  obtain ⟨s, q, m⟩ := mem_flatMap.1 ((mem_append.1 m).resolve_left (by simp))
  obtain ⟨x, a, q⟩ := mem_flatMap.1 q
  refine ⟨x, a, mem_append_right _ (mem_flatMap.2 ⟨s, q, m⟩), s, q, ?_⟩
  cases s <;> simp at m ⊢
/-- End, on raw blocks, headers, lane bytes and a blob store. The key is that of the files; the child's step is rare on ideal logs. On a log D where it holds: if the node accepts, each stamp passes sealOk,
    and each stamp has a linked list of assignments that satisfy the rows under the key, with D holding the real calls of its pay assignments (assumed: the recursive design's heuristic and the hand-off; Vf and the key only name the case),
    then the lane ran, the nodes meet the texts of verifier and fold, and on a Fresh chain no event on words, or a break. No witness, signature or dial is assumed true. -/
theorem rec5_end : regKey k (regIds b) = ws4 key ∧ ∃ (n : c.ts = 1) (h : ∀ _ : ℕ, c.next c = true), let Dn := fun D => DownR (b 5) (capSlot b 5) (d.a 5).2 d.gh D n
    (∀ Q : ℕ, Q ≤ 2 ^ 131 → TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ Dn ·) ∅ Q (TowerProofs.BlakeCipher.ρ * (Q * (1 / 2 ^ 160) + 1 / 2 * Q ^ 2 / 2 ^ 256))) ∧ ∀ D, Dn D → ∃ tb, ∀ Lb L Ck xs ch s st B (hon : Hon W4) (ob : ℕ × Pack W4 × LedgerRules.Bytes → List (ℕ × Asg)),
    let o := opsQuadK c.nt c.chid c.chid QuadByteHash.p12; let F := fam (cs := fun _ => c) h QuadByteHash.p12; let J := c.P.x ch.length + 2; let C := clear1 F ch ++ (B ++ hon.calls c.d F J); let Q := stamps F.at' (xs.map (·.2.2)) ch
    let g := g5 key; let O := fun q => (ob q).map (c.ob5 b d o tb); let X := Q.flatMap fun q => LedgerRules.RecursiveRows.units q.1 (FrameRows.steps (O q)); let ws := fun q : ℕ × Pack W4 × LedgerRules.Bytes => opens o (F.at' q.1) q.2.1
    Tg B → hon.Ok c.d F → AcceptedN o c.P (c.dial.h c.P) c.schDial L Lb Ck xs ch s → (∀ q ∈ Q, sealOk o (F.at' q.1) g (vfShort k b key) st q.2.1 q.2.2) →
    (∀ q ∈ Q, (∀ x ∈ ob q, x.1 ∈ ids5 ∧ Rows k b x.1 x.2 ∧ (x.1 = 5 → Logs b D x.2)) ∧ Links (O q) ∧ ∃ y ∈ ob q, digest o g true (anc o q.2.1) (ws q) (st q.2.2).tail = Leaf.d4 y.2 169) →
    LaneRun o c.P Lb (xs.map (·.2.1)) ch s.2 ∧ (∀ q ∈ Q, ∀ x ∈ ob q, (x.1 = 5 → c.DecC D (CompiledCircuits.ev x.2 (d.gh.2.var 247)) (tb x.2)) ∧ (5 < x.1 → Folds d x)) ∧ (Fresh ch →
    (∃ q ∈ Q, Lost 139 g.ka (hdr o g true (anc o q.2.1) (ws q) (st q.2.2).tail) (O q)) ∨
    (∃ q ∈ Q, OrBreak LedgerRules.ChainCircuits.ByteBridge.hash (b3in c.nt c.chid) o.H (zero o) (stC o (F.at' q.1) 4094 [(ws q).map fun l => (LedgerRules.RecursiveRows.full o false l).1] (anc o q.2.1) q.2.1) (FrameRows.steps (O q)) (·.calls o) False) ∨
    OrBreak QuadByteHash.p12 (fun y => lanesQuad c.chid y.1 y.2) o.H (zero o) (clear2 F ch) X (cl2 F) (OrBreak LedgerRules.ChainCircuits.ByteBridge.hash (b3in c.nt c.chid) o.H (zero o) C X (cl1 c.d F)
      (hon.Safe o c.P (c.dial.h c.P) c.d (fun y => ∃ q ∈ Q, ∃ w, (4, w) ∈ ob q ∧ ∃ σ ∈ sigs d.gs w, c.Ver σ y) J ch))) := by
  obtain ⟨⟨h, -⟩, ⟨-, rk⟩, a⟩ := partsRegistry t
  obtain ⟨-, n, e1, e2, e3, -⟩ := next_el (cs := fun _ => c) (fun _ => h) 0
  have a5 := (a 5 (by decide)).2; simp only [app5, Nat.reduceEqDiff, ite_true, ite_false, Bool.and_eq_true] at a5
  refine ⟨rk, n, fun _ => h, fun _ l => TowerProofs.Ideal.rare _ (fun _ => id) fun A u => (TowerProofs.Ideal.PrC_empty ..).trans_le (stepR n a5.1 mca l A u), fun D dn => (good5 t n dn).imp fun tb G Lb L Ck xs ch s st B hon ob => ?_⟩
  intro o F J C Q g O X ws hB ho ac nd ex; replace ac := AcceptedN.split (F := F) ac
  have ex' : ∀ q ∈ Q, ∀ x ∈ ob q, _ := fun q m x u => have z := (ex q m).1 x u; G x z.1 z.2.1 z.2.2
  have tr : ∀ {t} {R : Par → Hist → Auth → Prop}, R c.P c.Hs c.Au → R (F.at' t) (upH (c.dial.h c.P) (F.h t)) (F.Au t) := fun {_ R} r => by
    show R (upP _ c.dial.par) (upH _ (Dial.h _ (upP _ c.dial.par))) (quorum c.r c.d); rw [e1, ← e3]; rw [e2] at r; exact r
  refine ⟨ac.2, fun q m x u => ⟨(ex' q m x u).2.1, fun i => folds_ok t ((ex q m).1 x u).1 i ((ex q m).1 x u).2.1⟩, fun fr => bytes_S (dials fun _ => h) (fun u e m => ?_) hB ho real_graph (cv := c.cv) (re := (c.instQ n c.chid QuadByteHash.p12).real) (g := fun _ => g) (Vf := fun _ => vfShort k b key) (fun e => (st e).tail) O ac.1 (fun q m => (Bool.and_eq_true_iff.1 (nd q m)).2) (fun _ => fr) fun q m => ?_⟩
  · obtain ⟨q, mq, m⟩ := mem_flatMap.1 m; obtain ⟨_, y0, m, st, ms, lf⟩ := inl_units m; obtain ⟨x, y, rfl⟩ := mem_map.1 y0
    have z := ex' q mq x y; have i := ((ex q mq).1 x y).1
    have k0 : (c.frCfg x.1).ks = [] := by
      obtain ⟨i', w⟩ := x; simp only [ids5, mem_cons, not_mem_nil, or_false] at i
      rcases i with rfl | rfl | rfl | rfl | rfl; rfl; rfl
      · cases mem_singleton.1 ms; simp at lf
      · cases mem_singleton.1 ms; simp at lf
      · cases ms
    have v := (z.1.2.2.1 [] rfl fun _ _ r => by rw [show (c.ob5 b d _ tb x).1.g.ks = [] from k0] at r; cases r).1; rw [append_nil] at v
    exact allTrue (F := F) (Ver := fun y => ∃ q ∈ Q, ∃ w, (4, w) ∈ ob q ∧ ∃ σ ∈ sigs d.gs w, c.Ver σ y) (tr (R := fun P H A => valid o P H A _ = true) v) (tr (R := fun P _ A => ∀ y w, Step.s y w ∈ _ → ∀ p ∈ SIn.ports (val o) P A (y, w), ∃ q ∈ Q, ∃ w, (4, w) ∈ ob q ∧ ∃ σ ∈ sigs d.gs w, c.Ver σ p)
      fun y' w r p u => ⟨q, mq, x.2, (z.2.2 y' w r).1 ▸ y, (z.2.2 y' w r).2 p u⟩) u e m
  · obtain ⟨-, l, y, u, e⟩ := ex q m
    exact ⟨forall_mem_map.2 fun x r => tr (R := fun P H A => FrameRows.Good _ _ P H A _ _ _) (ex' q m x r).1, l, ⟨_, mem_map_of_mem u, e⟩, fun _ r => mem_flatMap.2 ⟨q, m, r⟩⟩
open LedgerRules.ChainCircuits.TransparentLane in omit t in
/-- with the built lane, the run gives Fresh (to feed rec5_end) and LaneSafe, or a break of SHA-256 -/
theorem net_fresh {ln v0 a f br o ls ch z} (s : c.ok = true) : let q := cfBr (primL ln v0) a f br; let lz := ls.map fun x => (TransparentLane.cutG x).1
    LaneRun o c.P (TransparentLane.laneNet (primL ln v0) o q) ls ch z → ∀ Sh Bx, Sm Bx → let BL := laneB o q Sh Bx (lblks o c.P lz ch)
      OrBreak shaW (shaIn ln) (TransparentLane.shaH ln) (zero o) (BL.map toW) ([] : List Unit) (fun _ => []) (Fresh ch ∧ LaneSafe o c.P q (q.lim BL) Sh lz ch z.1) :=
  fun r Sh _ x => lane_break br_ok (c.ok_P s).on Sh x (net_run _ _ _ r)
#print axioms net_fresh
#print axioms folds_ok
#print axioms good5
#print axioms rec5_end
end CompiledCircuits.Cfg
