import RecursiveGate.OnlyListedTables
import RecursiveGate.RegistryTestEnd
/-! The closed chain: tests alone give the end of rec_chainP for a chain of one recursive row, on the listed tables and calls, resting only on SHA-256 on the lane's list and inside DevX. -/
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace CompiledCircuits.Cfg
attribute [-instance] CompiledCircuits.DerivationTables.shpBuilt
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List LedgerRules.ChainCircuits.TransparentLane LedgerRules.ChainCircuits.DevicePress LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits.FrameRows TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes CompiledCircuits.DerivationTables
open RecursiveGate hiding Asg Rg
variable {σ τ ρ : Type} (b : Ln3 σ τ ρ) (g : TowerProofs.Rows.D → Option Crt) (sh : TowerProofs.Rows.D → Rgy) (ex : TowerProofs.Rows.D → Ex) (m : PS W4) (cap cbLn : ℕ) (L : Lim) (S : TowerProofs.Rows.D → Shp) (z : TowerProofs.Rows.D → Fs) (ct : TowerProofs.Rows.D → ℕ → LedgerRules.BackendDecider.CarryBlocks.Ct) (sv : TowerProofs.Rows.D → AdQ) (ad : TowerProofs.Rows.D → ℕ → RecursiveVerifier.NodeText.S → GenericNodeText.AdC)
def tabled (A : Array LedgerRules.BackendDecider.Ws) (T : ℕ → ℕ → UInt64) (n a : ℕ) : UInt64 := if n < A.size ∧ a < 512 then (A.getD n #[]).getD a 0 else T n a
def rowsA (R : ℕ) (T : ℕ → ℕ → UInt64) : Array LedgerRules.BackendDecider.Ws := RecursiveGate.par R fun n => HonestCodewords.tab 512 (T n)
theorem tabled_eq (R T) : tabled (rowsA R T) T = T := funext₂ fun n a => by
  unfold tabled; split; swap; rfl
  obtain ⟨u, v⟩ := ‹_ ∧ _›; rw [rowsA, Array.getD_eq_getD_getElem? (i := n), par_get, if_pos (by simpa [rowsA, RecursiveGate.par] using u), Option.getD_some, HonestCodewords.tab_get _ _ v]
section
variable [N : Shp] (c : Cfg) (Z : Fs) (I : Inst) (Y : List (ℕ × Asg)) (P : List HistoryLog.Pf) (P' : List ServiceLog.Pf)
/-- all calls that the end can name from the tables Y and the children's tables -/
def bigD : Cs W4 := ((DerivationTables.pool c Z I Y).flatMap (·.2.2)).flatMap (·.calls I.o c.d 1) ++ (((⟨[], 0, #[]⟩ :: P).map fun p => (p, rowsA 16384 (HistoryLog.TX p.e p.S))).flatMap (fun a => cal c Z I (fun _ _ => tabled a.2 (HistoryLog.TX a.1.e a.1.S)) Y) ++
  (P'.map fun p => (p, rowsA 4096 (ServiceLog.TX p.e p.S))).flatMap fun a => (c.tabSv (tabled a.2 (ServiceLog.TX a.1.e a.1.S))).calls I.x.o)
/-- The test of the remaining cases: D0 = the calls of the chain, M = the stamps' headers; f gives the distinct calls, their places, and the calls by digest -/
def shutB (D0 : Cs W4) (M : List (ℕ × (ℕ → TowerField.K))) (f : Cs W4 → (Array (Call W4) × (Call W4 → ℕ)) × (W4 → Option (Call W4)) × (W4 → Option (Call W4))) : Bool := let D := D0 ++ bigD c Z I Y P P'; let o := opsQuadK c.nt c.chid c.chid QuadByteHash.p12; let u := f D
  ((D.all fun a => u.1.1[u.1.2 a]? = some a) && (ncB o.H (zero o) u.2.1 u.1.1.toList && ncB I.x.o.H (zero I.o) u.2.2 u.1.1.toList)) && keptC c Z Y && M.all (keptB c.nt c.chid · (DerivationTables.pool c Z I Y))
variable {c Z I Y P P'} {X : List (ℕ × Asg)} (s : X ⊆ Y)
omit N in
theorem fm {α β} {a b : List α} (f : α → List β) (s : a ⊆ b) : a.flatMap f ⊆ b.flatMap f := fun _ m => let ⟨x, u, v⟩ := mem_flatMap.1 m; mem_flatMap.2 ⟨x, s u, v⟩
omit N in
theorem brk_shut {net chid pk Kp f D E Q} (s : E ⊆ D) (h : ncB (opsQuadK net chid pk Kp).H (zero (opsQuadK net chid pk Kp)) f D = true) : BrkD net chid pk Kp E Q → Q := no_brk s h
theorem sv_sub {E find F G σ T k} (h : ServiceLog.allB E find c.chid P' = true) (e : Same (Calls F E find) G) (d : c.DecSK G σ T) : rt I.x.o k ((c.tabSv T).calls I.x.o) ⊆ bigD c Z I Y P P' := fun _ m => by
  obtain ⟨_, d, rfl⟩ := d; obtain ⟨p, u, v⟩ := ServiceLog.dec_file h e d; rw [v] at m
  exact mem_append_right _ (mem_append_right _ (mem_flatMap.2 ⟨_, mem_map_of_mem u, by rw [tabled_eq]; exact rt_sub m⟩))
include s
theorem pool_sub : DerivationTables.pool c Z I X ⊆ DerivationTables.pool c Z I Y := map_subset _ (filter_subset _ s)
theorem lostP_sub {m} : LostP c.nt c.chid m (DerivationTables.pool c Z I X) → LostP c.nt c.chid m (DerivationTables.pool c Z I Y) := have e := cons_subset_cons m (fm _ (pool_sub s))
  .imp (fun ⟨a, p, b, q, r⟩ => ⟨a, e p, b, e q, r⟩) fun ⟨x, p, r⟩ => ⟨x, pool_sub s p, r⟩
theorem lostC_sub : LostC c Z X → LostC c Z Y := fun ⟨w, m, h⟩ => have u : cach c Z X ⊆ cach c Z Y := map_subset _ (filter_subset _ s); have e := cons_subset_cons _ (fm _ u)
  ⟨w, s m, h.imp (fun ⟨a, p, b, q, r⟩ => ⟨a, e p, b, e q, r⟩) fun ⟨x, p, r⟩ => ⟨x, u p, r⟩⟩
theorem cal_sub {E find F G tb} (h : HistoryLog.allB E find c.chid P = true) (e : Same (Calls F E find) G) (d : Dec c Z tb X G) : cal c Z I tb X ⊆ bigD c Z I Y P P' := fun a m => by
  have k : ∀ p ∈ (⟨[], 0, #[]⟩ :: P : List HistoryLog.Pf), a ∈ cal c Z I (fun _ _ => HistoryLog.TX p.e p.S) Y → a ∈ bigD c Z I Y P P' := fun p u v => mem_append_right _ (mem_append_left _ (mem_flatMap.2 ⟨_, mem_map_of_mem u, by rwa [tabled_eq]⟩))
  rcases mem_append.1 m with m | m; exact k _ (.head _) (mem_append_left _ (fm _ (fm _ (fm _ (fm _ (pool_sub s)))) m))
  obtain ⟨⟨j, w⟩, u, v⟩ := mem_flatMap.1 m
  have t : ∀ {σ}, c.DecK G σ (tb j w) → a ∈ bigD c Z I Y P P' := fun ⟨_, d, r⟩ => have ⟨p, x, y⟩ := HistoryLog.dec_file h e d; k p (.tail _ x) (mem_append_right _ (mem_flatMap.2 ⟨_, s u, by rw [← y, ← r]; exact v⟩))
  by_cases x : j = 1; subst x; exact t ((d w).1 u)
  by_cases y : j = 5; subst y; exact t ((d w).2 u)
  exact k _ (.head _) (mem_append_right _ (mem_flatMap.2 ⟨_, s u, by simpa only [calC, calP, x, y, ite_false] using v⟩))
end
variable {b g sh ex m cap cbLn L S z ct sv ad}
set_option maxHeartbeats 800000 in
open Classical in
attribute [local irreducible] DevX GivesKS UnitsS tabX LostP LostC FrameRows.GoodFrame Files TwoLoose bigD forW rootW onFile ncB keptB keptC HistoryLog.allB ServiceLog.allB RootCheck.name RootCheck.calls mixAll treeW HiddenChild.okAll ServiceTables.okAll CompiledPolyTest.omOk ServicePolyTest.omOk ckK okKS kA LedgerRules.RecursiveRows.RecursiveSoundness.Tied recOk DerivationTables.blkW DerivationTables.kept DerivationTables.Rows DerivationTables.Logs checkSv AllSK DecSK tabSv BrkD Dec cal Svc Ver sgs Links DerivationTables.pool AllK digest hdr FrameRows.trap rt cE KeyHit Gt.ok Gt.Loc Gt.Lists Gt.Vf nodeR recWide RootCheck.topB fitB mixX MaskedVerifierText.firstOk IndexedVerifierText.firstOk RootCheck.rootB RootCheck.rgy in
theorem closed_chain (o : mixAll b [] g sh ex m cap cbLn L S z ct sv ad = true) (i : isC ex b = true) : ∃ k : tabX b [] ex = true, let h := tab_ex k; let cs := cfg b []; let W := rw b []; let I := I0 h; let c := cs 0; let F := fam h QuadByteHash.p12; let A := tableOf b [] ex m cap
    let kc := fun r => isC ex ([b].getD r b); let cy := fun t => kc (idx ([] : List (Ln3 σ τ ρ)) t); let gy := fun t => rgy sh (W (idx ([] : List (Ln3 σ τ ρ)) t)).pin; let Z := fun t => z (W (idx ([] : List (Ln3 σ τ ρ)) t)).pin; let N := fun t => S (W (idx ([] : List (Ln3 σ τ ρ)) t)).pin; let Γ := fun t => gtH (S := N t) (cs t) (Z t) (ct (W (idx ([] : List (Ln3 σ τ ρ)) t)).pin) (ad (W (idx ([] : List (Ln3 σ τ ρ)) t)).pin) (decW (gy t).key)
    ∀ (st : LedgerRules.Bytes → LedgerRules.Bytes) Ck ln v0 sub must, let q := laneC b [] ln v0 sub must
    ∀ ls ch s Ak Q0, AccX I c.P (H0 cs) (schC cs) (brAt b [] ex) (fun _ => L) (laneNet (primL ln v0) I.o q) Ck (fun t y => !cy t || sealOk I.o (cs t).P (gy t) (Γ t).Vf st y.1 y.2) ls ch s Ak Q0 →
    let Q := Q0.filter (cy ·.1); let vs := viewsM I.o c.P (ch.map (mb I.o)); let as := (archS I.o c.P (H0 cs) F.sch (ch.map (mb I.o))).ancs
    let D0 := ((range (3 + 5)).map fun j => ca (emp I.o j) (emp I.o j)) ++ (ancsC I.o c.P as ++ filesCQuad I.o false (setOf c.P false vs) (c.P.x vs.length))
    let D1 := D0 ++ Q.flatMap fun y => (evH I.o (F.at' y.1) y.2.1 [] []).own I.o (F.at' y.1) 4094 y.2.1
    ∀ n Fl E find (ix : TowerField.K → ℕ) P P' (J : ℕ × Pack W4 × LedgerRules.Bytes → ℕ) f, forW (Γ 0) n Fl E find (ix · % n) = true → kidsB E find c.chid P P' = true → (∀ y ∈ Q, (Fl (J y)).e = (st y.2.2).tail ∧ rootW (Γ 0) n Fl (gy 0) I.o 0 0 true (anc I.o y.2.1) (opens I.o c.P y.2.1) (J y) = true) →
    shutB (N := N 0) c (Z 0) I (onFile (Γ 0) n Fl) P P' D1 (Q.map fun y => ((gy 0).n, hdr I.o (gy 0) true (anc I.o y.2.1) (opens I.o (F.at' y.1) y.2.1) (st y.2.2).tail)) f = true →
    ∃ (X : ℕ × Pack W4 × LedgerRules.Bytes → List (ℕ × Asg)) (tb : ℕ → _) (ts : ℕ → Asg → _), (let Cs := Calls (treeW (Γ 0).R Fl) E find; ∀ y ∈ Q, (Γ 0).Lists ((Γ 0).Blocks Cs) (WB realC Cs) ((Γ 0).nm (gy 0) I.o c.P y.2.1 (st y.2.2).tail).1 (X y) ∧ X y ⊆ onFile (Γ 0) n Fl) ∧
    let ob := fun y => DerivationTables.pool (S := N y.1) (cs y.1) (Z y.1) I (X y); let sp := fun y => (ob y).flatMap (·.2.2); let sg := fun t a u => decide (∃ y ∈ Q, y.1 = t ∧ ∃ x ∈ X y, ∃ v ∈ sgs (cs t) (Z t).d x.1 x.2, (cs t).Ver v (a, u))
    let Ds := Q.flatMap fun y => ((X y).filter (·.1 = 3)).flatMap fun x => rt I.x.o ChildRows.KA0 (((cs y.1).tabSv (ts y.1 x.2)).calls I.x.o)
    let D := D0 ++
      (Q.flatMap (fun y => (evH I.o (F.at' y.1) y.2.1 (sp y) []).own I.o (F.at' y.1) 4094 y.2.1 ++ (sp y).flatMap (·.calls I.o c.d 1)) ++ (Q.flatMap (fun y => cal (S := N y.1) (cs y.1) (Z y.1) I (tb y.1) (X y)) ++ Ds))
    D ⊆ D1 ++ bigD (N := N 0) c (Z 0) I (onFile (Γ 0) n Fl) P P' ∧ ∀ Sh Bx, Sm Bx → let lz := ls.map fun x => (cutG x).1; let BL := laneB I.o q Sh Bx (lblks I.o c.P lz ch)
    OrBreak shaW (shaIn ln) (shaH ln) (zero I.o) (BL.map toW) ([] : List Unit) (fun _ => []) (LaneSafe I.o c.P q (q.lim BL) Sh lz ch s.2.1 ∧ ∃ R0, ∀ R ≥ R0, DevX cy h A sg ch D Q (fun y => (sp y).flatMap (·.base)) (fun _ => []) R) := by
  obtain ⟨k, -, a, -, _, _, -, e⟩ := rec_chainP o; refine ⟨k, ?_⟩; intro h cs W I c F A kc cy gy Z N Γ st Ck ln v0 sub must q ls ch s Ak Q0 ac Q vs as D0 D1 n Fl E find ix P P' J f w kb r u
  have t : (Γ 0).ok = true := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (a 0 i).2.1).1).2
  obtain ⟨G, sm, ak, as', lc⟩ := one_calls t w kb; obtain ⟨tb, ts, e⟩ := e G ak as'
  obtain ⟨X, x, d, d', e⟩ := (e (fun _ => 0) (fun _ => 0) st Ck (fun _ _ j => nomatch i.symm.trans j) ln v0 sub must ls ch s Ak Q0 ac _ sm fun y v => by have := lc _ _ _ _ _ (r y v).2; rw [(r y v).1] at this; exact this)
  have sb := fun y v => only_file t w (r y v).2 (by rw [(r y v).1]; exact x y v)
  simp only [shutB, kidsB, Bool.and_eq_true, all_eq_true, forall_mem_map, decide_eq_true_eq] at u kb
  refine ⟨X, tb, ts, fun y v => ⟨x y v, sb y v⟩, ?_⟩; intro ob sp sg Ds D; letI := N 0
  have z : D ⊆ D1 ++ bigD c (Z 0) I (onFile (Γ 0) n Fl) P P' := append_subset.2 ⟨fun a v => mem_append_left _ (mem_append_left _ v), append_subset.2 ⟨fun a v => ?_, append_subset.2 ⟨fun a v => ?_, fun a v => ?_⟩⟩⟩
  rotate_left
  · obtain ⟨y, p, v⟩ := mem_flatMap.1 v
    exact (mem_append.1 v).elim (fun v => mem_append_left _ (mem_append_right D0 (mem_flatMap.2 ⟨y, p, (v : a ∈ (evH I.o (F.at' y.1) y.2.1 [] []).own I.o (F.at' y.1) 4094 y.2.1)⟩))) fun v => mem_append_right _ (by unfold bigD; exact mem_append_left _ (fm _ (fm _ (pool_sub (sb y p))) v))
  · obtain ⟨y, p, v⟩ := mem_flatMap.1 v; exact mem_append_right _ (cal_sub (sb y p) kb.1.2 sm (d y p) v)
  · obtain ⟨y, p, v⟩ := mem_flatMap.1 v; obtain ⟨⟨_, w⟩, j, v⟩ := mem_flatMap.1 v; have j := mem_filter.1 j; cases of_decide_eq_true j.2; exact mem_append_right _ (sv_sub kb.2.2 sm (d' y p w j.1) v)
  refine ⟨z, fun Sh Bx sm' => (e Sh Bx sm').imp_left (.imp_right fun v => ?_)⟩
  replace z : D ⊆ _ := fun a v => Array.mem_toList_iff.2 (Array.mem_of_getElem? (u.1.1.1 a (z v)))
  obtain ⟨y, p, v⟩ | ⟨y, p, v⟩ | v := brk_shut (by split; exacts [nofun, z]) u.1.1.2.1 v
  exacts [(v.elim (no_hit (List.Subset.trans rt_sub z) u.1.1.2.2) fun v => no_lostC u.1.2 (lostC_sub (sb y p) v)).elim, (no_lost (u.2 y p) (lostP_sub (sb y p) v)).elim, by rw [(filter_eq_nil_iff (l := range _)).2 fun j l => by cases mem_singleton.1 l; show ¬ (!isC ex b) = true; rw [i]; nofun] at v; exact v]
#print axioms closed_chain
end CompiledCircuits.Cfg
