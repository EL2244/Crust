import LedgerRules.ServiceGames
import LedgerRules.LiveVirtualSlot
/-! The node with a service: any words and hash, with the virtual slot virtLock on, the byte form on hQuad. -/
namespace LedgerRules.ChainCircuits.ServiceGameFiles
open Safe List
variable {P : Par} {two cv em : Bool} {d m R : Nat} {cap : Option Nat}
variable (P two R em cap) in
/-- the finder of game g on hGap -/
def calls (g : Game) (W : Type) [DecidableEq W] (o : Ops W) (E : Env W) (ms : List (Move (nodeL P (hGap P two R) em cap W o))) : List (Safe.Call W) :=
  match run E (World.start (nodeL P (hGap P two R) em cap W o)) ms with
  | none => []
  | some w => callsAt E ms w (hGapsc o P two R) g
/-- 21 games for any words and hash, up to the finder (.all gives MeetsAll); the nine of class I are among them -/
theorem any_hash (hP : P.Ok) (pv : P.Live) (hl : two = true → P.lag = 0) (mde) (g)
    (hg : g ∉ [Game.reprove, .refork, .bump, .pay, .key, .refee, .agg, .delegAll, .order]) [Flo P (hGap P two R)] :
    MeetsK (nodeL P (hGap P two R) em cap) mde g (calls P two em R cap g) := fun W _ o E _ ev kn ms w r nc => by
  simp only [calls, r] at nc
  have ho := ord_of ev.ord; have law := hGap_sound o two hP R ho ev.num hl
  let N : Slot o P (hGap P two R) := .plain (hGap_sound o two hP R ho ev.num hl) (by rw [pv.vt]; rfl)
  have c : Cx o P _ := ⟨nc, ev.num, hP⟩
  have du := duties_hGap (R := R) (ok := nfIn N (callsAt E ms w (hGapsc o P two R) g)) hP pv hl ho ev.num
  have vp : VirtPub o P := virtPub_empty pv.vt
  have i := run_inv r
  have cl := Variants.ServiceNodeGames.run_wf kn du.pub vp hP law r
  let L := (Variants.lvL (o := o) (P := P) (em := em) (Hs := hGap P two R) (low := fun _ => 0)).prof cap
  cases g
  case faithful => exact Variants.no_faithful L hP law i
  case stateless => exact Variants.no_stateless (X := kind P _ em cap W o)
  case prune => exact Variants.ServiceNodeGames.run_prune L hP _ du.prune du.pub vp kn r
  case canon => exact Variants.ServiceNodeGames.no_canon ev i
  case deleg => exact Variants.ServiceNodeGames.no_deleg kn du.pub vp hP law i cl
  case sync | syncList => exact Variants.ServiceNodeGames.no_sync L kn du.pub du.sync.plain ev _ du.decl vp pv.dI pv.n pv.win c i cl (Subset.refl _) (by decide)
  case spend | burn | receive | survive | roadblock =>
    exact Variants.live_X L _ du.decl pv.n pv.win ev c r (by decide) (fun q => absurd q (by decide)) (Subset.refl _)
  case reprove | refork | bump | pay | key | refee | agg | delegAll | order => exact absurd (by decide) hg
  all_goals exact X.no_win (X := kind P _ em cap W o) (N := N) like c (Subset.refl _) i ev mde _ (by decide)
theorem class_one [Flo P (hGap P two R)] (hP : P.Ok) (pv : P.Live) (hl : two = true → P.lag = 0) (mde) (g : Game) (h : g.classI = true) :
    MeetsAll (nodeL P (hGap P two R) em cap) mde g 0 (2 ^ 256) 1 fun W _ o E ms => (calls P two em R cap g W o E ms).map fun a => .h a.1 a.2 :=
  (any_hash (R := R) hP pv hl mde g (by revert h; cases g <;> decide)).all
/-- the virtual slot virtLock (the payment protocol's LOCK and STEP) on in consensus; honest wallets build no virtual action -/
theorem slotLock {age dp} (hP : P.Ok) (hV : P.vt = virtLock age dp) (hN : 0 < P.maxN) (hw : P.win.toNat < 2 ^ 63) (hd : P.dI ≤ 3 * P.dH + 10)
    (hl : two = true → P.lag = 0) (mde) [Flo P (hGap P two R)] : ∀ g ∈ Variants.ServiceNodeGames.sixteen ++ .graft :: integrity, LedgerRules.Solo (nodeL P (hGap P two R) em cap) mde g :=
  fun g hg lt _ _ _ _ t r => have ev := envOk_sym t; have ho := ord_of ev.ord
  (mem_append.1 hg).elim (fun q => Variants.ServiceNodeGames.live_prof (N := .u (hGap_sound _ two hP R ho ev.num hl) hV) (hGap_law _ two hP R ho ev.num hl)
    ⟨(decl_hGap hP hl).any _, hGap_prune hP ho ev.num hl, hGap_pub two R, hGap_sync hP ho hl hd⟩ ⟨hV ▸ virtLock_nat age dp, hN, hw, hd⟩ ev knows_sym
    idxInj_sym ⟨nc_sym lt _, ev.num, hP⟩ r q (fun _ => Variants.tmp_sym _ hP (run_inv r)) (Subset.refl _))
    (X.no_win (X := kind P _ em cap _ _) (N := .u (hGap_sound _ two hP R ho ev.num hl) hV) like ⟨nc_sym lt _, ev.num, hP⟩ (Subset.refl _) (run_inv r) ev mde g)
theorem calls_core {W : Type} [DecidableEq W] {o : Ops W} {E : Env W} {ms} {w : World (nodeL P (hQuad P two cv d m R) em cap W o)}
    (fam : Safe.Call W → Bool) (hf : ∀ rows vs, ∀ c ∈ fileW o P two vs ++ chkW o P d m rows, fam c = true) (g) :
    callsAt E ms w (hQuadCalls o P two cv d m R ((callsAt E ms w (hQuadAll o P two cv d m R) g).filter fam)) g = callsAt E ms w (hQuadAll o P two cv d m R).core g := by
  suffices ∀ L, Sp L (callsAt E ms w (hQuadAll o P two cv d m R) g) (callsAt E ms w (hQuadCalls o P two cv d m R (L.filter fam)) g) _ from this _ (Subset.refl _)
  intro L
  have z : ∀ {a b : List (Safe.Call W)}, Sp L a b b := fun _ => rfl
  have ch : ∀ c, Sp L (chainC (hQuadAll o P two cv d m R) c) (chainC (hQuadCalls o P two cv d m R (L.filter fam)) c)
      (chainC (hQuadAll o P two cv d m R).core c) := fun c => .app (.app z fun s =>
    ite_eq_left fun _ q => mem_filter.2 ⟨s q, hf [] _ _ (mem_append_left _ q)⟩) z
  have wt : ∀ y, Sp L (witC (hQuadAll o P two cv d m R) y) (witC (hQuadCalls o P two cv d m R (L.filter fam)) y)
      (witC (hQuadAll o P two cv d m R).core y) := fun y => by
    unfold witC; split
    · exact .app z (.app z fun s => ite_eq_left fun _ q => mem_filter.2 ⟨s q, hf _ [] _ (mem_append_right _ q)⟩)
    · exact z
    · exact z
  have vr : ∀ ks nk q ck p a sg f n, Sp L (versC (hQuadAll o P two cv d m R) ks nk q ck p a sg f n)
      (versC (hQuadCalls o P two cv d m R (L.filter fam)) ks nk q ck p a sg f n) (versC (hQuadAll o P two cv d m R).core ks nk q ck p a sg f n) :=
    fun _ _ _ _ _ _ _ _ _ => .app z (.flat fun y => by cases y <;> first | exact wt _ | exact z)
  have sw : ∀ u n a x, Sp L (Variants.sweepC (X := kind P _ em cap W o) E u (hQuadAll o P two cv d m R) n a x)
      (Variants.sweepC E u (hQuadCalls o P two cv d m R (L.filter fam)) n a x) (Variants.sweepC E u (hQuadAll o P two cv d m R).core n a x) :=
    fun _ _ _ _ => .app z (.flat fun _ => .flat fun _ => vr _ _ _ _ _ _ _ _ _)
  have bs := Sp.app (Sp.flat (l := w.nodes) fun n => ch n.chain) (Sp.flat (l := wits w) wt)
  unfold callsAt; split
  · unfold Variants.ServiceNodeGames.profC; split
    iterate 2 exact .app bs (.flat fun _ => .flat fun _ => .flat fun _ => sw _ _ _ _)
    iterate 4 exact z
    unfold Variants.allC; split
    iterate 3 exact z
    refine .app (.app (.app (.app (.flat fun _ => ch _) z) z) (.flat wt)) (.flat fun n => ?_)
    unfold Variants.gameC; split
    iterate 2 exact .flat fun _ => sw _ _ _ _
    · exact z
    iterate 2 exact .flat fun _ => ch _
    exact .flat fun _ => .flat fun _ => .flat fun _ => .app z (.flat fun _ => vr _ _ _ _ _ _ _ _ _)
  · exact .app (.app (.app (.flat fun _ => ch _) z) z) (.flat wt)
/-- BYTES. L = the 21-lane inputs of the slot's calls, D = the core's calls, both programs of the run.
    No collision or zero of Kp on L, no collision or preimage of 0 (liveness: or of all-ones) on D: no win of 25 games. -/
theorem bytesQuad [Flo P (hQuad P two true d m R)] (net : UInt64) (chid pk : W4) (Kp : List U → W4) (h : P.QuadOk two true d m R) {E : Env W4} (ev : EnvOk (opsQuadK net chid pk Kp) E) {Q}
    (kn : Knows (opsQuadK net chid pk Kp) E Q) (ix : IdxInj (opsQuadK net chid pk Kp) E) {ms w}
    (r : run E (World.start (nodeL P (hQuad P two true d m R) em cap W4 (opsQuadK net chid pk Kp))) ms = some w)
    (mde) {g} (hg : g ∈ Variants.ServiceNodeGames.sixteen ++ .graft :: integrity)
    (tmp : g ∈ [Game.reprove, .refork, .bump] → Variants.Tmp (X := kind P _ em cap _ _) E w (Variants.lvL.prof cap)) :
    let o := opsQuadK net chid pk Kp; let S := hQuadAll o P two true d m R
    let L := ((callsAt E ms w S g).filter wfB).map fun c => lanesQuad pk c.1 c.2; let D := callsAt E ms w S.core g
    (∀ a ∈ L, ∀ b ∈ L, Kp a = Kp b → a = b) → (∀ a ∈ L, Kp a ≠ .z) → NC o.H (zero o) D →
    (g ∈ Variants.ServiceNodeGames.sixteen → ∀ c ∈ D, o.H c.1 c.2 ≠ oneQuad (val o)) → win mde E w g = false := fun i z => by
  rw [← calls_core wfB fun rows vs c q => (wfB_iff c).2 (slot_wf net chid pk Kp rows vs c q)]
  exact gamesQuad h ev (opsQuad_split net chid pk Kp h.ok) (nc_of_lanes net chid pk Kp (fun c q => (wfB_iff c).1 (mem_filter.1 q).2)
    (fun _ a _ b => i _ (mem_map_of_mem a) _ (mem_map_of_mem b)) fun _ a => z _ (mem_map_of_mem a))
    r kn ix mde hg (fun _ => opsQuad_ends net chid pk Kp) tmp
/-- the tie to bytes: the games' apply is Blk.pass and the design's apply; what checkBytes takes passes at em = true (the parser refuses empty stamps) -/
theorem apply_iff {W : Type} [DecidableEq W] {o : Ops W} {Hs s b s'} : (∃ r, (nodeL P Hs em cap W o).apply s b = some (s', r)) ↔
    Blk.pass o P em b = true ∧ apply o P Hs s b = .ok s' :=
  ⟨fun ⟨_, h⟩ => ⟨(X.appV (low := fun _ => 0) (ar := arch o P Hs) h).1, (like (cap := cap)).apply h⟩,
   fun ⟨a, h⟩ => ⟨_, (X.appV' (low := fun _ => 0) (ar := arch o P Hs) a).trans (Variants.appK (low := fun _ => 0) h)⟩⟩
theorem bytes_pass {o Hs L Ln Check s x s' b ms} (h : checkBytes P o Hs L Ln Check s x = .ok (s', b, ms)) : Blk.pass o P true b = true := by
  obtain ⟨_, _, _, _, _, _, r⟩ := checkBytes_sound _ _ _ _ _ h
  refine Bool.and_eq_true_iff.2 ⟨r, all_eq_true.2 fun k m => ?_⟩
  unfold checkBytes at h
  split at h; · cases h
  split at h; · cases h
  next ws _ a _ l c =>
  have e : b = l.map (·.1) := by
    split at h; rotate_left; · cases h
    split at h; · cases h
    split at h <;> cases h; rfl
  obtain ⟨y, u, rfl⟩ := mem_map.1 (e ▸ m)
  have := ((packC_ok P).1 (((blkC_ok P).1 ((blkC P).enc_parse a).1).1.2 _ (mapM_res c ▸ mem_map_of_mem (f := fun y : Pack W4 × Bytes => ChainCircuits.wire y.1 y.2) u))).2.1.1
  cases q : y.1 <;> simp_all [ChainCircuits.wire]
/-- Params is met at the standard dials on hQuad with 16,384 rows -/
theorem params16 : Params (nodeL .stdFour (hQuad .stdFour false cv 13 8 16384) em cap Term symOps) = true := params.trans (by cases cv <;> decide +kernel)
end LedgerRules.ChainCircuits.ServiceGameFiles
#print axioms LedgerRules.ChainCircuits.ServiceGameFiles.class_one
#print axioms LedgerRules.ChainCircuits.ServiceGameFiles.slotLock
#print axioms LedgerRules.ChainCircuits.ServiceGameFiles.bytesQuad
#print axioms LedgerRules.ChainCircuits.ServiceGameFiles.apply_iff
#print axioms LedgerRules.ChainCircuits.ServiceGameFiles.bytes_pass
#print axioms LedgerRules.ChainCircuits.ServiceGameFiles.params16
