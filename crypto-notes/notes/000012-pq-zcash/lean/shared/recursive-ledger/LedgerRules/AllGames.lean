import LedgerRules.SyncGamesLemmas
import LedgerRules.NodeOrderWithEnds
import LedgerRules.SortingFormGames
/-! All 30 games with the full job, 29 without; both modes; hGap and hQuad. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.Variants.CoreGames
open Safe List
open Safe.X.SignedPlans (coreX extB)
section
variable [SvOrd] {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {em : Bool} {Hs : Hist} {low : W → U} {full : Bool} {Q : W → Prop} {E : Env W} {mde : Mode}
  {w : World (cB o P em Hs low full)} {Gh : Ghost (cB o P em Hs low full)} {N : Slot o P Hs} {D : List (Safe.Call W)}
variable (E w Gh) in
def safeC (S : SC o P Hs) : List (Safe.Call W) := X.SignedPlans.runB (X := extB o P em Hs low (arch o P Hs) full) S E w Gh ++ (wits w).flatMap (X.SignedPlans.witB S)
variable (E w Gh) in
def callsB (sm : P.maxN < 32768) (S : SC o P Hs) (g : Game) : List (Safe.Call W) := if g ∈ eleven then allC E w Gh (lvB sm) S g else
  if g = .sync ∨ g = .syncList then syncC E w S else if g = .agg then aggAll w (lvB sm) S else safeC E w Gh S
/-- any slot with its duties, any words and hash -/
theorem one_B (sm : P.maxN < 32768) (law : Law o P Hs) (dp : DeclP law) (pl : PubLaw o P Hs) (vp : VirtPub o P) (ek : EnvOk o E) (kn : Knows o E Q) {ms}
    (r : run E (World.start (cB o P em Hs low full)) ms = some w) (c : Cx o P (safeC E w (ghost E ms) N.sc)) {g : Game} (hg : g.classI = true) : win mde E w g = false := by
  cases g
  case prune => exact run_prune (lvB sm) c.ok law dp pl vp kn r
  case canon => exact no_canon ek (run_inv r)
  case faithful => exact no_faithful (lvB sm) c.ok law.toSound (run_inv r)
  all_goals first | exact absurd hg (by decide) | exact X.SignedPlans.no_win (N := N) (lvB sm).like c (Subset.refl _) (run_inv r) ek mde _ (by decide)
/-- any slot with its duties, any words and hash: all games but key and refee -/
theorem any_B [Flo P Hs] (sm : P.maxN < 32768) (law : Law o P Hs) (dp : DeclP law) (pl : PubLaw o P Hs) (sl : SyncLawS o P Hs) (pv : P.LiveV) (ek : EnvOk o E)
    (kn : Knows o E Q) (ix : IdxInj o E) {ms} (r : run E (World.start (cB o P em Hs low full)) ms = some w) {g} (c : Cx o P (callsB E w (ghost E ms) sm N.sc g))
    (dl : Decl law (nfIn N (callsB E w (ghost E ms) sm N.sc g))) (hg : g ∉ [.key, .refee]) (d : g = .delegAll → full = true)
    (tmp : g ∈ [Game.reprove, .refork, .bump, .order, .delegAll] → Tmp E w (lvB sm)) : win mde E w g = false := by
  have i := run_inv r
  have vp : VirtPub o P := virtPub_nat pv.vt
  have cl := run_wf kn pl vp c.ok law.toSound r
  by_cases h : g ∈ eleven
  · exact live_like _ law dl pv.n pv.win ek ix c r h (fun q => tmp (by revert q; cases g <;> decide)) (Perm.of_eq (if_pos h)).symm.subset
  cases g
  case prune => exact run_prune (lvB sm) c.ok law dp pl vp kn r
  case canon => exact no_canon ek i
  case deleg => exact no_deleg kn pl vp c.ok law.toSound i cl
  case order => exact no_order kn pl vp c.ok law.toSound i cl (tmp (by decide))
  case delegAll => cases d rfl; exact no_delegAll kn pl vp c.ok law.toSound ek i cl (tmp (by decide))
  case agg => exact no_aggB (N := N) ek law vp pl sl.kept.1 kn r c
  case sync | syncList => exact no_sync (lvB sm) kn pl sl ek law dl vp pv.dI pv.n pv.win c i cl (Subset.refl _) (by decide)
  all_goals first | exact absurd (by decide) hg | exact absurd (by decide) h | exact X.SignedPlans.no_win (N := N) (lvB sm).like c (Subset.refl _) i ek mde _ (by decide)
/-- on free terms: also key and refee -/
theorem terms_B [Flo P Hs] (sm : P.maxN < 32768) (hP : P.Ok) (pv : P.Live) (op : ∀ lt p, Key.Open (symOps lt) P Hs (Key.Pub p)) {lt a b ms w} (t : StrictTotal lt)
    (law : Law (symOps lt) P Hs) (dl : ∀ ok, Decl law ok) (dp : DeclP law) (pl : PubLaw (symOps lt) P Hs) (sl : SyncLawS (symOps lt) P Hs)
    (nf : ∀ mk j, ∃ t xs, (t = DomainTagNumber.nf ∨ 64 ≤ t) ∧ Hs.Nf (val (symOps lt)) mk j = .h t xs)
    (r : run (symEnv a b lt) (World.start (nodeHE P Hs em full Term (symOps lt))) ms = some w) {g} (d : g = .delegAll → full = true) : win mde (symEnv a b lt) w g = false := by
  have nv : P.vt.on = false := by rw [pv.vt]; rfl
  have ev : EnvOk _ (symEnv a b lt) := envOk_sym t
  by_cases k : g = .key
  · exact k ▸ X.SignedPlans.key_X (Y := fun _ _ o => extB o P em Hs (fun _ => 0) (arch o P Hs) full) op
      (fun _ _ _ h D => X.SignedPlans.dutyB (X.dutyL (fun _ _ _ _ m j _ _ => h.nf m j) (X.dutyV h.z (X.dutyS h D))) (X.dutyW h D _ _) h.z fun _ a =>
        ⟨fun y m => ⟨X.links1 h (Key.cl_sreq (Key.cl_plan.1 a).2.1).1 y m, h.hash⟩, fun _ _ => h.co ..⟩) mde lt a b ms w t r
  by_cases f : g = .refee
  · exact f ▸ X.SignedPlans.refee_X (lvB sm).like X.SignedPlans.embB (fun _ _ _ h S => X.SignedPlans.sealB h nv S) hP nv nf
      (fun _ c ch a => (archOk hP law.toSound ch).storeQ c pl (archQ a).1 (archQ a).2) r
  exact any_B (N := .plain law.toSound nv) sm law dp pl sl ⟨pv.vt ▸ empty_nat, pv.n, pv.win, pv.dI⟩ ev knows_sym idxInj_sym r ⟨nc_sym lt _, ev.num, hP⟩ (dl _)
    (by revert k f; cases g <;> decide) d fun _ => tmp_sym _ hP (run_inv r)
end
variable {P : Par} {two em full : Bool} {d m R : Nat} {mde : Mode} (sm : P.maxN < 32768)
include sm
/-- hGap, every order of words -/
theorem node_B [Flo P (hGap P two R)] (hP : P.Ok) (pv : P.Live) (hl : two = true → P.lag = 0) (g) (d : g = .delegAll → full = true) :
    Meets (nodeHE P (hGap P two R) em full) mde g := LedgerRules.Solo.meets fun lt _ _ _ _ t r =>
  have u := fun ok => duties_hGap (o := symOps lt) (R := R) (ok := ok) hP pv hl (ord_of t) (numInj_sym lt)
  terms_B sm hP pv (fun lt p => Key.open_hGap lt p (by rw [pv.vt]; rfl) two R) t _ (fun ok => (u ok).decl) (u fun _ _ => True).prune (hGap_pub ..) (u fun _ _ => True).sync.plain
    (fun _ _ => ⟨_, _, .inl rfl, rfl⟩) r d
/-- hQuad read in the order with ends, every order of words -/
theorem node_Bb [Flo P (hQuad P two false d m R)] (h : P.QuadOk two false d m R) (g) (a : g = .delegAll → full = true) :
    Meets (@nodeHE endOrd P (hQuad P two false d m R).ended em full) mde g := LedgerRules.Solo.meets fun lt _ _ _ _ t r =>
  let ⟨law, dl, dp, pl⟩ := Nd.duties_end h t
  @terms_B endOrd _ _ (hQuad P two false d m R).ended _ _ _ sm h.ok h.live (fun lt p => have k := Key.open_hGap lt p (by rw [h.live.vt]; rfl) two 0; ⟨k.H, k.co, k.al, k.num, k.nf, k.vt⟩)
    _ _ _ _ _ t law dl dp pl (hQuad_sync (o := oE _) (R := R) (d := d) (m := m) h.ok (ord_of (Nd.sym_ends t).1) (hQuad_start h.start).1 (split_plain _ _) h.wid.2).ended
    (fun _ _ => ⟨_, _, .inl rfl, rfl⟩) r _ a
/-- hQuad, orders with a least and a greatest word -/
theorem built_B [Flo P (hQuad P two false d m R)] (h : P.QuadOk two false d m R) {lt a b ms w} (t : StrictTotal lt) (e : Ends (symOps lt))
    (r : run (symEnv a b lt) (World.start (nodeHE P (hQuad P two false d m R) em full Term (symOps lt))) ms = some w) (g) (u : g = .delegAll → full = true) :
    win mde (symEnv a b lt) w g = false :=
  have ⟨hl, hm, hw, hr⟩ := hQuad_start h.start; have ho := ord_of t
  terms_B (Hs := hQuad P two false d m R) sm h.ok h.live (fun lt p => have k := Key.open_hGap lt p (by rw [h.live.vt]; rfl) two 0; ⟨k.H, k.co, k.al, k.num, k.nf, k.vt⟩) t
    (hQuad_law _ h.ok hl d m R ho (numInj_sym lt) (split_plain _ _) hm hw) (fun _ => hQuad_declA h.ok hl ho _ _ hm hw e hr fun _ _ _ => ⟨nofun, nofun⟩)
    (hQuad_prune h.ok hl ho _ _ hm hw h.wid.1) (hQuad_pub ..) (hQuad_sync h.ok ho hl (split_plain _ _) h.wid.2).plain (fun _ _ => ⟨_, _, .inl rfl, rfl⟩) r u
omit sm in
variable (P two R em full) in
def finder (W : Type) [DecidableEq W] (o : Ops W) (E : Env W) (ms : List (Move (nodeHE P (hGap P two R) em full W o))) : List (Safe.Call W) :=
  match run E (World.start (nodeHE P (hGap P two R) em full W o)) ms with | none => [] | some w => safeC E w (ghost E ms) (hGapsc o P two R)
theorem class_B (hP : P.Ok) (pv : P.Live) (hl : two = true → P.lag = 0) (g : Game) (h : g.classI = true) :
    MeetsAll (nodeHE P (hGap P two R) em full) mde g 0 (2 ^ 256) 1 fun W _ o E ms => (finder P two em full R W o E ms).map fun a => .h a.1 a.2 :=
  MeetsK.all fun W _ o E _ ev kn ms w r nc => by
    simp only [finder, r] at nc
    exact one_B (N := .plain (hGap_sound o two hP R (ord_of ev.ord) ev.num hl) (by rw [pv.vt]; rfl)) sm _ (hGap_prune hP (ord_of ev.ord) ev.num hl) (hGap_pub two R)
      (virtPub_empty pv.vt) ev kn r ⟨nc, ev.num, hP⟩ h
omit sm
theorem laws_B [SvOrd] {W} [DecidableEq W] {o : Ops W} {Hs cv} : Wire (nodeHE P (hGap P two R) em full W o) ∧ Wire (nodeHE P (hQuad P two cv d m R).ended em full W o) ∧
    PostLaw (nodeHE P Hs em full W o) ∧ Params (nodeHE P Hs em full W o) = Params (core o P Hs fun _ => 0) :=
  ⟨X.SignedPlans.wireB (design_wire o P two R), X.SignedPlans.wireB (core_wire o P (hQuad P two cv d m R).ended (fun _ => 0) (arch o P _) (hQuad_doc (P := P) (two := two) (cv := cv) (d := d) (m := m) (R := R))),
    fun _ _ _ => X.SignedPlans.post_B, rfl⟩
open SortingForm in
/-- the 16 standard settings, both modes, the full job: all 30 games on hGap and on hQuad at 16,384 rows -/
theorem std_games (s : Sw) (mde g) : Meets (nodeHE s.par (hGap s.par s.two s.rows) true true) mde g ∧
    Meets (@nodeHE endOrd s.par (hQuad s.par s.two false 13 8 16384).ended true true) mde g :=
  have sm : s.par.maxN < 32768 := by obtain ⟨_ | _, _, _, _⟩ := s <;> exact (by decide : 4095 < 32768)
  ⟨node_B sm s.ok.ok s.ok.toLive s.ok.lag g fun _ => rfl, node_Bb sm (s.quadOk false _) g fun _ => rfl⟩
open SortingForm in
/-- met: 29 games; the stateless game has no disk to test -/
theorem met_B (s : Sw) (mde g) (h : g ≠ .stateless) : LedgerRules.Met (nodeHE s.par (hGap s.par s.two s.rows) true true) mde g ∧
    LedgerRules.Met (@nodeHE endOrd s.par (hQuad s.par s.two false 13 8 16384).ended true true) mde g :=
  ⟨⟨params s Term symOps, (std_games s mde g).1, by cases g <;> first | trivial | exact (std_games s mde _).1⟩,
   by obtain ⟨_ | _, _ | _, _ | _, _ | _⟩ := s <;> decide +kernel, (std_games s mde g).2, by cases g <;> first | trivial | exact (std_games s mde _).2⟩
end LedgerRules.ChainCircuits.Variants.CoreGames
#print axioms LedgerRules.ChainCircuits.Variants.CoreGames.met_B
#print axioms LedgerRules.ChainCircuits.Variants.CoreGames.built_B
#print axioms LedgerRules.ChainCircuits.Variants.CoreGames.std_games
#print axioms LedgerRules.ChainCircuits.Variants.CoreGames.class_B
#print axioms LedgerRules.ChainCircuits.Variants.CoreGames.any_B
#print axioms LedgerRules.ChainCircuits.Variants.CoreGames.laws_B
