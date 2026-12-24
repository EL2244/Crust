import LedgerRules.KeptSlotDuties
import LedgerRules.KeptReFeeGame
import LedgerRules.NodeGames
import LedgerRules.QuadSlotGames
/-! The games for the node under the kept profile (r = nr + 1 rows, ideal first row): every game but agg and syncList; delegAll with the full job; under hGap and, but for delegAll, hQuad. -/
namespace LedgerRules.ChainCircuits.KeptProfile
open Safe List
variable {P : Par} {Hs : Hist} {two cv em : Bool} {d m R nr : Nat} {full : Bool} {cap : Option Nat} {W : Type} [DecidableEq W] {o : Ops W}
def kind (P : Par) (Hs : Hist) (em : Bool) (cap : Option Nat) (nr : Nat) (full : Bool) : X.Kind P Hs :=
  X.Kind.prof (fun _ _ o => X.extEK o P em Hs nr (fun _ => 0) (arch o P _) full) cap
theorem like : X.Like (kind P Hs em cap nr full W o) := (X.likeEK (X.arch_faithful o P _)).prof cap
theorem wire : Wire (nodeEK P (hGap P two R) em cap nr full W o) := X.wireP (X.wireEK (X.wireV (X.wireS (design_wire o P two R)))) _
theorem wireQuad : Wire (nodeEK P (hQuad P two cv d m R) em cap nr full W o) := X.wireP (X.wireEK (X.wireV (X.wireS designQuad_wire))) _
theorem post : PostLaw (nodeEK P Hs em cap nr full W o) := fun op a f => X.post_K (o := o) (P := P) (Hs := Hs) (e := nr) op a f
/-- two actions a cell, at most four rows -/
abbrev Fit (P : Par) (nr : Nat) : Prop := (2 ≤ P.C ∧ nr ≤ 3 ∧ 1 ≤ P.dH) ∧ 2 ≤ P.lgE
theorem keyAt (op : ∀ lt p, Key.Open (symOps lt) P Hs (Key.Pub p)) (mde) : LedgerRules.Solo (nodeEK P Hs em cap nr full) mde .key :=
  X.key_X (Y := kind P Hs em cap nr full) op (fun _ _ _ h D => X.dutyP (X.dutyEK (X.dutyE h D) fun _ _ => h.co ..) (fun _ => h.hash) _) mde
/-- integrity and graft: any words and hash, up to the finder -/
theorem safe (hP : P.Ok) (hv : P.vt.on = false) (hl : two = true → P.lag = 0) (mde) :
    ∀ g ∈ .graft :: integrity, MeetsNC (nodeEK P (hGap P two R) em cap nr full) mde g (kind P (hGap P two R) em cap nr full).calls :=
  X.meets_X hP hv hl (kind P _ em cap nr full) (fun _ _ _ => like) mde
theorem live (hP : P.Ok) (pv : P.Live) (hC : Fit P nr) (hl : two = true → P.lag = 0) (mde) [Flo P (hGap P two R)] : ∀ g ∈ Variants.fifteen, LedgerRules.Solo (nodeEK P (hGap P two R) em cap nr full) mde g :=
  fun _ hg lt _ _ _ _ t r => have ev := envOk_sym t
  Variants.KeptProfileNode.live_prof (N := .plain (hGap_sound _ two hP R (ord_of ev.ord) ev.num hl) (by rw [pv.vt]; rfl)) _
    (duties_hGap hP pv hl (ord_of ev.ord) ev.num) ⟨pv.vt ▸ empty_nat, pv.n, pv.win, pv.dI⟩ hC ev knows_sym idxInj_sym ⟨nc_sym lt _, ev.num, hP⟩ r hg
    (fun _ => Variants.tmp_sym _ hP (run_inv r)) (Subset.refl _)
theorem key (hv : P.vt.on = false) (mde) : LedgerRules.Solo (nodeEK P (hGap P two R) em cap nr full) mde .key := keyAt (fun lt p => Key.open_hGap lt p hv two R) mde
theorem keyQuad (hv : P.vt.on = false) (mde) : LedgerRules.Solo (nodeEK P (hQuad P two cv d m R) em cap nr full) mde .key :=
  keyAt (Hs := hQuad P two cv d m R) (fun lt p => have k := Key.open_hGap lt p hv two 0; ⟨k.H, k.co, k.al, k.num, k.nf, k.vt⟩) mde
theorem refee (hP : P.Ok) (hv : P.vt.on = false) (hl : two = true → P.lag = 0) {mde} (hc : mde = .fresh ∨ cap = none) :
    LedgerRules.Solo (nodeEK P (hGap P two R) em cap nr full) mde .refee := fun lt _ _ _ _ t =>
  X.KeptFormRefee.refee_PS (X.arch_faithful _ P _) hc hP hv (fun _ _ => ⟨_, _, .inl rfl, rfl⟩) fun _ c ch a =>
    (archOk hP (hGap_sound _ two hP R (ord_of t) (numInj_sym lt) hl) ch).storeQ c (hGap_pub two R) (archQ a).1 (archQ a).2
theorem refeeQuad (hP : P.Ok) (hv : P.vt.on = false) (hl : two = true → P.lag = 0) {mde} (hc : mde = .fresh ∨ cap = none) :
    LedgerRules.Solo (nodeEK P (hQuad P two false d m R) em cap nr full) mde .refee := fun lt _ _ _ _ t =>
  X.KeptFormRefee.refee_PS (Hs := hQuad P two false d m R) (X.arch_faithful _ P _) hc hP hv (fun _ _ => ⟨_, _, .inl rfl, rfl⟩) fun _ c ch a =>
    (archOk hP (hQuad_sound _ hP hl d m R (ord_of t) (numInj_sym lt) (split_plain _ _)) ch).storeQ c (hQuad_pub ..) (archQ a).1 (archQ a).2
section
variable {E : Env W} {ms : List (Move (nodeEK P Hs em cap nr full W o))} {w : World (nodeEK P Hs em cap nr full W o)}
variable (E ms w) in
/-- the calls that the win condition of g evaluates, with the slot's lists S -/
def callsAt (S : SC o P Hs) (g : Game) : List (Safe.Call W) :=
  if g ∈ Variants.fifteen then Variants.KeptProfileNode.profC E w (ghost E ms) S g else X.runB (X := kind P Hs em cap nr full W o) S E w (ghost E ms) ++ (wits w).flatMap (X.witK S)
end
/-- hQuad, any words and hash. No collision or preimage of 0 in D2 or in the list, no call to all-ones: no win. -/
theorem gamesQuad [Flo P (hQuad P two cv d m R)] (h : P.QuadOk two cv d m R) (hC : Fit P nr) {E : Env W} (ev : EnvOk o E) (sp : Split o P cv) {D2} (nc2 : NC o.H (zero o) D2) {ms w}
    (r : run E (World.start (nodeEK P (hQuad P two cv d m R) em cap nr full W o)) ms = some w) {Q} (kn : Knows o E Q) (ix : IdxInj o E)
    (mde) {g} (hg : g ∈ Variants.fifteen ++ .graft :: integrity) (e : g ∈ Variants.fifteen → Ends o)
    (tmp : g ∈ [Game.reprove, .refork, .bump] → Variants.Tmp (X := kind P _ em cap nr full W o) E w (Variants.lvEK.prof cap))
    (nc : NC o.H (zero o) (callsAt E ms w (hQuadCalls o P two cv d m R D2) g))
    (one : g ∈ Variants.fifteen → ∀ c ∈ callsAt E ms w (hQuadCalls o P two cv d m R D2) g, o.H c.1 c.2 ≠ oneQuad (val o)) : win mde E w g = false := by
  unfold callsAt at nc one
  by_cases q : g ∈ Variants.fifteen <;> simp only [q, ite_true, ite_false] at nc one
  · have ⟨hl, hm, hw, hr⟩ := hQuad_start h.start
    have ho := ord_of ev.ord
    exact Variants.KeptProfileNode.live_prof (N := slotQuad h ev sp nc2) (hQuad_law o h.ok hl d m R ho ev.num sp hm hw)
      ⟨hQuad_declD h.ok hl ho ev.num sp hm hw (e q) hr (slotQuad h ev sp nc2).toSound nc (one trivial), hQuad_prune h.ok hl ho ev.num sp hm hw h.wid.1,
        hQuad_pub .., hQuad_sync h.ok ho hl sp h.wid.2⟩ ⟨h.live.vt ▸ empty_nat, h.live.n, h.live.win, h.live.dI⟩ hC ev kn ix ⟨nc, ev.num, h.ok⟩ r q tmp (Subset.refl _)
  · exact safeQuadX h ev sp nc2 like r nc mde g ((mem_append.1 hg).resolve_left q)
theorem safeQuad (h : P.QuadOk two false d m R) (mde) : ∀ g ∈ .graft :: integrity, LedgerRules.Solo (nodeEK P (hQuad P two false d m R) em cap nr full) mde g :=
  fun g hg lt _ _ _ _ t r => safeQuadX h (envOk_sym t) (split_plain _ _) (nc_sym lt []) like r (nc_sym lt _) mde g hg
theorem liveQuad (h : P.QuadOk two false d m R) (hC : Fit P nr) (mde) [Flo P (hQuad P two false d m R)] : ∀ g ∈ Variants.fifteen, ∀ lt accts roles ms w, StrictTotal lt → Ends (symOps lt) →
    run (symEnv accts roles lt) (World.start (nodeEK P (hQuad P two false d m R) em cap nr full Term (symOps lt))) ms = some w →
    win mde (symEnv accts roles lt) w g = false := fun _ hg lt _ _ _ _ t e r =>
  gamesQuad h hC (envOk_sym t) (split_plain _ _) (nc_sym lt []) r knows_sym idxInj_sym mde (mem_append_left _ hg) (fun _ => e)
    (fun _ => Variants.tmp_sym _ h.ok (run_inv r)) (nc_sym lt _) fun _ _ _ => nofun
theorem delegAll (hP : P.Ok) (nv : P.vt = .empty) (hl : two = true → P.lag = 0) (mde) : LedgerRules.Solo (nodeEK P (hGap P two R) em cap nr true) mde .delegAll :=
  fun lt a b _ _ t r => have ev : EnvOk _ (symEnv a b lt) := envOk_sym t; have S := hGap_sound _ two hP R (ord_of ev.ord) ev.num hl
  Variants.KeptProfileNode.no_delegAll knows_sym (hGap_pub two R) (virtPub_empty nv) hP S ev (run_inv r) (Variants.KeptProfileNode.run_wf knows_sym (hGap_pub two R) (virtPub_empty nv) hP S r) (Variants.tmp_sym _ hP (run_inv r))
/-- order is met, on any slot -/
theorem order (hP : P.Ok) (nv : P.vt = .empty) (S : ∀ lt, StrictTotal lt → Nonempty (ChainCircuits.Sound (symOps lt) P Hs) ∧ PubLaw (symOps lt) P Hs) (mde) : LedgerRules.Solo (nodeEK P Hs em cap nr full) mde .order :=
  fun lt _ _ _ _ t r => let ⟨⟨S⟩, pl⟩ := S lt t
  Variants.KeptProfileNode.no_order knows_sym pl (virtPub_empty nv) hP S (run_inv r) (Variants.KeptProfileNode.run_wf knows_sym pl (virtPub_empty nv) hP S r) (Variants.tmp_sym _ hP (run_inv r))
theorem orderQuad (h : P.QuadOk two false d m R) (mde) : LedgerRules.Solo (nodeEK P (hQuad P two false d m R) em cap nr full) mde .order :=
  order h.ok h.live.vt (fun lt t => ⟨⟨hQuad_sound _ h.ok (hQuad_start h.start).1 d m R (ord_of t) (numInj_sym lt) (split_plain _ _)⟩, hQuad_pub ..⟩) mde
/-- hGap: 28 games, both modes (refee: on fresh coins, or cap = none; delegAll: the full job) -/
theorem games (hP : P.Ok) (pv : P.Live) (hC : Fit P nr) (hl : two = true → P.lag = 0) (mde) (g) (h : g ∉ [.agg, .syncList]) (a : g = .delegAll → full = true) (f : g = .refee → mde = .fresh ∨ cap = none) [Flo P (hGap P two R)] :
    LedgerRules.Solo (nodeEK P (hGap P two R) em cap nr full) mde g := by
  have nv : P.vt.on = false := by rw [pv.vt]; rfl
  rcases Nd.cases30 g with m | m | rfl | rfl | m
  · exact (safe (R := R) (em := em) (cap := cap) (nr := nr) (full := full) hP nv hl mde g m).sym
  · exact live hP pv hC hl mde g m
  · exact key nv mde
  · exact refee hP nv hl (f rfl)
  rcases m with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩ <;> try exact absurd (by decide) h
  · cases a rfl; exact delegAll hP pv.vt hl mde
  · exact order hP pv.vt (fun lt t => ⟨⟨hGap_sound _ two hP R (ord_of t) (numInj_sym lt) hl⟩, hGap_pub two R⟩) mde
/-- hQuad on free terms: 11 games under every order, 15 under orders with a least and a greatest word -/
theorem built (h : P.QuadOk two false d m R) (hC : Fit P nr) (mde) (hc : mde = .fresh ∨ cap = none) [Flo P (hQuad P two false d m R)] : let D := nodeEK P (hQuad P two false d m R) em cap nr full
    (∀ g ∈ .refee :: .key :: .graft :: integrity, LedgerRules.Solo D mde g) ∧ ∀ g ∈ Variants.fifteen, ∀ lt accts roles ms w, StrictTotal lt → Ends (symOps lt) →
      run (symEnv accts roles lt) (World.start (D Term (symOps lt))) ms = some w → win mde (symEnv accts roles lt) w g = false :=
  have nv : P.vt.on = false := by rw [h.live.vt]; rfl
  ⟨forall_mem_cons.2 ⟨refeeQuad h.ok nv (hQuad_start h.start).1 hc, forall_mem_cons.2 ⟨keyQuad nv mde, safeQuad h mde⟩⟩, liveQuad h hC mde⟩
/-- the dials that Params reads are the recursive design's -/
theorem params : Params (nodeEK P Hs em cap nr full W o) = Params (core o P Hs fun _ => 0) := rfl
theorem fitStd : Fit .stdFour 1 := by decide
end LedgerRules.ChainCircuits.KeptProfile
#print axioms LedgerRules.ChainCircuits.KeptProfile.games
#print axioms LedgerRules.ChainCircuits.KeptProfile.built
#print axioms LedgerRules.ChainCircuits.KeptProfile.gamesQuad
#print axioms LedgerRules.ChainCircuits.KeptProfile.safe
#print axioms LedgerRules.ChainCircuits.KeptProfile.post
#print axioms LedgerRules.ChainCircuits.KeptProfile.wireQuad
#print axioms LedgerRules.ChainCircuits.KeptProfile.orderQuad
