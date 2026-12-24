import LedgerRules.KeptRowsLiveness
import LedgerRules.ServiceAllGames
import LedgerRules.NodeGames
import LedgerRules.QuadSlotGames
/-! The games for the kept-rows design (r = nr + 1 rows, ideal first row): every game but agg; delegAll with the full job; on hGap and, but for delegAll, hQuad. -/
namespace LedgerRules.ChainCircuits.DesignGames
open Safe List
variable {P : Par} {Hs : Hist} {two cv em : Bool} {d m R nr : Nat} {full : Bool} {W : Type} [DecidableEq W] {o : Ops W}
def kind [SvOrd] (P : Par) (Hs : Hist) (em : Bool) (nr : Nat) (full : Bool) : X.Kind P Hs :=
  fun _ _ o => X.extBE o P em Hs nr (fun _ => 0) (arch o P _) full
theorem like [SvOrd] : X.Like (kind P Hs em nr full W o) := X.likeBE (X.arch_faithful o P _)
theorem wire : Wire (nodeBE P (hGap P two R) em nr full W o) := (X.wireBE (X.wireV (X.wireS (design_wire o P two R))))
theorem wireQuad : Wire (nodeBE P (hQuad P two cv d m R) em nr full W o) := (X.wireBE (X.wireV (X.wireS designQuad_wire)))
theorem post [SvOrd] : PostLaw (nodeBE P Hs em nr full W o) := fun op a f => X.post_K (o := o) (P := P) (Hs := Hs) (e := nr) op a f
/-- two actions a cell, at most four rows -/
abbrev Fit (P : Par) (nr : Nat) : Prop := (2 ≤ P.C ∧ nr ≤ 3 ∧ 1 ≤ P.dH) ∧ 2 ≤ P.lgE
theorem keyAt [SvOrd] (op : ∀ lt p, Key.Open (symOps lt) P Hs (Key.Pub p)) (mde) : LedgerRules.Solo (nodeBE P Hs em nr full) mde .key :=
  X.key_X (Y := kind P Hs em nr full) op (fun _ _ _ h D => X.dutyBE (fun _ _ _ _ m j _ _ => h.nf m j) (X.dutyEK (X.dutyE h D) fun _ _ => h.co ..)) mde
/-- integrity and graft: any words and hash, up to the finder -/
theorem safe (hP : P.Ok) (hv : P.vt.on = false) (hl : two = true → P.lag = 0) (mde) :
    ∀ g ∈ .graft :: integrity, MeetsNC (nodeBE P (hGap P two R) em nr full) mde g (kind P (hGap P two R) em nr full).calls :=
  X.meets_X hP hv hl (kind P _ em nr full) (fun _ _ _ => like) mde
theorem live (hP : P.Ok) (pv : P.Live) (hC : Fit P nr) (hl : two = true → P.lag = 0) (mde) [Flo P (hGap P two R)] : ∀ g ∈ Variants.ServiceViewGames.sixteen, LedgerRules.Solo (nodeBE P (hGap P two R) em nr full) mde g :=
  fun _ hg lt _ _ _ _ t r => have ev := envOk_sym t
  Variants.SlotDutyGames.live_prof (N := .plain (hGap_sound _ two hP R (ord_of ev.ord) ev.num hl) (by rw [pv.vt]; rfl)) _
    (duties_hGap hP pv hl (ord_of ev.ord) ev.num) ⟨pv.vt ▸ empty_nat, pv.n, pv.win, pv.dI⟩ hC ev knows_sym idxInj_sym ⟨nc_sym lt _, ev.num, hP⟩ r hg
    (fun _ => Variants.tmp_sym _ hP (run_inv r)) (Subset.refl _)
theorem key (hv : P.vt.on = false) (mde) : LedgerRules.Solo (nodeBE P (hGap P two R) em nr full) mde .key := keyAt (fun lt p => Key.open_hGap lt p hv two R) mde
theorem keyQuad (hv : P.vt.on = false) (mde) : LedgerRules.Solo (nodeBE P (hQuad P two cv d m R) em nr full) mde .key :=
  keyAt (Hs := hQuad P two cv d m R) (fun lt p => have k := Key.open_hGap lt p hv two 0; ⟨k.H, k.co, k.al, k.num, k.nf, k.vt⟩) mde
theorem refee (hP : P.Ok) (hv : P.vt.on = false) (hl : two = true → P.lag = 0) {mde} :
    LedgerRules.Solo (nodeBE P (hGap P two R) em nr full) mde .refee := fun lt _ _ _ _ t =>
  X.refee_B (X.arch_faithful _ P _) hP hv (fun _ _ => ⟨_, _, .inl rfl, rfl⟩) fun _ c ch a =>
    (archOk hP (hGap_sound _ two hP R (ord_of t) (numInj_sym lt) hl) ch).storeQ c (hGap_pub two R) (archQ a).1 (archQ a).2
theorem refeeQuad (hP : P.Ok) (hv : P.vt.on = false) (hl : two = true → P.lag = 0) {mde} :
    LedgerRules.Solo (nodeBE P (hQuad P two false d m R) em nr full) mde .refee := fun lt _ _ _ _ t =>
  X.refee_B (Hs := hQuad P two false d m R) (X.arch_faithful _ P _) hP hv (fun _ _ => ⟨_, _, .inl rfl, rfl⟩) fun _ c ch a =>
    (archOk hP (hQuad_sound _ hP hl d m R (ord_of t) (numInj_sym lt) (split_plain _ _)) ch).storeQ c (hQuad_pub ..) (archQ a).1 (archQ a).2
section
variable {E : Env W} {ms : List (Move (nodeBE P Hs em nr full W o))} {w : World (nodeBE P Hs em nr full W o)}
variable (E ms w) in
/-- the calls that the win condition of g evaluates, with the slot's lists S -/
def callsAt (S : SC o P Hs) (g : Game) : List (Safe.Call W) :=
  if g ∈ Variants.ServiceViewGames.sixteen then Variants.SlotDutyGames.profC E w (ghost E ms) S g else X.runB (X := kind P Hs em nr full W o) S E w (ghost E ms) ++ (wits w).flatMap (X.witK S)
end
/-- hQuad, any words and hash. No collision or preimage of 0 in D2 or in the list, no call to all-ones: no win. -/
theorem gamesQuad [Flo P (hQuad P two cv d m R)] (h : P.QuadOk two cv d m R) (hC : Fit P nr) {E : Env W} (ev : EnvOk o E) (sp : Split o P cv) {D2} (nc2 : NC o.H (zero o) D2) {ms w}
    (r : run E (World.start (nodeBE P (hQuad P two cv d m R) em nr full W o)) ms = some w) {Q} (kn : Knows o E Q) (ix : IdxInj o E)
    (mde) {g} (hg : g ∈ Variants.ServiceViewGames.sixteen ++ .graft :: integrity) (e : g ∈ Variants.ServiceViewGames.sixteen → Ends o)
    (tmp : g ∈ [Game.reprove, .refork, .bump] → Variants.Tmp (X := kind P _ em nr full W o) E w Variants.lvBE)
    (nc : NC o.H (zero o) (callsAt E ms w (hQuadCalls o P two cv d m R D2) g))
    (one : g ∈ Variants.ServiceViewGames.sixteen → ∀ c ∈ callsAt E ms w (hQuadCalls o P two cv d m R D2) g, o.H c.1 c.2 ≠ oneQuad (val o)) : win mde E w g = false := by
  unfold callsAt at nc one
  by_cases q : g ∈ Variants.ServiceViewGames.sixteen <;> simp only [q, ite_true, ite_false] at nc one
  · have ⟨hl, hm, hw, hr⟩ := hQuad_start h.start
    have ho := ord_of ev.ord
    exact Variants.SlotDutyGames.live_prof (N := slotQuad h ev sp nc2) (hQuad_law o h.ok hl d m R ho ev.num sp hm hw)
      ⟨hQuad_declD h.ok hl ho ev.num sp hm hw (e q) hr (slotQuad h ev sp nc2).toSound nc (one trivial), hQuad_prune h.ok hl ho ev.num sp hm hw h.wid.1,
        hQuad_pub .., hQuad_sync h.ok ho hl sp h.wid.2⟩ ⟨h.live.vt ▸ empty_nat, h.live.n, h.live.win, h.live.dI⟩ hC ev kn ix ⟨nc, ev.num, h.ok⟩ r q tmp (Subset.refl _)
  · exact safeQuadX h ev sp nc2 like r nc mde g ((mem_append.1 hg).resolve_left q)
theorem safeQuad (h : P.QuadOk two false d m R) (mde) : ∀ g ∈ .graft :: integrity, LedgerRules.Solo (nodeBE P (hQuad P two false d m R) em nr full) mde g :=
  fun g hg lt _ _ _ _ t r => safeQuadX h (envOk_sym t) (split_plain _ _) (nc_sym lt []) like r (nc_sym lt _) mde g hg
theorem liveQuad (h : P.QuadOk two false d m R) (hC : Fit P nr) (mde) [Flo P (hQuad P two false d m R)] : ∀ g ∈ Variants.ServiceViewGames.sixteen, ∀ lt accts roles ms w, StrictTotal lt → Ends (symOps lt) →
    run (symEnv accts roles lt) (World.start (nodeBE P (hQuad P two false d m R) em nr full Term (symOps lt))) ms = some w →
    win mde (symEnv accts roles lt) w g = false := fun _ hg lt _ _ _ _ t e r =>
  gamesQuad h hC (envOk_sym t) (split_plain _ _) (nc_sym lt []) r knows_sym idxInj_sym mde (mem_append_left _ hg) (fun _ => e)
    (fun _ => Variants.tmp_sym _ h.ok (run_inv r)) (nc_sym lt _) fun _ _ _ => nofun
theorem delegAll (hP : P.Ok) (nv : P.vt = .empty) (hl : two = true → P.lag = 0) (mde) : LedgerRules.Solo (nodeBE P (hGap P two R) em nr true) mde .delegAll :=
  fun lt a b _ _ t r => have ev : EnvOk _ (symEnv a b lt) := envOk_sym t; have S := hGap_sound _ two hP R (ord_of ev.ord) ev.num hl
  Variants.SlotDutyGames.no_delegAll knows_sym (hGap_pub two R) (virtPub_empty nv) hP S ev (run_inv r) (Variants.SlotDutyGames.run_wf knows_sym (hGap_pub two R) (virtPub_empty nv) hP S r) (Variants.tmp_sym _ hP (run_inv r))
/-- order is met, on any slot -/
theorem order [SvOrd] (hP : P.Ok) (nv : P.vt = .empty) (S : ∀ lt, StrictTotal lt → Nonempty (ChainCircuits.Sound (symOps lt) P Hs) ∧ PubLaw (symOps lt) P Hs) (mde) : LedgerRules.Solo (nodeBE P Hs em nr full) mde .order :=
  fun lt _ _ _ _ t r => let ⟨⟨S⟩, pl⟩ := S lt t
  Variants.SlotDutyGames.no_order knows_sym pl (virtPub_empty nv) hP S (run_inv r) (Variants.SlotDutyGames.run_wf knows_sym pl (virtPub_empty nv) hP S r) (Variants.tmp_sym _ hP (run_inv r))
theorem orderQuad (h : P.QuadOk two false d m R) (mde) : LedgerRules.Solo (nodeBE P (hQuad P two false d m R) em nr full) mde .order :=
  order h.ok h.live.vt (fun lt t => ⟨⟨hQuad_sound _ h.ok (hQuad_start h.start).1 d m R (ord_of t) (numInj_sym lt) (split_plain _ _)⟩, hQuad_pub ..⟩) mde
/-- hGap: 29 games, both modes (delegAll: the full job) -/
theorem games (hP : P.Ok) (pv : P.Live) (hC : Fit P nr) (hl : two = true → P.lag = 0) (mde) (g) (h : g ∉ [.agg]) (a : g = .delegAll → full = true) [Flo P (hGap P two R)] :
    LedgerRules.Solo (nodeBE P (hGap P two R) em nr full) mde g := by
  have nv : P.vt.on = false := by rw [pv.vt]; rfl
  rcases BuiltSlotGames.cases30 g with m | m | rfl | rfl | m
  · exact (safe (R := R) (em := em) (nr := nr) (full := full) hP nv hl mde g m).sym
  · exact live hP pv hC hl mde g m
  · exact key nv mde
  · exact refee hP nv hl
  rcases m with _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩ <;> try exact absurd (by decide) h
  · cases a rfl; exact delegAll hP pv.vt hl mde
  · exact order hP pv.vt (fun lt t => ⟨⟨hGap_sound _ two hP R (ord_of t) (numInj_sym lt) hl⟩, hGap_pub two R⟩) mde
/-- hQuad on free terms: 11 games under every order, 16 under orders with a least and a greatest word -/
theorem built (h : P.QuadOk two false d m R) (hC : Fit P nr) (mde) [Flo P (hQuad P two false d m R)] : let D := nodeBE P (hQuad P two false d m R) em nr full
    (∀ g ∈ .refee :: .key :: .graft :: integrity, LedgerRules.Solo D mde g) ∧ ∀ g ∈ Variants.ServiceViewGames.sixteen, ∀ lt accts roles ms w, StrictTotal lt → Ends (symOps lt) →
      run (symEnv accts roles lt) (World.start (D Term (symOps lt))) ms = some w → win mde (symEnv accts roles lt) w g = false :=
  have nv : P.vt.on = false := by rw [h.live.vt]; rfl
  ⟨forall_mem_cons.2 ⟨refeeQuad h.ok nv (hQuad_start h.start).1, forall_mem_cons.2 ⟨keyQuad nv mde, safeQuad h mde⟩⟩, liveQuad h hC mde⟩
/-- the dials that Params reads are the recursive design's -/
theorem params [SvOrd] : Params (nodeBE P Hs em nr full W o) = Params (core o P Hs fun _ => 0) := rfl
theorem fitStd : Fit .stdFour 1 := by decide
end LedgerRules.ChainCircuits.DesignGames
#print axioms LedgerRules.ChainCircuits.DesignGames.games
#print axioms LedgerRules.ChainCircuits.DesignGames.built
#print axioms LedgerRules.ChainCircuits.DesignGames.gamesQuad
#print axioms LedgerRules.ChainCircuits.DesignGames.safe
#print axioms LedgerRules.ChainCircuits.DesignGames.post
#print axioms LedgerRules.ChainCircuits.DesignGames.wireQuad
#print axioms LedgerRules.ChainCircuits.DesignGames.orderQuad
