import LedgerRules.ServiceProfiles
import LedgerRules.QuadSlotGames
/-! The games for the recursive view with a service: the node whose pool packs show no parts. -/
namespace LedgerRules.Safe.X
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.Key
def embL [SvOrd] {W : Type} [DecidableEq W] {o : Ops W} {P em Hs low ar} : Emb (extL o P em Hs low ar) := let M := embS (o := o) (P := P) (Hs := Hs) (low := low) (ar := ar)
  { f := .v, w := .v, need a := M.need (appV a).2, rel := @M.rel, doc := @M.doc, prove := @M.prove, serve m := (by obtain ⟨_, _, e, _⟩ := mem_store.1 (serve_sub (low := low) (co := fun _ => zero o) m); cases e), store := @M.store, agg := @M.agg, post := @M.post }
theorem refee_L [SvOrd] {lt P em Hs low ar accts roles mde} {w : World (coreX (extL (symOps lt) P em Hs low ar))} (fa : Faithful (symOps lt) P Hs ar) (hP : P.Ok) (hv : P.vt.on = false)
    (nf : ∀ mk j, ∃ t xs, (t = DomainTagNumber.nf ∨ 64 ≤ t) ∧ Hs.Nf (val (symOps lt)) mk j = .h t xs)
    (st : ∀ Q, Closed (symOps lt) Q → ∀ ch, (∀ b ∈ ch, (dl dPack b).Cl Q) → ∀ s ∈ (ar ch).store (symOps lt) P Hs,
      ∃ i l, s = .own (.d i l) .d ∧ ∀ x ∈ l, Q x)
    {ms} (r : run (symEnv accts roles lt) (World.start _) ms = some w) : win mde (symEnv accts roles lt) w .refee = false :=
  refee_X (likeL fa) embL (fun _ _ _ h S => sealL h hv S) hP hv nf st r
end LedgerRules.Safe.X
namespace LedgerRules.ChainCircuits.BuiltSlotGames
open Safe List
variable {P : Par} {Hs : Hist} {two cv em : Bool} {d m R : Nat} {W : Type} [DecidableEq W] {o : Ops W}
def kind [SvOrd] (P : Par) (Hs : Hist) (em : Bool) : X.Kind P Hs :=
  fun _ _ o => X.extL o P em Hs (fun _ => 0) (arch o P _)
theorem like [SvOrd] : X.Like (kind P Hs em W o) := (X.likeL (X.arch_faithful o P _))
theorem wire : Wire (nodeS P (hGap P two R) em W o) := X.wireL (X.wireV (X.wireS (design_wire o P two R)))
theorem wireQuad : Wire (nodeS P (hQuad P two cv d m R) em W o) := X.wireL (X.wireV (X.wireS designQuad_wire))
theorem post [SvOrd] : PostLaw (nodeS P Hs em W o) := core_post o P Hs (fun _ => 0) (arch o P Hs)
theorem keyAt [SvOrd] (op : ∀ lt p, Key.Open (symOps lt) P Hs (Key.Pub p)) (mde) : LedgerRules.Solo (nodeS P Hs em) mde .key :=
  X.key_X (Y := kind P Hs em) op (fun _ _ _ h D => X.dutyL (fun _ _ _ _ m j _ _ => h.nf m j) (X.dutyV h.z (X.dutyS h D))) mde
/-- integrity and graft: any words and hash, up to the finder -/
theorem safe (hP : P.Ok) (hv : P.vt.on = false) (hl : two = true → P.lag = 0) (mde) :
    ∀ g ∈ .graft :: integrity, MeetsNC (nodeS P (hGap P two R) em) mde g (kind P (hGap P two R) em).calls :=
  X.meets_X hP hv hl (kind P _ em) (fun _ _ _ => like) mde
theorem live (hP : P.Ok) (pv : P.Live) (hl : two = true → P.lag = 0) (mde) [Flo P (hGap P two R)] : ∀ g ∈ Variants.ServiceViewGames.sixteen, LedgerRules.Solo (nodeS P (hGap P two R) em) mde g :=
  fun _ hg lt _ _ _ _ t r => have ev := envOk_sym t
  Variants.ServiceViewGames.live_prof (N := .plain (hGap_sound _ two hP R (ord_of ev.ord) ev.num hl) (by rw [pv.vt]; rfl)) _
    (duties_hGap hP pv hl (ord_of ev.ord) ev.num) ⟨pv.vt ▸ empty_nat, pv.n, pv.win, pv.dI⟩ ev knows_sym idxInj_sym ⟨nc_sym lt _, ev.num, hP⟩ r hg
    (fun _ => Variants.tmp_sym _ hP (run_inv r)) (Subset.refl _)
theorem key (hv : P.vt.on = false) (mde) : LedgerRules.Solo (nodeS P (hGap P two R) em) mde .key := keyAt (fun lt p => Key.open_hGap lt p hv two R) mde
theorem keyQuad (hv : P.vt.on = false) (mde) : LedgerRules.Solo (nodeS P (hQuad P two cv d m R) em) mde .key :=
  keyAt (Hs := hQuad P two cv d m R) (fun lt p => have k := Key.open_hGap lt p hv two 0; ⟨k.H, k.co, k.al, k.num, k.nf, k.vt⟩) mde
theorem refee (hP : P.Ok) (hv : P.vt.on = false) (hl : two = true → P.lag = 0) {mde} :
    LedgerRules.Solo (nodeS P (hGap P two R) em) mde .refee := fun lt _ _ _ _ t =>
  X.refee_L (X.arch_faithful _ P _) hP hv (fun _ _ => ⟨_, _, .inl rfl, rfl⟩) fun _ c ch a =>
    (archOk hP (hGap_sound _ two hP R (ord_of t) (numInj_sym lt) hl) ch).storeQ c (hGap_pub two R) (archQ a).1 (archQ a).2
theorem refeeQuad (hP : P.Ok) (hv : P.vt.on = false) (hl : two = true → P.lag = 0) {mde} :
    LedgerRules.Solo (nodeS P (hQuad P two false d m R) em) mde .refee := fun lt _ _ _ _ t =>
  X.refee_L (Hs := hQuad P two false d m R) (X.arch_faithful _ P _) hP hv (fun _ _ => ⟨_, _, .inl rfl, rfl⟩) fun _ c ch a =>
    (archOk hP (hQuad_sound _ hP hl d m R (ord_of t) (numInj_sym lt) (split_plain _ _)) ch).storeQ c (hQuad_pub ..) (archQ a).1 (archQ a).2
section
variable {E : Env W} {ms : List (Move (nodeS P Hs em W o))} {w : World (nodeS P Hs em W o)}
variable (E ms w) in
/-- the calls that the win condition of g evaluates, with the slot's lists S -/
def callsAt (S : SC o P Hs) (g : Game) : List (Safe.Call W) :=
  if g ∈ Variants.ServiceViewGames.sixteen then Variants.ServiceViewGames.profC E w (ghost E ms) S g else X.runB (X := kind P Hs em W o) S E w (ghost E ms) ++ (wits w).flatMap (witC S)
end
/-- hQuad, any words and hash. No collision or preimage of 0 in D2 or in the list, no call to all-ones: no win. -/
theorem gamesQuad [Flo P (hQuad P two cv d m R)] (h : P.QuadOk two cv d m R) {E : Env W} (ev : EnvOk o E) (sp : Split o P cv) {D2} (nc2 : NC o.H (zero o) D2) {ms w}
    (r : run E (World.start (nodeS P (hQuad P two cv d m R) em W o)) ms = some w) {Q} (kn : Knows o E Q) (ix : IdxInj o E)
    (mde) {g} (hg : g ∈ Variants.ServiceViewGames.sixteen ++ .graft :: integrity) (e : g ∈ Variants.ServiceViewGames.sixteen → Ends o)
    (tmp : g ∈ [Game.reprove, .refork, .bump] → Variants.Tmp (X := kind P _ em W o) E w Variants.lvL)
    (nc : NC o.H (zero o) (callsAt E ms w (hQuadCalls o P two cv d m R D2) g))
    (one : g ∈ Variants.ServiceViewGames.sixteen → ∀ c ∈ callsAt E ms w (hQuadCalls o P two cv d m R D2) g, o.H c.1 c.2 ≠ oneQuad (val o)) : win mde E w g = false := by
  unfold callsAt at nc one
  by_cases q : g ∈ Variants.ServiceViewGames.sixteen <;> simp only [q, ite_true, ite_false] at nc one
  · have ⟨hl, hm, hw, hr⟩ := hQuad_start h.start
    have ho := ord_of ev.ord
    exact Variants.ServiceViewGames.live_prof (N := slotQuad h ev sp nc2) (hQuad_law o h.ok hl d m R ho ev.num sp hm hw)
      ⟨hQuad_declD h.ok hl ho ev.num sp hm hw (e q) hr (slotQuad h ev sp nc2).toSound nc (one trivial), hQuad_prune h.ok hl ho ev.num sp hm hw h.wid.1,
        hQuad_pub .., hQuad_sync h.ok ho hl sp h.wid.2⟩ ⟨h.live.vt ▸ empty_nat, h.live.n, h.live.win, h.live.dI⟩ ev kn ix ⟨nc, ev.num, h.ok⟩ r q tmp (Subset.refl _)
  · exact safeQuadX h ev sp nc2 like r nc mde g ((mem_append.1 hg).resolve_left q)
theorem safeQuad (h : P.QuadOk two false d m R) (mde) : ∀ g ∈ .graft :: integrity, LedgerRules.Solo (nodeS P (hQuad P two false d m R) em) mde g :=
  fun g hg lt _ _ _ _ t r => safeQuadX h (envOk_sym t) (split_plain _ _) (nc_sym lt []) like r (nc_sym lt _) mde g hg
theorem liveQuad (h : P.QuadOk two false d m R) (mde) [Flo P (hQuad P two false d m R)] : ∀ g ∈ Variants.ServiceViewGames.sixteen, ∀ lt accts roles ms w, StrictTotal lt → Ends (symOps lt) →
    run (symEnv accts roles lt) (World.start (nodeS P (hQuad P two false d m R) em Term (symOps lt))) ms = some w →
    win mde (symEnv accts roles lt) w g = false := fun _ hg lt _ _ _ _ t e r =>
  gamesQuad h (envOk_sym t) (split_plain _ _) (nc_sym lt []) r knows_sym idxInj_sym mde (mem_append_left _ hg) (fun _ => e)
    (fun _ => Variants.tmp_sym _ h.ok (run_inv r)) (nc_sym lt _) fun _ _ _ => nofun
theorem cases30 : ∀ g, g ∈ .graft :: integrity ∨ g ∈ Variants.ServiceViewGames.sixteen ∨ g = .key ∨ g = .refee ∨ g ∈ [Game.delegAll, .agg, .order] := fun g => by cases g <;> decide
/-- hGap: 27 games, both modes -/
theorem games (hP : P.Ok) (pv : P.Live) (hl : two = true → P.lag = 0) (mde) (g) (h : g ∉ [.delegAll, .agg, .order]) [Flo P (hGap P two R)] :
    LedgerRules.Solo (nodeS P (hGap P two R) em) mde g := by
  have nv : P.vt.on = false := by rw [pv.vt]; rfl
  rcases cases30 g with m | m | rfl | rfl | m
  · exact (safe (R := R) (em := em) hP nv hl mde g m).sym
  · exact live hP pv hl mde g m
  · exact key nv mde
  · exact refee hP nv hl
  · exact absurd m h
/-- hQuad on free terms: 11 games under every order, 16 under orders with a least and a greatest word -/
theorem built (h : P.QuadOk two false d m R) (mde) [Flo P (hQuad P two false d m R)] : let D := nodeS P (hQuad P two false d m R) em
    (∀ g ∈ .refee :: .key :: .graft :: integrity, LedgerRules.Solo D mde g) ∧ ∀ g ∈ Variants.ServiceViewGames.sixteen, ∀ lt accts roles ms w, StrictTotal lt → Ends (symOps lt) →
      run (symEnv accts roles lt) (World.start (D Term (symOps lt))) ms = some w → win mde (symEnv accts roles lt) w g = false :=
  have nv : P.vt.on = false := by rw [h.live.vt]; rfl
  ⟨forall_mem_cons.2 ⟨refeeQuad h.ok nv (hQuad_start h.start).1, forall_mem_cons.2 ⟨keyQuad nv mde, safeQuad h mde⟩⟩, liveQuad h mde⟩
/-- the dials that Params reads are the recursive design's -/
theorem params [SvOrd] : Params (nodeS P Hs em W o) = Params (core o P Hs fun _ => 0) := rfl
end LedgerRules.ChainCircuits.BuiltSlotGames
#print axioms LedgerRules.ChainCircuits.BuiltSlotGames.games
#print axioms LedgerRules.ChainCircuits.BuiltSlotGames.built
#print axioms LedgerRules.ChainCircuits.BuiltSlotGames.gamesQuad
#print axioms LedgerRules.ChainCircuits.BuiltSlotGames.safe
