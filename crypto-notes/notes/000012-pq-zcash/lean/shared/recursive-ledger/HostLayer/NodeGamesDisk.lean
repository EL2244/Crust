import HostLayer.StolenPrivateDisk
import HostLayer.LawfulCacheTransfer
import HostLayer.CachedHostLaws
/-! The games for the node (NodeCore) with hosts that keep a disk. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.HostCore
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Criterion List
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} (em : Bool) (cap : Option Nat)
/-- a host of the wire-order core, on the node -/
def Cached.node (X : Cached (coreS o P Hs (fun _ => 0) (arch o P Hs))) : Cached (node P Hs em cap W o) :=
  { D := X.D, d0 := X.d0, doc := X.doc, accept := X.accept, part := X.part, ask := X.ask, absorb := X.absorb
    prove := (prof o X.core cap).prove }
theorem valid_S {ch s} (v : Valid (node P Hs em cap W o) ch s) : Valid (coreS o P Hs (fun _ => 0) (arch o P Hs)) ch s := by
  induction v with | nil => exact .nil | cons _ e i => exact .cons i (X.appV (low := fun _ => 0) (ar := arch o P Hs) e).2
theorem Cached.Law.node {X : Cached (coreS o P Hs (fun _ => 0) (arch o P Hs))} {priv I} (L : X.Law priv I) : (X.node em cap).Law priv I :=
  have u := @valid_S W _ o P Hs em cap
  ⟨L.unit, L.bare, L.inv0, fun b x i v => L.accept b x i (u v), fun b x i v => L.acceptAny b x i (u v), fun q co i v => L.part q co i (u v),
    fun {k d ch s} p sg hs fee dp co i v => by
      obtain ⟨a, b⟩ := L.prove p sg (hs.map (·.1)) fee dp co i (u v)
      refine ⟨?_, fun r m => ?_⟩
      · have := congrArg (Option.map fun r => (((r.1, [(⟨0, ch.length - dp, co 63, Doc.sortOn o.lt .w ((r.1.map (·.1)).map (·.m o P)), []⟩ : Piece W)]), r.2))) a
        rw [Option.map_map, Option.map_map] at this
        exact (Option.map_map ..).trans (this.trans (by symm; exact Option.map_map ..))
      · obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 m
        refine ⟨(b y e).1, fun x h => (mem_append.1 ((b y e).2 h)).elim (mem_append_left _) fun h => mem_append_right _ ?_⟩
        cases priv; exact h
        exact (mem_append.1 h).elim (mem_append_left _) fun h => mem_append_right _ (mem_append_left _ h),
    fun x pol e co i v => L.ask x pol e co i (u v), fun fs i v => L.absorb fs i (u v)⟩
theorem cover_N : Cover (node P Hs em cap W o) := fun p0 ps od pl j ks ch sg fee dp co r e => by
  obtain ⟨y, e1, rfl⟩ := Option.map_eq_some_iff.1 e
  have F := cover_K (o := o) (P := P) (Hs := Hs) (low := fun _ => 0) (ar := arch o P Hs) p0 ps od pl j ks ch sg fee dp co y e1
  obtain ⟨z, e2, rfl⟩ := Option.map_eq_some_iff.1 e1
  obtain ⟨_, _, e3⟩ := Option.bind_eq_some_iff.1 e2; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 ((proveWith_eq ..).symm.trans e3)
  exact ⟨F.1, fun f m => F.2 f (Eq.subst (motive := (f ∈ ·)) (if_pos (Variants.door_one _)) m)⟩
variable {em cap} {Y : Cached (node P Hs em cap W o)} {priv I} (L : Y.Law priv I) {E : Env W} {ms w} (e : run E (World.start Y.core) ms = some w) {mde}
include L e
/-- stateless: any slot, words and hash, stolen disks too, no call listed -/
theorem stateless_N {Q} (k : Knows o E Q) (pl : PubLaw o P Hs) (vp : VirtPub o P) (hP : P.Ok) (law : ChainCircuits.Sound o P Hs) : win mde E w .stateless = false :=
  let ⟨a, _, _, q⟩ := run_rch (X := []) L Ok.start rch_start e
  win_false fun _ _ n => no_stateless L (sim L) a (cover_N em cap) q.inv n (q.clean _ (Variants.PrivateDiskNode.dutyN k pl vp hP law) fun p _ => k.atom.1 p) k.mem
end
variable {P : Par} {Hs : Hist} {two cv em : Bool} {d m R : Nat} {cap : Option Nat} {mde : Mode}
/-- any lawful disk, any slot with its duties, free terms, stolen disks too: 25 games -/
theorem theft_N [Flo P Hs] {lt a r} (t : StrictTotal lt) {Y : Cached (node P Hs em cap Term (symOps lt))} {priv I} (L : Y.Law priv I) (hP : P.Ok) (pv : P.Live)
    (N : Slot (symOps lt) P Hs) (op : ∀ lt p, Key.Open (symOps lt) P Hs (Key.Pub p)) {g} (h : g ∉ [Game.delegAll, .order, .syncList, .agg, .refee])
    (du : g ∈ Variants.fifteen → ∃ law : Law (symOps lt) P Hs, ∀ D, Duties law (nfIn N D)) {ms w}
    (e : run (symEnv a r lt) (World.start Y.core) ms = some w) : win mde (symEnv a r lt) w g = false := by
  have ev := envOk_sym (accts := a) (roles := r) t
  by_cases s : g = .stateless
  · subst s; obtain ⟨law, du⟩ := du (by decide); exact stateless_N L e knows_sym (du []).pub (virtPub_empty pv.vt) hP law.toSound
  obtain ⟨k, Z, G, q⟩ := run_rch (X := []) L Ok.start rch_start e
  refine Bool.eq_false_iff.2 fun z => Bool.eq_false_iff.1 ?_ (win_to L (sim L) k (cover_N em cap) q.inv g s z)
  have : g ∈ .graft :: integrity ∨ g ∈ Variants.fifteen ∨ g = .key := by revert h; cases g <;> decide
  rcases this with u | u | rfl
  · exact X.no_win (X := Nd.kind P Hs em cap _ _) (N := N) Nd.like ⟨nc_sym lt _, ev.num, hP⟩ (Subset.refl _) q.inv ev mde g u
  · obtain ⟨law, du⟩ := du u
    exact Variants.PrivateDiskNode.live_profT (N := N) law (du _) ⟨pv.vt ▸ empty_nat, pv.n, pv.win, pv.dI⟩ ev knows_sym idxInj_sym ⟨nc_sym lt _, ev.num, hP⟩ q u
      (fun _ => Variants.tmp_sym _ hP q.inv) (Subset.refl _)
  · exact X.key_XT (Y := Nd.kind P Hs em cap) op (fun _ _ _ h D => X.dutyP (X.dutyV h.z (X.dutyS h D)) (fun _ => h.hash) _) mde q
/-- N1: chain, archive, notes, flags, plan files, forms. N2: public words and pointers. -/
def N1 (P Hs em cap) : Fam (node P Hs em cap) := fun _ _ o => (s1 o P Hs).node em cap
def N2 (P Hs em cap) : Fam (node P Hs em cap) := fun _ _ o => (s2 o P Hs false).node em cap
theorem n1_law (ok : P.Ok) : (N1 P Hs em cap).Law true := fun _ _ _ => ⟨_, (lawG ok wideS keeps1 acc1_ok).node em cap⟩
theorem n2_law (ok : P.Ok) : (N2 P Hs em cap).Law false := fun _ _ _ => ⟨_, (lawG ok wideS keeps2 (acc2_ok (tr := false) nofun)).node em cap⟩
theorem wire_c {W} [DecidableEq W] {c : Core W} {X : Cached c} (h : Wire c) (i : ∀ a b, X.doc a = X.doc b → a = b) : Wire X.core :=
  let ⟨a, b, d, e, f, g, j, k, l, m, _, n⟩ := h; ⟨a, b, d, e, f, g, j, k, l, m, i, n⟩
theorem node_laws (W) [DecidableEq W] (o) (h : Wire (node P Hs em cap W o)) : ∀ D ∈ [(N1 P Hs em cap).design, (N2 P Hs em cap).design],
    Wire (D W o) ∧ PostLaw (D W o) ∧ Params (D W o) = Params (node P Hs em cap W o) := by
  simp only [mem_cons, not_mem_nil, or_false]; rintro _ (rfl | rfl)
  · exact ⟨wire_c h (doc_inj nid1_inj), Nd.post (em := em) (cap := cap), rfl⟩
  · exact ⟨wire_c h (doc_inj nid2_inj), Nd.post (em := em) (cap := cap), rfl⟩
/-- hGap: any lawful disk, theft in: 25 games; refee on admitted plays when mde = fresh or cap = none; class I for any words and hash -/
theorem node_games [Flo P (hGap P two R)] (hP : P.Ok) (pv : P.Live) (hl : two = true → P.lag = 0) (X : Fam (node P (hGap P two R) em cap)) {priv} (L : X.Law priv) :
    (∀ g, g ∉ [Game.delegAll, .order, .syncList, .agg, .refee] → LedgerRules.Solo X.design mde g) ∧ (mde = .fresh ∨ cap = none → MeetsOn priv X.design mde .refee) ∧ ∀ g, g.classI = true →
      MeetsAll X.design mde g 0 (2 ^ 256) 1 fun W _ o E ms => (Nd.calls P two em R cap g W o E (ms.map reM)).map fun a => .h a.1 a.2 :=
  have nv : P.vt.on = false := by rw [pv.vt]; rfl
  ⟨fun _ h lt _ _ _ _ t e => let ⟨_, L⟩ := L Term (symOps lt)
    theft_N t L hP pv (.plain (hGap_sound _ two hP R (ord_of t) (numInj_sym lt) hl) nv) (fun lt p => Key.open_hGap lt p nv two R) h
      (fun _ => ⟨_, fun _ => duties_hGap hP pv hl (ord_of t) (numInj_sym lt)⟩) e,
   fun hc => meets_on X L (fun _ _ _ => cover_N em cap) (fun lt _ _ t => Variants.PrivateDiskNode.dutyN knows_sym (hGap_pub two R) (virtPub_empty pv.vt) hP
      (hGap_sound _ two hP R (ord_of t) (numInj_sym lt) hl)) (Nd.refee hP nv hl hc),
   fun g h => meets_theft X L (fun _ _ _ => rfl) h (Nd.class_one hP pv hl mde g h)⟩
/-- hQuad on free terms (cv = false), any depth and rows, theft in; liveness under orders with ends -/
theorem node_built [Flo P (hQuad P two false d m R)] (h : P.QuadOk two false d m R) (X : Fam (node P (hQuad P two false d m R) em cap)) {priv} (L : X.Law priv) (g) (hg : g ∉ [Game.delegAll, .order, .syncList, .agg, .refee])
    (lt a r ms w) (t : StrictTotal lt) (en : g ∈ Variants.fifteen → Ends (symOps lt)) (e : run (symEnv a r lt) (World.start (X.design Term (symOps lt))) ms = some w) :
    win mde (symEnv a r lt) w g = false :=
  have nv : P.vt.on = false := by rw [h.live.vt]; rfl
  have ⟨hl, hm, hw, hr⟩ := hQuad_start h.start; have ho := ord_of t; have sp := split_plain (symOps lt) P; let ⟨_, L⟩ := L Term (symOps lt)
  let N := slotQuad h (envOk_sym (accts := a) (roles := r) t) sp (nc_sym lt [])
  theft_N t L h.ok h.live N (fun lt p => have k := Key.open_hGap lt p nv two 0; ⟨k.H, k.co, k.al, k.num, k.nf, k.vt⟩) hg (fun q => ⟨hQuad_law _ h.ok hl d m R ho (numInj_sym lt) sp hm hw, fun D =>
    ⟨hQuad_declD h.ok hl ho (numInj_sym lt) sp hm hw (en q) hr N.toSound (nc_sym lt D) fun _ _ => nofun, hQuad_prune h.ok hl ho (numInj_sym lt) sp hm hw h.wid.1,
      hQuad_pub .., hQuad_sync h.ok ho hl sp h.wid.2⟩⟩) e
/-- hQuad with either cv, any words (the byte instance: cv = true): stateless on all plays; a win of another game on an admitted play
    is a win of the diskless node by the same moves, which Nd.gamesQuad and Nd.bytesQuad exclude -/
theorem node_bytes {W} [DecidableEq W] {o : Ops W} (h : P.QuadOk two cv d m R) {Y : Cached (node P (hQuad P two cv d m R) em cap W o)} {priv I} (L : Y.Law priv I)
    {E : Env W} (ev : EnvOk o E) (sp : Split o P cv) {Q} (kn : Knows o E Q) {ms w} (e : run E (World.start Y.core) ms = some w) :
    win mde E w .stateless = false ∧ ∀ g, adm priv ms → win mde E w g = true →
      ∃ v, run E (World.start (node P (hQuad P two cv d m R) em cap W o)) (ms.map reM) = some v ∧ win mde E v g = true :=
  have s := stateless_N L e kn (hQuad_pub ..) (virtPub_empty h.live.vt) h.ok (hQuad_soundW h.ok h.start (ord_of ev.ord) ev.num sp)
  ⟨s, fun g a z => win_down L (cover_N em cap) (by rintro rfl; cases s.symm.trans z) a e z⟩
theorem host_node [Flo P (hGap P two R)] (hP : P.Ok) (pv : P.Live) (hl : two = true → P.lag = 0) (g) (h : g ∉ [Game.delegAll, .order, .syncList, .agg]) :
    (g ≠ .refee → LedgerRules.Solo (N1 P (hGap P two R) em cap).design mde g) ∧ ((g = .refee → mde = .fresh ∨ cap = none) → LedgerRules.Solo (N2 P (hGap P two R) em cap).design mde g) := by
  have n : g ≠ .refee → g ∉ [Game.delegAll, .order, .syncList, .agg, .refee] := by revert h; cases g <;> decide
  refine ⟨fun u => (node_games hP pv hl _ (n1_law hP)).1 g (n u), fun f => ?_⟩
  by_cases u : g = .refee
  · exact u ▸ ((node_games hP pv hl _ (n2_law hP)).2.1 (f u)).all
  · exact (node_games hP pv hl _ (n2_law hP)).1 g (n u)
end LedgerRules.HostCore
#print axioms LedgerRules.HostCore.host_node
#print axioms LedgerRules.HostCore.node_games
#print axioms LedgerRules.HostCore.node_built
#print axioms LedgerRules.HostCore.node_bytes
#print axioms LedgerRules.HostCore.node_laws
