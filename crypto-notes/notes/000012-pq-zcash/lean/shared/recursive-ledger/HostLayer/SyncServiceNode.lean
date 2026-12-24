import HostLayer.SecondDiskRun
import LedgerRules.ServiceCoreKind
/-! The node without parts, with a sync service (nodeS), with hosts that keep a disk: the list is built from the synced archive. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.HostCore
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Criterion LedgerRules.SortingForm List
variable [SvOrd]
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} (em : Bool)
def Cached.serve (X : Cached (DV P Hs em W o)) (ar : X.D → Arch W (Hs.S W)) : Cached (nodeS P Hs em W o) :=
  ⟨X.D, X.d0, X.doc, X.accept, X.part, X.prove, fun k d ch y pl _ co => let e := X.absorb k d ch []
    some (listAsk o P Hs (k y.1) y.2 ((ar e).born P (y.2.cm o)) pl co, e), X.absorb⟩
theorem valid_L {ch s} (v : Valid (nodeS P Hs em W o) ch s) : Valid (DV P Hs em W o) ch s := by
  induction v with | nil => exact .nil | cons _ e i => exact .cons i e
theorem Cached.Law.serve {X : Cached (DV P Hs em W o)} {priv I ar} (L : X.Law priv I) (a : ∀ k d ch, I k d → ar (X.absorb k d ch []) = arch o P Hs ch) :
    (X.serve em ar).Law priv I := have u := @valid_L _ W _ o P Hs em
  ⟨L.unit, L.bare, L.inv0, fun b x i v => L.accept b x i (u v), fun b x i v => L.acceptAny b x i (u v), fun q co i v => L.part q co i (u v),
    fun p sg hs fee dp co i v => L.prove p sg hs fee dp co i (u v), fun {k d ch _} x pol _ co i v =>
      ⟨congrArg (fun A : Arch W (Hs.S W) => some (listAsk o P Hs (k x.1) x.2 (A.born P (x.2.cm o)) pol co)) (a k d ch i), fun _ m => by cases m; exact L.absorb [] i (u v)⟩,
    fun fs i v => L.absorb fs i (u v)⟩
theorem cover_L : Cover (nodeS P Hs em W o) := fun p0 ps od pl j ks ch sg fee dp co r e => have F := cover_V em p0 ps od pl j ks ch sg fee dp co r e; ⟨F.1, F.2⟩
variable {em}
theorem dutyDL {E : Env W} {Q} (k : Knows o E Q) (pl : PubLaw o P Hs) (vp : VirtPub o P) (hP : P.Ok) (law : ChainCircuits.Sound o P Hs) : Duty (nodeS P Hs em W o) E Q :=
  X.dutyL (fun p a n t m j g h => pl.nf k.good _ (by
    obtain ⟨k1, k2, k3, _⟩ := k.keys p a.2
    have z := k.good.mkOf (P := P) k3 (k.good.h2 (t := DomainTagNumber.ow) k1 k2) (dq_note.1 g).2.2 (dq_note.1 g).2.1
    rcases h with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    exacts [z, k.good.h2 z (k.good.num _), k.atom.2.1 _ _])) (dutyDV k pl vp hP law)
/-- stateless: any slot, words and hash, stolen disks too -/
theorem stateless_L {Y : Cached (nodeS P Hs em W o)} {priv I} (L : Y.Law priv I) {E : Env W} {ms w} (e : run E (World.start Y.core) ms = some w) {mde}
    {Q} (k : Knows o E Q) (pl : PubLaw o P Hs) (vp : VirtPub o P) (hP : P.Ok) (law : ChainCircuits.Sound o P Hs) : win mde E w .stateless = false :=
  let ⟨a, _, _, q⟩ := run_rch (X := []) L Ok.start rch_start e
  win_false fun _ _ n => no_stateless L (sim L) a (cover_L em) q.inv n (q.clean _ (dutyDL k pl vp hP law) fun p _ => k.atom.1 p) k.mem
end
def L1 (P Hs em) : Fam (nodeS P Hs em) := fun W _ o => (V1 P Hs em W o).serve em Dk.ar
def L2 (P Hs em) : Fam (nodeS P Hs em) := fun W _ o => (V2 P Hs em W o).serve em Dk.ar
variable {P : Par} {Hs : Hist} {em : Bool} {mde : Mode}
theorem l1_law (ok : P.Ok) : (L1 P Hs em).Law true := fun _ _ _ =>
  ⟨_, ((lawG ok wideS keeps1 acc1_ok).onV em).serve em fun _ _ ch i => (Dk.eq _).trans (congrArg _ (i.sync keeps1 ch).2)⟩
theorem l2_law (ok : P.Ok) : (L2 P Hs em).Law false := fun _ _ _ =>
  ⟨_, ((lawG ok wideS keeps2 (acc2_ok (tr := false) nofun)).onV em).serve em fun _ _ ch i => (Dk.eq _).trans (congrArg _ (i.sync keeps2 ch).2)⟩
theorem serve_laws (W) [DecidableEq W] (o) (h : Wire (nodeS P Hs em W o)) : ∀ D ∈ [(L1 P Hs em).design, (L2 P Hs em).design],
    Wire (D W o) ∧ PostLaw (D W o) ∧ Params (D W o) = Params (core o P Hs fun _ => 0) := by
  simp only [mem_cons, not_mem_nil, or_false]; rintro _ (rfl | rfl)
  · exact ⟨wire_c h (doc_inj nid1_inj), core_post o P Hs (fun _ => 0) (arch o P Hs), rfl⟩
  · exact ⟨wire_c h (doc_inj nid2_inj), core_post o P Hs (fun _ => 0) (arch o P Hs), rfl⟩
/-- a game of the diskless core carries to any lawful disk on admitted plays -/
theorem serve_on (X : Fam (nodeS P Hs em)) {priv} (L : X.Law priv) (hP : P.Ok) (vt : P.vt = .empty) (pl : ∀ lt, PubLaw (symOps lt) P Hs)
    (law : ∀ lt, StrictTotal lt → ChainCircuits.Sound (symOps lt) P Hs) {g} (h : LedgerRules.Solo (nodeS P Hs em) mde g) : MeetsOn priv X.design mde g :=
  meets_on X L (fun _ _ _ => cover_L em) (fun lt _ _ t => dutyDL knows_sym (pl lt) (virtPub_empty vt) hP (law lt t)) h
theorem serve_disk (s : Sw) (em) : ∀ D ∈ [S1 s, Sb s, (Sb s).ended].flatMap fun H => [(L1 s.par H em).design, (L2 s.par H em).design], HasDisk D :=
  fun D m => hasDisk_of <| by
  refine all_eq_true.1 ?_ D m
  clear m; obtain ⟨_ | _, _ | _, _ | _, _ | _⟩ := s <;> cases em <;> kernel_rfl
end LedgerRules.HostCore
#print axioms LedgerRules.HostCore.serve_disk
#print axioms LedgerRules.HostCore.serve_on
