import HostLayer.DesignSummary
import LedgerRules.StreamingAllGames
/-! objN with own files: the node without reads or service (any Stream), a host disk, the device signD. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.HostCore
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Criterion LedgerRules.SortingForm List
variable [ChainCircuits.Stream]
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {em : Bool} {cap : Option Nat}
def Cached.strm (X : Cached (ChainCircuits.node P Hs em cap W o)) : Cached (nodeN P Hs em cap W o) :=
  ⟨X.D, X.d0, X.doc, X.accept, X.part, X.prove, fun _ d _ _ _ _ _ => noAsk.map (·.1, d), X.absorb⟩
theorem valid_M {ch s} (v : Valid (nodeN P Hs em cap W o) ch s) : Valid (node P Hs em cap W o) ch s := by
  induction v with | nil => exact .nil | cons _ e i => exact .cons i e
theorem Cached.Law.strm {X : Cached (ChainCircuits.node P Hs em cap W o)} {priv I} (L : X.Law priv I) : X.strm.Law priv I := have u := @valid_M _ W _ o P Hs em cap
  ⟨L.unit, L.bare, L.inv0, fun b x i v => L.accept b x i (u v), fun b x i v => L.acceptAny b x i (u v), fun q co i v => L.part q co i (u v),
    fun p sg hs fee dp co i v => L.prove p sg hs fee dp co i (u v), fun _ _ _ _ i _ =>
      ⟨Option.map_map .., fun _ m => by obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 m; exact ⟨i, subset_append_left ..⟩⟩,
    fun fs i v => L.absorb fs i (u v)⟩
theorem cover_M : Cover (nodeN P Hs em cap W o) := fun p0 ps od pl j ks ch sg fee dp co r e => by
  obtain ⟨y, e1, rfl⟩ := Option.map_eq_some_iff.1 e
  have F := cover_K (o := o) (P := P) (Hs := Hs) (low := fun _ => 0) (ar := arch o P Hs) p0 ps od pl j ks ch sg fee dp co y e1
  obtain ⟨z, e2, rfl⟩ := Option.map_eq_some_iff.1 e1
  obtain ⟨_, _, e3⟩ := Option.bind_eq_some_iff.1 e2; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 ((proveWith_eq ..).symm.trans e3)
  exact ⟨F.1, fun f m => F.2 f (Eq.subst (motive := (f ∈ ·)) (if_pos (Variants.door_one _)) m)⟩
end
variable {P : Par} {Hs : Hist} {mde : Mode}
def dkM (P : Par) (Hs : Hist) (priv : Bool) : Fam (nodeN P Hs true none) := fun W _ o => (dkN P Hs priv W o).strm
def devM (X : Fam (nodeN P Hs true none)) : StrictDevice.Fam X.design := fun _ _ o => ⟨signD o P, StrictDevice.spoil o P⟩
abbrev objN (P : Par) (Hs : Hist) (priv : Bool) : Design := (devM (dkM P Hs priv)).design
theorem dkM_law (hP : P.Ok) (priv) : (dkM P Hs priv).Law priv := fun W _ o => let ⟨_, L⟩ := dkN_law (Hs := Hs) hP priv W o; ⟨_, L.strm⟩
theorem devM_law (hP : P.Ok) (priv) : (devM (dkM P Hs priv)).Law := fun W _ o => ⟨rfl, fun _ => let ⟨_, L⟩ := dkM_law (Hs := Hs) hP priv W o
  ⟨_, StrictDevice.law_K (X := QuietNodeDuties.kind P Hs true none W o) (Variants.lvN.prof none) hP L _ (StrictDevice.spoil_sign hP) StrictDevice.spoil_words fun _ _ h => ite_eq_left h⟩⟩
theorem on_N [Flo P Hs] (h : QuietNodeDuties.Owed P Hs) (priv g) (hg : g ∉ [.delegAll, .agg, .order, .syncList, .sync]) : MeetsOn priv (objN P Hs priv) mde g :=
  StrictDevice.on (devM_law h.ok priv) (meets_on _ (dkM_law h.ok priv) (fun _ _ _ => cover_M)
    (fun lt _ _ t => let ⟨law, _, _, pl⟩ := h.law lt t; QuietNodeDuties.duty knows_sym pl (virtPub_empty h.live.vt) h.ok law.toSound) (QuietNodeDuties.games h mde g hg fun _ => .inr rfl))
/-- stolen disks in every play -/
theorem theft_M [Flo P Hs] (h : QuietNodeDuties.Owed P Hs) (priv g) (hg : g ∉ [.delegAll, .agg, .order, .syncList, .sync, .refee]) : Meets (objN P Hs priv) mde g :=
  StrictDevice.meets (devM_law h.ok priv) <| LedgerRules.Solo.meets fun lt a r ms w t e => by
  obtain ⟨law, dl, dp, pl⟩ := h.law lt t; obtain ⟨_, L⟩ := dkM_law (Hs := Hs) h.ok priv Term (symOps lt)
  have ev := envOk_sym (accts := a) (roles := r) t; have vp : VirtPub (symOps lt) P := virtPub_empty h.live.vt; have hP := h.ok
  obtain ⟨k, Z, G, q⟩ := run_rch (X := []) L Ok.start rch_start e
  have cl := q.clean _ (QuietNodeDuties.duty knows_sym pl vp hP law.toSound) fun p _ => knows_sym.atom.1 p
  by_cases s : g = .stateless
  · exact s ▸ win_false fun _ _ n => no_stateless L (sim L) k cover_M q.inv n cl knows_sym.mem
  refine Bool.eq_false_iff.2 fun z => Bool.eq_false_iff.1 ?_ (win_to L (sim L) k cover_M q.inv g s z)
  let N : Slot (symOps lt) P Hs := .plain law.toSound (by rw [h.live.vt]; rfl)
  rcases (by revert hg; cases g <;> decide : g ∈ .graft :: integrity ∨ g ∈ Variants.eleven ∨ g = .key ∨ g = .prune ∨ g = .canon ∨ g = .deleg) with u | u | rfl | rfl | rfl | rfl
  · exact X.no_win (X := QuietNodeDuties.kind P Hs true none _ _) (N := N) QuietNodeDuties.like ⟨nc_sym lt _, ev.num, hP⟩ (Subset.refl _) q.inv ev mde g u
  · exact Variants.live_likeT (N := N) (Variants.lvN.prof none) law (dl _) h.live.n h.live.win ev idxInj_sym ⟨nc_sym lt _, ev.num, hP⟩ q u (fun _ => Variants.tmp_sym _ hP q.inv) (Subset.refl _)
  · exact X.key_XT (Y := QuietNodeDuties.kind P Hs true none) h.op (fun _ _ _ h D => X.dutyP (X.dutyN0 (X.dutyV h.z (X.dutyS h D))) (fun _ => h.hash) _) mde q
  · exact Variants.QuietNodeProfiles.no_prune (Variants.lvN.prof none) hP law dp q.inv fun y m x mx K mk => knows_sym.mem K x mk ((cl.packs y m).1 x (mem_append_left _ mx))
  · exact Variants.QuietNodeProfiles.no_canon ev q.inv
  · exact Variants.QuietNodeProfiles.no_deleg knows_sym pl vp hP law.toSound q.inv cl
theorem all_N [Flo P Hs] (h : QuietNodeDuties.Owed P Hs) (priv g) (hg : g ∉ [.delegAll, .agg, .order, .syncList, .sync]) (f : g = .refee → priv = false) : Meets (objN P Hs priv) mde g := by
  by_cases u : g = .refee
  · cases f u; exact (on_N h false g hg).all.meets
  · exact theft_M h priv g (by revert hg u; cases g <;> decide)
variable (s : Sw) (mde) (priv : Bool)
omit [ChainCircuits.Stream] in
theorem ow1 : QuietNodeDuties.Owed s.par (S1 s) := QuietNodeDuties.owed1 s.ok.ok s.ok.toLive s.ok.lag
omit [ChainCircuits.Stream] in
theorem owE : QuietNodeDuties.Owed s.par (Sb s).ended := QuietNodeDuties.owedE (s.quadOk false _)
theorem disk_N : HasDisk (objN s.par (S1 s) priv) ∧ HasDisk (objN s.par (Sb s).ended priv) := by
  constructor <;> refine hasDisk_of ?_ <;> obtain ⟨_ | _, _ | _, _ | _, _ | _⟩ := s <;> cases priv <;> kernel_rfl
/-- 24 hard games and refork MET (private disk: refee while no disk is stolen, on_N) -/
theorem met_N (g) (h : g ∉ [.delegAll, .agg, .order, .syncList, .sync]) (f : g = .refee → priv = false) :
    Met (objN s.par (S1 s) priv) mde g ∧ Met (objN s.par (Sb s).ended priv) mde g :=
  have n : g ≠ .sync := by rintro rfl; exact h (by decide)
  ⟨met_of (SettingsGames.pGap s Term symOps :) (all_N (ow1 s) priv g h f) (disk_N s priv).1 (absurd · n), met_of (SettingsGames.pQuad s Term symOps false :) (all_N (owE s) priv g h f) (disk_N s priv).2 (absurd · n)⟩
theorem laws_N {P Hs W} [DecidableEq W] {o : Ops W} : (Wire (objA P Hs priv W o) → Wire (objN P Hs priv W o)) ∧ PostLaw (objN P Hs priv W o) ∧
    Params (objN P Hs priv W o) = Params (core o P Hs fun _ => 0) := ⟨id, core_post o P Hs (fun _ => 0) (arch o P Hs), rfl⟩
theorem games_at {P Hs S} [Flo P Hs] (h : QuietNodeDuties.Owed P Hs) (ow : BuiltFileCheck.Owes S) (wp : ∀ W [DecidableEq W] o, Wire (objA P Hs false W o) ∧ Params (objA P Hs false W o) = true) :
    Games (objN P Hs false) mde [.agg, .sync] fun _ W _ o E ms => BuiltFileCheck.calls (QuietNodeDuties.kind P Hs true none) S W o E ((ms.map StrictDevice.reM).map reM) :=
  ⟨fun W _ o => ⟨(laws_N false).1 (wp W o).1, (laws_N false).2.2.trans (wp W o).2⟩, fun _ _ => (laws_N false).2.1,
    fun g a x => all_N h false g (by revert a x; cases g <;> decide) fun _ => rfl, fun g a => StrictDevice.any_hash (devM_law h.ok false)
      (meets_theft (dkM P Hs false) (dkM_law h.ok false) (fun _ _ _ => rfl) a (QuietNodeDuties.class_one h.ok h.live.vt ow mde g a))⟩
/-- Passes less privacy, agg and sync; public disk -/
theorem games_N : (Games (objN s.par (S1 s) false) mde [.agg, .sync] fun _ W _ o E ms => BuiltFileCheck.calls (QuietNodeDuties.kind s.par (S1 s) true none) (QuietNodeDuties.sGap s.par s.two s.rows) W o E ((ms.map StrictDevice.reM).map reM)) ∧
    Games (objN s.par (Sb s).ended false) mde [.agg, .sync] fun _ W _ o E ms => BuiltFileCheck.calls (QuietNodeDuties.kind s.par (Sb s).ended true none) (BuiltFileCheck.sE s.par s.two 13 8 16384) W o E ((ms.map StrictDevice.reM).map reM) :=
  ⟨games_at mde (ow1 s) (QuietNodeDuties.owesGap s.ok.ok s.ok.toLive s.ok.lag) (games_A s mde).1.1, games_at mde (owE s) (BuiltFileCheck.owesE (s.quadOk false _)) (games_A s mde).2.1⟩
end LedgerRules.HostCore
#print axioms LedgerRules.HostCore.met_N
#print axioms LedgerRules.HostCore.games_N
