import HostLayer.OwnFilesNodeDevice
import LedgerRules.PartlessNodeGames
/-! objM: the node without parts, reads or service (any Stream), a host disk, the device signD. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.HostCore
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Criterion LedgerRules.SortingForm List
variable [ChainCircuits.Stream]
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {em : Bool}
def Cached.strb (X : Cached (DV P Hs em W o)) : Cached (nodeB P Hs em W o) :=
  ⟨X.D, X.d0, X.doc, X.accept, X.part, X.prove, fun _ d _ _ _ _ _ => noAsk.map (·.1, d), X.absorb⟩
theorem valid_B {ch s} (v : Valid (nodeB P Hs em W o) ch s) : Valid (DV P Hs em W o) ch s := by
  induction v with | nil => exact .nil | cons _ e i => exact .cons i e
theorem Cached.Law.strb {X : Cached (DV P Hs em W o)} {priv I} (L : X.Law priv I) : X.strb.Law priv I := have u := @valid_B _ W _ o P Hs em
  ⟨L.unit, L.bare, L.inv0, fun b x i v => L.accept b x i (u v), fun b x i v => L.acceptAny b x i (u v), fun q co i v => L.part q co i (u v),
    fun p sg hs fee dp co i v => L.prove p sg hs fee dp co i (u v), fun _ _ _ _ i _ =>
      ⟨Option.map_map .., fun _ m => by obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 m; exact ⟨i, subset_append_left ..⟩⟩,
    fun fs i v => L.absorb fs i (u v)⟩
theorem cover_B : Cover (nodeB P Hs em W o) := fun p0 ps od pl j ks ch sg fee dp co y e1 => by
  have F := cover_K (o := o) (P := P) (Hs := Hs) (low := fun _ => 0) (ar := arch o P Hs) p0 ps od pl j ks ch sg fee dp co y e1
  obtain ⟨z, e2, rfl⟩ := Option.map_eq_some_iff.1 e1
  obtain ⟨_, _, e3⟩ := Option.bind_eq_some_iff.1 e2; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 ((proveWith_eq ..).symm.trans e3)
  exact ⟨F.1, fun f m => F.2 f (Eq.subst (motive := (f ∈ ·)) (if_pos (Variants.door_one _)) m)⟩
end
variable {P : Par} {Hs : Hist} {mde : Mode}
def dkV (P : Par) (Hs : Hist) : Bool → Fam (DV P Hs true) | true => V1 P Hs true | false => V2 P Hs true
theorem dkV_law (hP : P.Ok) : ∀ priv, (dkV P Hs priv).Law priv | true => v1_law hP | false => v2_law hP
def dkB (P : Par) (Hs : Hist) (priv : Bool) : Fam (nodeB P Hs true) := fun W _ o => (dkV P Hs priv W o).strb
def devB (X : Fam (nodeB P Hs true)) : StrictDevice.Fam X.design := fun _ _ o => ⟨signD o P, StrictDevice.spoil o P⟩
abbrev objM (P : Par) (Hs : Hist) (priv : Bool) : Design := (devB (dkB P Hs priv)).design
theorem dkB_law (hP : P.Ok) (priv) : (dkB P Hs priv).Law priv := fun W _ o => let ⟨_, L⟩ := dkV_law (Hs := Hs) hP priv W o; ⟨_, L.strb⟩
theorem devB_law (hP : P.Ok) (priv) : (devB (dkB P Hs priv)).Law := fun W _ o => ⟨rfl, fun _ => let ⟨_, L⟩ := dkB_law (Hs := Hs) hP priv W o
  ⟨_, StrictDevice.law_K (X := PartlessNodeList.kind P Hs true W o) Variants.lvN hP L _ (StrictDevice.spoil_sign hP) StrictDevice.spoil_words fun _ _ h => ite_eq_left h⟩⟩
theorem on_M [Flo P Hs] (h : QuietNodeDuties.Owed P Hs) (priv g) (hg : g ∉ [.delegAll, .order, .syncList, .sync]) : MeetsOn priv (objM P Hs priv) mde g :=
  StrictDevice.on (devB_law h.ok priv) (meets_on _ (dkB_law h.ok priv) (fun _ _ _ => cover_B)
    (fun lt _ _ t => let ⟨law, _, _, pl⟩ := h.law lt t; PartlessNodeList.duty knows_sym pl (virtPub_empty h.live.vt) h.ok law.toSound) (PartlessNodeList.games h mde g hg))
/-- stolen disks in every play -/
theorem theft_B [Flo P Hs] (h : QuietNodeDuties.Owed P Hs) (priv g) (hg : g ∉ [.delegAll, .order, .syncList, .sync, .refee]) : Meets (objM P Hs priv) mde g :=
  StrictDevice.meets (devB_law h.ok priv) <| LedgerRules.Solo.meets fun lt a r ms w t e => by
  obtain ⟨law, dl, dp, pl⟩ := h.law lt t; obtain ⟨_, L⟩ := dkB_law (Hs := Hs) h.ok priv Term (symOps lt)
  have ev := envOk_sym (accts := a) (roles := r) t; have vp : VirtPub (symOps lt) P := virtPub_empty h.live.vt; have hP := h.ok
  obtain ⟨k, Z, G, q⟩ := run_rch (X := []) L Ok.start rch_start e
  have cl := q.clean _ (PartlessNodeList.duty knows_sym pl vp hP law.toSound) fun p _ => knows_sym.atom.1 p
  by_cases s : g = .stateless
  · exact s ▸ win_false fun _ _ n => no_stateless L (sim L) k cover_B q.inv n cl knows_sym.mem
  refine Bool.eq_false_iff.2 fun z => Bool.eq_false_iff.1 ?_ (win_to L (sim L) k cover_B q.inv g s z)
  let N : Slot (symOps lt) P Hs := .plain law.toSound (by rw [h.live.vt]; rfl)
  rcases (by revert hg; cases g <;> decide : g ∈ .graft :: integrity ∨ g ∈ Variants.eleven ∨ g = .key ∨ g = .prune ∨ g = .canon ∨ g = .agg ∨ g = .deleg) with u | u | rfl | rfl | rfl | rfl | rfl
  · exact X.no_win (X := PartlessNodeList.kind P Hs true _ _) (N := N) PartlessNodeList.like ⟨nc_sym lt _, ev.num, hP⟩ (Subset.refl _) q.inv ev mde g u
  · exact Variants.live_likeT (N := N) Variants.lvN law (dl _) h.live.n h.live.win ev idxInj_sym ⟨nc_sym lt _, ev.num, hP⟩ q u (fun _ => Variants.tmp_sym _ hP q.inv) (Subset.refl _)
  · exact X.key_XT (Y := PartlessNodeList.kind P Hs true) h.op (fun _ _ _ h D => X.dutyN0 (X.dutyV h.z (X.dutyS h D))) mde q
  · exact Variants.QuietViewGames.no_prune Variants.lvN hP law dp q.inv fun y m x mx K mk => knows_sym.mem K x mk ((cl.packs y m).1 x mx)
  · exact Variants.QuietViewGames.no_canon ev q.inv
  · exact Variants.PartlessAgg.no_aggB (N := N) ev law pl (by have := dp.kept; omega) knows_sym q.inv cl ⟨nc_sym lt _, ev.num, hP⟩
  · exact Variants.QuietViewGames.no_deleg knows_sym pl vp hP law.toSound q.inv cl
theorem all_M [Flo P Hs] (h : QuietNodeDuties.Owed P Hs) (priv g) (hg : g ∉ [.delegAll, .order, .syncList, .sync]) (f : g = .refee → priv = false) : Meets (objM P Hs priv) mde g := by
  by_cases u : g = .refee
  · cases f u; exact (on_M h false g hg).all.meets
  · exact theft_B h priv g (by revert hg u; cases g <;> decide)
variable (s : Sw) (mde) (priv : Bool)
theorem disk_M : HasDisk (objM s.par (S1 s) priv) ∧ HasDisk (objM s.par (Sb s).ended priv) := by
  constructor <;> refine hasDisk_of ?_ <;> obtain ⟨_ | _, _ | _, _ | _, _ | _⟩ := s <;> cases priv <;> kernel_rfl
/-- 25 hard games and refork MET (private disk: refee while no disk is stolen, on_M) -/
theorem met_M (g) (h : g ∉ [.delegAll, .order, .syncList, .sync]) (f : g = .refee → priv = false) :
    Met (objM s.par (S1 s) priv) mde g ∧ Met (objM s.par (Sb s).ended priv) mde g :=
  have n : g ≠ .sync := by rintro rfl; exact h (by decide)
  ⟨met_of (SettingsGames.pGap s Term symOps :) (all_M (ow1 s) priv g h f) (disk_M s priv).1 (absurd · n), met_of (SettingsGames.pQuad s Term symOps false :) (all_M (owE s) priv g h f) (disk_M s priv).2 (absurd · n)⟩
theorem laws_M {P Hs W} [DecidableEq W] {o : Ops W} : (Wire (nodeC P Hs true W o) → Wire (objM P Hs priv W o)) ∧ PostLaw (objM P Hs priv W o) ∧
    Params (objM P Hs priv W o) = Params (core o P Hs fun _ => 0) := ⟨fun h => by
    cases priv
    · exact wire_c (X := dkB P Hs false W o) h (doc_inj nid2_inj)
    · exact wire_c (X := dkB P Hs true W o) h (doc_inj nid1_inj), core_post o P Hs (fun _ => 0) (arch o P Hs), rfl⟩
theorem games_atM {P Hs S} [Flo P Hs] (h : QuietNodeDuties.Owed P Hs) (ow : BuiltFileCheck.Owes S) (wp : ∀ W [DecidableEq W] o, Wire (nodeC P Hs true W o) ∧ Params (core o P Hs fun _ => 0) = true) :
    Games (objM P Hs false) mde [.sync] fun _ W _ o E ms => BuiltFileCheck.calls (PartlessNodeList.kind P Hs true) S W o E ((ms.map StrictDevice.reM).map reM) :=
  ⟨fun W _ o => ⟨(laws_M false).1 (wp W o).1, (laws_M false).2.2.trans (wp W o).2⟩, fun _ _ => (laws_M false).2.1,
    fun g a x => all_M h false g (by revert a x; cases g <;> decide) fun _ => rfl, fun g a => StrictDevice.any_hash (devB_law h.ok false)
      (meets_theft (dkB P Hs false) (dkB_law h.ok false) (fun _ _ _ => rfl) a (PartlessNodeList.class_one h.ok h.live.vt ow mde g a))⟩
/-- Passes less privacy and sync; public disk -/
theorem games_M : (Games (objM s.par (S1 s) false) mde [.sync] fun _ W _ o E ms => BuiltFileCheck.calls (PartlessNodeList.kind s.par (S1 s) true) (QuietNodeDuties.sGap s.par s.two s.rows) W o E ((ms.map StrictDevice.reM).map reM)) ∧
    Games (objM s.par (Sb s).ended false) mde [.sync] fun _ W _ o E ms => BuiltFileCheck.calls (PartlessNodeList.kind s.par (Sb s).ended true) (BuiltFileCheck.sE s.par s.two 13 8 16384) W o E ((ms.map StrictDevice.reM).map reM) :=
  ⟨games_atM mde (ow1 s) (QuietNodeDuties.owesGap s.ok.ok s.ok.toLive s.ok.lag) fun W _ o => ⟨Vw.wire, SettingsGames.pGap s W o⟩, games_atM mde (owE s) (BuiltFileCheck.owesE (s.quadOk false _)) fun W _ o => ⟨Vw.wire_end, SettingsGames.pQuad s W o false⟩⟩
end LedgerRules.HostCore
#print axioms LedgerRules.HostCore.met_M
#print axioms LedgerRules.HostCore.games_M
