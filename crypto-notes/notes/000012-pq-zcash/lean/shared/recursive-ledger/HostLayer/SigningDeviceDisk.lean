import HostLayer.HostsWithDisk
import HostLayer.OneDesignNode
import HostLayer.StrictDeviceTransfer
/-! The device signD, a host disk, 16 settings, em = true; S1 and Sb (16,384 rows, read with ends). objA: the node, tower view. objB: no parts, sync service.
    priv = false: disk 2 (public words, pointers); true: disk 1 (notes, flags, plan files). -/
namespace LedgerRules.HostCore
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Criterion LedgerRules.SortingForm List
section
variable {P : Par} {Hs : Hist} {em : Bool} {cap : Option Nat}
def devN (X : Fam (node P Hs em cap)) : StrictDevice.Fam X.design := fun _ _ o => ⟨signD o P, StrictDevice.spoil o P⟩
def devL [SvOrd] (X : Fam (nodeS P Hs em)) : StrictDevice.Fam X.design := fun _ _ o => ⟨signD o P, StrictDevice.spoil o P⟩
theorem devN_law (hP : P.Ok) {X : Fam (node P Hs em cap)} {priv} (L : X.Law priv) : (devN X).Law := fun W _ o => ⟨rfl, fun _ => let ⟨_, L⟩ := L W o
  ⟨_, StrictDevice.law_K (X := Nd.kind P Hs em cap W o) (Variants.lvV.prof cap) hP L _ (StrictDevice.spoil_sign hP) StrictDevice.spoil_words fun _ _ h => ite_eq_left h⟩⟩
theorem devL_law [SvOrd] (hP : P.Ok) {X : Fam (nodeS P Hs em)} {priv} (L : X.Law priv) : (devL X).Law := fun W _ o => ⟨rfl, fun _ => let ⟨_, L⟩ := L W o
  ⟨_, StrictDevice.law_K (X := BuiltSlotGames.kind P Hs em W o) Variants.lvL hP L _ (StrictDevice.spoil_sign hP) StrictDevice.spoil_words fun _ _ h => ite_eq_left h⟩⟩
variable (P Hs)
def dkN : Bool → Fam (node P Hs true none) | true => N1 P Hs true none | false => N2 P Hs true none
def dkL [SvOrd] : Bool → Fam (nodeS P Hs true) | true => L1 P Hs true | false => L2 P Hs true
abbrev objA (priv : Bool) : Design := (devN (dkN P Hs priv)).design
abbrev objB [SvOrd] (priv : Bool) : Design := (devL (dkL P Hs priv)).design
variable {P Hs}
theorem dkN_law (hP : P.Ok) : ∀ priv, (dkN P Hs priv).Law priv | true => n1_law hP | false => n2_law hP
theorem dkL_law [SvOrd] (hP : P.Ok) : ∀ priv, (dkL P Hs priv).Law priv | true => l1_law hP | false => l2_law hP
theorem parA (priv) : Params (objA P Hs priv Term symOps) = Params (core symOps P Hs fun _ => 0) := rfl
end
variable (s : Sw) (mde : Mode) (priv : Bool)
abbrev objs : List Design := [objA s.par (S1 s) priv, objA s.par (Sb s).ended priv, objB s.par (S1 s) priv, @objB s.par (Sb s).ended endOrd priv]
theorem obj_disk : ∀ D ∈ objs s priv, HasDisk D := fun D m => hasDisk_of <| by
  refine all_eq_true.1 ?_ D m
  clear m; obtain ⟨_ | _, _ | _, _ | _, _ | _⟩ := s <;> cases priv <;> kernel_rfl
theorem obj_laws (W) [DecidableEq W] (o) : ∀ D ∈ objs s priv, Wire (D W o) ∧ PostLaw (D W o) := by
  have a := node_laws (P := s.par) (Hs := S1 s) (em := true) (cap := none) W o Nd.wire
  have b := node_laws (P := s.par) (Hs := (Sb s).ended) (em := true) (cap := none) W o Nd.wire_end
  have c := one_laws s W o
  simp only [cons_append, nil_append, forall_mem_cons] at a b c ⊢
  cases priv
  · exact ⟨⟨a.2.1.1, a.2.1.2.1⟩, ⟨b.2.1.1, b.2.1.2.1⟩, c.2.1, c.2.2.2.1, nofun⟩
  · exact ⟨⟨a.1.1, a.1.2.1⟩, ⟨b.1.1, b.1.2.1⟩, c.1, c.2.2.1, nofun⟩
/-- objB: 28 games MET (private disk: 27; refee while no disk is stolen) -/
theorem met_B (g) (h : g ∉ [Game.delegAll, .order]) (f : g = .refee → priv = false) : Met (objB s.par (S1 s) priv) mde g ∧ Met (@objB s.par (Sb s).ended endOrd priv) mde g :=
  have k : Met (dkL s.par (S1 s) priv).design mde g ∧ Met (@dkL s.par (Sb s).ended endOrd priv).design mde g := by
    cases priv; exact one s mde g h; exact (one_private s mde).1 g (by revert h f; cases g <;> decide)
  ⟨StrictDevice.met (devL_law s.ok.ok (dkL_law s.ok.ok priv)) (obj_disk s priv _ (.tail _ (.tail _ (.head _)))) k.1,
   letI := endOrd; StrictDevice.met (devL_law s.ok.ok (dkL_law s.ok.ok priv)) (obj_disk s priv _ (.tail _ (.tail _ (.tail _ (.head _))))) k.2⟩
theorem feeQuad : MeetsOn priv (dkN s.par (Sb s).ended priv).design mde .refee :=
  meets_on _ (dkN_law s.ok.ok priv) (fun _ _ _ => cover_N true none) (fun _ _ _ t => Variants.PrivateDiskNode.dutyN knows_sym (hQuad_pub ..).ended (virtPub_empty s.ok.vt) s.ok.ok
    (Nd.duties_end (s.quadOk false _) t).choose.toSound) (Nd.games_end (s.quadOk false _) mde _ (by decide) fun _ => .inr rfl)
theorem refee_on : ∀ D ∈ objs s priv, MeetsOn priv D mde .refee := by
  simp only [forall_mem_cons]
  exact ⟨StrictDevice.on (devN_law s.ok.ok (dkN_law s.ok.ok priv)) ((node_games s.ok.ok s.ok.toLive s.ok.lag _ (dkN_law s.ok.ok priv)).2.1 (.inr rfl)),
    StrictDevice.on (devN_law s.ok.ok (dkN_law s.ok.ok priv)) (feeQuad s mde priv), StrictDevice.on (devL_law s.ok.ok (dkL_law s.ok.ok priv)) (onGap s mde _ (dkL_law s.ok.ok priv) _ (by decide)),
    letI := endOrd; StrictDevice.on (devL_law s.ok.ok (dkL_law s.ok.ok priv)) (onQuad s mde _ (dkL_law s.ok.ok priv) _ (by decide)), nofun⟩
/-- objA: 25 games MET (private disk: 24); sync by the read box holds on S1 -/
theorem met_A (g) (h : g ∉ [Game.delegAll, .order, .syncList, .agg]) (f : g = .refee → priv = false) :
    Meets (objA s.par (S1 s) priv) mde g ∧ (g ≠ .sync → Met (objA s.par (S1 s) priv) mde g ∧ Met (objA s.par (Sb s).ended priv) mde g) := by
  have r := refee_on s mde priv; have d := obj_disk s priv; have L := fun H => dkN_law (Hs := H) s.ok.ok priv
  have k : Meets (objA s.par (S1 s) priv) mde g ∧ (g ≠ .sync → Meets (objA s.par (Sb s).ended priv) mde g) := by
    by_cases u : g = .refee
    · subst u; cases f rfl; exact ⟨(r _ (.head _)).all.meets, fun _ => (r _ (.tail _ (.head _))).all.meets⟩
    · exact ⟨StrictDevice.meets (devN_law s.ok.ok (L _)) ((node_games s.ok.ok s.ok.toLive s.ok.lag _ (L _)).1 g (by revert h u; cases g <;> decide)).meets,
        fun v => StrictDevice.meets (devN_law s.ok.ok (L _)) ((ended s true none mde g (by revert h u v; cases g <;> decide)).1 _ (L _) (by rintro rfl; exact h (by decide)))⟩
  exact ⟨k.1, fun v => ⟨met_of ((parA priv).trans (BuiltSlotGames.params.symm.trans (ServiceSetupsGrid.params s _ (.head _)))) k.1 (d _ (.head _)) (absurd · v),
    met_of ((parA priv).trans ((@BuiltSlotGames.params _ _ _ _ _ _ endOrd).symm.trans (ServiceSetupsGrid.params s _ (.tail _ (.head _))))) (k.2 v) (d _ (.tail _ (.head _))) (absurd · v)⟩⟩
/-- class I in the form of MeetsAll, on S1 -/
theorem obj_any (g : Game) (h : g.classI = true) :
    (MeetsAll (objA s.par (S1 s) priv) mde g 0 (2 ^ 256) 1 fun W _ o E ms => (Nd.calls s.par s.two true s.rows none g W o E ((ms.map StrictDevice.reM).map reM)).map fun a => .h a.1 a.2) ∧
    MeetsAll (objB s.par (S1 s) priv) mde g 0 (2 ^ 256) 1 fun W _ o E ms => (BuiltSlotGames.calls s.par s.two true s.rows g W o E ((ms.map StrictDevice.reM).map reM)).map fun a => .h a.1 a.2 :=
  ⟨StrictDevice.any_hash (devN_law s.ok.ok (dkN_law s.ok.ok priv)) (node_any s true none mde _ (dkN_law s.ok.ok priv) g h),
   StrictDevice.any_hash (devL_law s.ok.ok (dkL_law s.ok.ok priv)) (one_any s mde _ (dkL_law s.ok.ok priv) g h)⟩
end LedgerRules.HostCore
#print axioms LedgerRules.HostCore.met_A
#print axioms LedgerRules.HostCore.met_B
#print axioms LedgerRules.HostCore.refee_on
#print axioms LedgerRules.HostCore.obj_any
#print axioms LedgerRules.HostCore.obj_laws
