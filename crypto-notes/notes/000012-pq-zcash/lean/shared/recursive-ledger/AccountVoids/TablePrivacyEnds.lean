import HostLayer.PartlessNodeDevice
import LedgerRules.BuiltSlotStandard
import AccountVoids.Bisimulation
import AccountVoids.EndedSlot
/-! Privacy on the table's objects: device signD, a host disk (public or private), no ask (tabA, tabB), service (tabC). On the games' slot and on hQuad read with ends. -/
namespace LedgerRules.SharedClauses
open LedgerRules.ChainCircuits LedgerRules.HostCore LedgerRules.Criterion LedgerRules.PassiveSlot LedgerRules.SortingForm LedgerRules.Sort LedgerRules.Priv.TallyMatch LedgerRules.SettingsPrivacy LedgerRules.ChainCircuits.BuiltSettings
section
variable {D : Design} {a C ok ak} (X : HostCore.Fam D) {priv} (L : X.Law priv) (Y : StrictDevice.Fam X.design) (S : Y.Law) (q : ∀ W [DecidableEq W] o, type_of% (X W o).ask)
include L S
theorem like_obj (k : ak = true → ∀ o, q Term o = (X Term o).ask) : Like (fun W _ o => (⟨(Y W o).sg, (Y W o).sp, q W o⟩ : OtherDevice.Swap (X W o).core).core) D a C ok (own ak) :=
  Like.trans (D := X.design) (like_of fun lt _ _ => let ⟨_, s⟩ := (S Term (symOps lt)).2 _; ⟨bisS ⟨s.sg, s.ws, s.start, s.step, s.got, s.shut, s.join⟩ (k · _)⟩)
    (like_of fun lt _ _ => let ⟨_, l⟩ := L Term (symOps lt); ⟨bisD l⟩)
end
section
variable {P : Par} (hP : P.Ok) (Hs : Hist) (priv : Bool) (a : List Acct) (C : List Role) (ok : Ords)
include hP
theorem like_B [LedgerRules.ChainCircuits.Stream] : Like (objM P Hs priv) (DV P Hs true) a C ok (own false) :=
  like_obj (dkV P Hs priv) (dkV_law hP priv) (fun _ _ o => ⟨signD o P, StrictDevice.spoil o P⟩) (fun W _ o => ⟨rfl, fun _ => let ⟨_, L⟩ := dkV_law (Hs := Hs) hP priv W o
    ⟨_, StrictDevice.law_K (X := Vw.kind P Hs true W o) Variants.lvV hP L _ (StrictDevice.spoil_sign hP) StrictDevice.spoil_words fun _ _ h => ite_eq_left h⟩⟩) (fun W _ o => (dkB P Hs priv W o).ask) nofun
theorem like_A [LedgerRules.ChainCircuits.Stream] : Like (objN P Hs priv) (node P Hs true none) a C ok (own false) :=
  like_obj (dkN P Hs priv) (dkN_law hP priv) _ (devN_law hP (dkN_law hP priv)) (fun W _ o => (dkM P Hs priv W o).ask) nofun
theorem like_C [SvOrd] : Like (objB P Hs priv) (nodeS P Hs true) a C ok (own true) :=
  like_obj (dkL P Hs priv) (dkL_law hP priv) _ (devL_law hP (dkL_law hP priv)) (fun W _ o => (dkL P Hs priv W o).ask) fun _ _ => rfl
omit hP in
theorem like_end (ak) : Like (DV P Hs.ended true) (DV P Hs true) a C ends (own ak) ∧ Like (node P Hs.ended true none) (node P Hs true none) a C ends (own ak) :=
  ⟨like_of fun _ t e => ⟨bisE (coreV_end P Hs true t e)⟩, like_of fun _ t e => ⟨bisE (congrArg (prof _ · none) (coreV_end P Hs true t e))⟩⟩
end
variable [ChainCircuits.Stream] (s : Sw) (priv : Bool) (mde : Mode) (a : List Acct) (C : List Role)
/-- TRANSFER on the games' slot: every clause proved for V, N or the served core holds for tabB, tabA, tabC on the runs with no hostile press, no stolen disk and (tabA, tabB) no ask -/
theorem carry {B L} : (AllAt (V s) mde B L a C → AllAt (objM s.par (S1 s) priv) mde (on B (own false)) L a C) ∧ (LawAt (V s) mde B L a C → LawAt (objM s.par (S1 s) priv) mde (on B (own false)) L a C) ∧
    (AllAt (N s) mde B L a C → AllAt (objN s.par (S1 s) priv) mde (on B (own false)) L a C) ∧ (LawAt (N s) mde B L a C → LawAt (objN s.par (S1 s) priv) mde (on B (own false)) L a C) ∧
    (AllAt (nodeS s.par (S1 s) true) mde B L a C → AllAt (objB s.par (S1 s) priv) mde (on B (own true)) L a C) :=
  have b := like_B s.ok.ok (S1 s) priv a C fun _ => True; have n := like_A s.ok.ok (S1 s) priv a C fun _ => True
  ⟨all b, law b, all n, law n, all (like_C s.ok.ok ..)⟩
/-- the class of SettingsPrivacy.at_target.1 -/
abbrev inBase (g : CoreLeakView.Dial) (x : List Ev) := inPool g x && decl g s.decl x && (noAsk g C x && relFn g C s.decl x x && Priv.TallyMatch.closes 16 C s.decl x)
/-- on the games' slot: honest runs at leakK (tabB all coalitions, tabA the chain); when s.own = false, L0 for the chain and L0 with the anchor's block (tabB); the service (tabC) -/
theorem games_files : let g := dialOf s.par s.two s.rows; let b := objM s.par (S1 s) priv; let n := objN s.par (S1 s) priv
    (AllAt b mde (on (cut (inPool g)) (own false)) (leakK g) a C ∧ AllAt n mde (on (dim C (inPool g)) (own false)) (leakK g) a C) ∧
    (s.own = false → AllAt b mde (on (cut (inBase s C g)) (own false)) (leakBaseD s.decl) a C ∧ AllAt n mde (on (dim C (inBase s C g)) (own false)) (leakBaseD s.decl) a C ∧
      AllAt b mde (on (cut (inBlock g s.decl C)) (own false)) (leakBaseAnd .ancBlock s.decl) a C) ∧
    AllAt (objB s.par (S1 s) priv) mde (on (cut fun x => true && inPool g x && Lists.listed g C x) (own true)) (Lists.leakL g (UnseenMerges.ListView.epo s.par s.two s.rows)) a C :=
  ⟨⟨(carry ..).1 (honest ..).1, (carry ..).2.2.1 (honest ..).2.1⟩, fun ow => ⟨(carry ..).1 (at_target s mde a C ow).1.1, (carry ..).2.2.1 (at_target s mde a C ow).1.2,
    (carry ..).1 (block_ s mde a C ow).1⟩, (carry ..).2.2.2.2 (SettingsPrivacy.served ..)⟩
/-- the ends for tabB and tabA on a slot Hs, orders with ends -/
def EndsQuad (Hs : Hist) : Prop := let g := dialOf s.par s.two 16384; let Z B L := QuadSorting.All (objM s.par Hs priv) mde (on (cut B) (own false)) L a C ∧ QuadSorting.All (objN s.par Hs priv) mde (on (dim C B) (own false)) L a C
  Z (inPool g) (leakK g) ∧ (s.own = false → Z (inBase s C g) (leakBaseD s.decl) ∧ Z (inBlock g s.decl C) (leakBaseAnd .ancBlock s.decl))
theorem ends_of {Hs} (v : Like (DV s.par Hs true) (DV s.par (Sb s) true) a C ends (own false)) (n : Like (node s.par Hs true none) (node s.par (Sb s) true none) a C ends (own false)) :
    EndsQuad s priv mde a C Hs :=
  have b := (like_B s.ok.ok Hs priv ..).trans v; have n := (like_A s.ok.ok Hs priv ..).trans n; have h := built s mde a C fun _ => true
  ⟨⟨allQuad b h.2.2.1.2.1, allQuad n h.2.2.1.2.2⟩, fun ow => ⟨⟨allQuad b (h.2.2.2.2.2 ow).2.2.2.1, allQuad n (h.2.2.2.2.2 ow).2.2.2.2⟩,
    allQuad b (block_ s mde a C ow).2.2.1, allQuad n (block_ s mde a C ow).2.2.2⟩⟩
/-- the built slot read with ends, tag NOT split: tabB, tabA but for hQuad in the place of hQuads -/
theorem built_files : EndsQuad s priv mde a C (Sb s).ended := ends_of s priv mde a C (like_end ..).1 (like_end ..).2
end LedgerRules.SharedClauses
#print axioms LedgerRules.SharedClauses.carry
#print axioms LedgerRules.SharedClauses.games_files
#print axioms LedgerRules.SharedClauses.built_files
