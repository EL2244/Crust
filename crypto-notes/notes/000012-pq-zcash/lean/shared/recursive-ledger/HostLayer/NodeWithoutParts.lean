import HostLayer.NodeGamesDisk
/-! The node without parts (coreV) with hosts that keep a disk. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.HostCore
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Criterion List
abbrev DV (P : Par) (Hs : Hist) (em : Bool) : Design := fun _ _ o => coreV o P em Hs (fun _ => 0) (arch o P Hs)
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} (em : Bool)
def Cached.bare (X : Cached (coreS o P Hs (fun _ => 0) (arch o P Hs))) : Cached (DV P Hs em W o) := ⟨X.D, X.d0, X.doc, X.accept, X.part, X.prove, X.ask, X.absorb⟩
theorem valid_V {ch s} (v : Valid (DV P Hs em W o) ch s) : Valid (coreS o P Hs (fun _ => 0) (arch o P Hs)) ch s := by
  induction v with | nil => exact .nil | cons _ e i => exact .cons i (X.appV (low := fun _ => 0) (ar := arch o P Hs) e).2
theorem Cached.Law.onV {X : Cached (coreS o P Hs (fun _ => 0) (arch o P Hs))} {priv I} (L : X.Law priv I) : (X.bare em).Law priv I :=
  have u := @valid_V W _ o P Hs em
  ⟨L.unit, L.bare, L.inv0, fun b x i v => L.accept b x i (u v), fun b x i v => L.acceptAny b x i (u v), fun q co i v => L.part q co i (u v),
    fun p sg hs fee dp co i v => L.prove p sg hs fee dp co i (u v), fun x pol e co i v => L.ask x pol e co i (u v), fun fs i v => L.absorb fs i (u v)⟩
theorem cover_V : Cover (DV P Hs em W o) := fun p0 ps od pl j ks ch sg fee dp co y e1 => by
  have F := cover_K (o := o) (P := P) (Hs := Hs) (low := fun _ => 0) (ar := arch o P Hs) p0 ps od pl j ks ch sg fee dp co y e1
  obtain ⟨z, e2, rfl⟩ := Option.map_eq_some_iff.1 e1
  obtain ⟨_, _, e3⟩ := Option.bind_eq_some_iff.1 e2; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 ((proveWith_eq ..).symm.trans e3)
  exact ⟨F.1, fun f m => F.2 f (Eq.subst (motive := (f ∈ ·)) (if_pos (Variants.door_one _)) m)⟩
variable {em}
theorem dutyDV {E : Env W} {Q} (k : Knows o E Q) (pl : PubLaw o P Hs) (vp : VirtPub o P) (hP : P.Ok) (law : ChainCircuits.Sound o P Hs) : Duty (DV P Hs em W o) E Q :=
  X.dutyV (k.good.num _) (Variants.dutyS k pl vp hP law)
/-- stateless: any slot, words and hash, stolen disks too -/
theorem stateless_V {Y : Cached (DV P Hs em W o)} {priv I} (L : Y.Law priv I) {E : Env W} {ms w} (e : run E (World.start Y.core) ms = some w) {mde}
    {Q} (k : Knows o E Q) (pl : PubLaw o P Hs) (vp : VirtPub o P) (hP : P.Ok) (law : ChainCircuits.Sound o P Hs) : win mde E w .stateless = false :=
  let ⟨a, _, _, q⟩ := run_rch (X := []) L Ok.start rch_start e
  win_false fun _ _ n => no_stateless L (sim L) a (cover_V em) q.inv n (q.clean _ (dutyDV k pl vp hP law) fun p _ => k.atom.1 p) k.mem
end
def V1 (P Hs em) : Fam (DV P Hs em) := fun _ _ o => (s1 o P Hs).bare em
def V2 (P Hs em) : Fam (DV P Hs em) := fun _ _ o => (s2 o P Hs false).bare em
variable {P : Par} {Hs : Hist} {em : Bool}
theorem v1_law (ok : P.Ok) : (V1 P Hs em).Law true := fun _ _ _ => ⟨_, (lawG ok wideS keeps1 acc1_ok).onV em⟩
theorem v2_law (ok : P.Ok) : (V2 P Hs em).Law false := fun _ _ _ => ⟨_, (lawG ok wideS keeps2 (acc2_ok (tr := false) nofun)).onV em⟩
end LedgerRules.HostCore
#print axioms LedgerRules.HostCore.stateless_V
