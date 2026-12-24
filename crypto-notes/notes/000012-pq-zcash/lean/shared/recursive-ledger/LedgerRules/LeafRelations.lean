import LedgerRules.ByteBridge
import LedgerRules.FactHomomorphism
/-! The facts as relations; they are natural. -/
namespace CompiledCircuits
open LedgerRules.ChainCircuits
variable (P : Par) (Hs : Hist) (Au : Auth)
def live (l : Cks W N B) : Cks W N B := l.filter fun c => !P.off c.1
/-- inputs of shape s; checks, public word, (key, message) pairs -/
def relOf (t : Tr F) (s : F E E E) (cks : {W N B : Type} → Alg W N B → F W N B → Cks W N B) (out : {W N B : Type} → Alg W N B → F W N B → W)
    (port : {W N B : Type} → Alg W N B → F W N B → List (W × W)) : Rel Ck :=
  ⟨fun A v => live P (cks A (t.ofVars s v)), fun A v => out A (t.ofVars s v), fun A v => pairs (port A (t.ofVars s v))⟩
/-- the leaf (V and S on one witness), the two lanes -/
def leafR := relOf P .leaf (.blank P Hs Au) (fun A i => i.cks A P Hs Au) (fun A i => i.item A) fun A i => i.ports A P Au
def vR := relOf P .vin (.blank P Hs) (fun A i => V A P Hs i.1 i.2) (fun A i => itemV A i.1) fun _ _ => []
def sR := relOf P .sin (.blank P Au) (fun A i => S A P Au i.1 i.2) (fun A i => itemS A i.1) fun A i => SIn.ports A P Au i
/-- chaining values of the tags -/
def cvK (net : UInt64) (chid : W4) (t : Nat) : Leaf.Dg := if t = mid then Leaf.Z else encW (tagCv net chid t)
/-- a byte instance of the model's words whose tags with cv t != 0 are BLAKE3 -/
structure Inst where
  o : LedgerRules.Ops W4
  cv : Nat → Leaf.Dg
  real : RealOn o realC cv decW encW
  num : NumInj o
def instB (net : UInt64) (chid : W4) : Inst := ⟨opsB net chid, cvK net chid, (real net chid).on, fun _ _ => num_inj net chid⟩
theorem relOf_nat {t : Tr F} {s} {cks : {W N B : Type} → Alg W N B → F W N B → Cks W N B} {out : {W N B : Type} → Alg W N B → F W N B → W}
    {port : {W N B : Type} → Alg W N B → F W N B → List (W × W)} (h : ∀ {W N B W' N' B' : Type} {f : Fn W N B W' N' B'} {A A'}, Hom f A A' → ∀ i,
      cks A' (t.map f i) = mapC f (cks A i) ∧ f.w (out A i) = out A' (t.map f i) ∧ port A' (t.map f i) = (port A i).map (Prod.map f.w f.w)) : (relOf P t s @cks @out @port).Natural := by
  intro W N B W' N' B' f A A' k v
  have ⟨a, b, c⟩ := h k (t.ofVars s v)
  rw [t.map_ofVars] at a b c
  refine ⟨(congrArg (live P) a).trans List.filter_map, b.symm, (congrArg pairs c).trans ?_⟩
  simp only [relOf, pairs, List.flatMap_map, List.map_flatMap]; rfl
/-- the history slot and the virtual kind are natural -/
def HN : Prop := Hs.Nat ∧ P.vt.Nat
variable {Hs Au} (hH : HN P Hs) (hA : Au.Nat)
include hH hA
theorem leaf_nat : (leafR P Hs Au).Natural := relOf_nat P fun h i => ⟨Leaf_hom h P i hH.1 hA hH.2, i.item_hom h, i.ports_hom h P hA⟩
omit hA in
theorem v_nat : (vR P Hs).Natural := relOf_nat P fun h i => ⟨V_hom h P i.1 i.2 hH.1 hH.2, itemV_hom h i.1, rfl⟩
omit hH in
theorem s_nat : (sR P Au).Natural := relOf_nat P fun h i => ⟨S_hom h P hA i.1 i.2, itemS_hom h i.1, SIn.ports_hom h P hA i⟩
omit hH hA in
theorem live_ok [DecidableEq W] {l : Cks W UInt64 Bool} : (∀ c ∈ live P l, c.2.ok = true) ↔ P.ok l = true := by
  simp only [live, Par.ok, List.mem_filter, List.all_eq_true, and_imp]
  exact forall_congr' fun c => forall_congr' fun _ => by cases P.off c.1 <;> simp
end CompiledCircuits
