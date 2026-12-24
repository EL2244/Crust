import NistP.Arith.Spec
import NistP.Arith.SlpEquivSound
import Isa.Contract
import Mathlib.Data.ZMod.Basic
/-!
# From word-level specifications to residues, and to the machine
-/
namespace NistP.Arith
open Isa Isa.Core Isa.X86

/-- The elements of a side as residues modulo `m`. -/
def Side.res (s : Side) (m : Nat) (x : List W) : List (ZMod m) := (s.vals x).map Int.cast

theorem Side.length_res (s : Side) (m : Nat) (x : List W) : (s.res m x).length = s.elems.length := by
  simp [Side.res, Side.vals]

theorem Congr.cast {m : Nat} {a b : List Int} (h : Congr m a b) :
    a.map (Int.cast : Int → ZMod m) = b.map Int.cast := by
  apply List.ext_getElem
  · simp [h.1]
  · intro i h1 h2
    have h1' : i < a.length := by simpa using h1
    have h2' : i < b.length := by simpa using h2
    have := h.2 i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1', List.getElem?_eq_getElem h2',
      Option.getD_some] at this
    simp only [List.getElem_map]
    exact ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 this).symm

theorem Congr.eq {a b : List Int} (h : Congr 0 a b) : a = b := by
  have := h.cast
  rw [show (Int.cast : Int → ZMod 0) = id from rfl] at this
  exact (List.map_id a).symm.trans (this.trans (List.map_id b))

/-- `f` maps words in the ranges of `i` to words in the ranges of `o`, and acts as `g` on residues. -/
def Refines (m : Nat) (i o : Side) (f : List W → List W) (P : List W → Prop)
    (g : List (ZMod m) → List (ZMod m)) : Prop :=
  ∀ x, i.InRange x → P x ∧ o.InRange (f x) ∧ o.res m (f x) = g (i.res m x)

theorem Spec.Holds.refines {s : Spec} {f P} (h : s.Holds f P) : Refines s.m s.inp s.out f P s.prog.eval := by
  intro x hx
  obtain ⟨h1, h2, h3⟩ := h x hx
  refine ⟨h1, h2, ?_⟩
  rw [Side.res, h3.cast]
  exact (SlpHom.ofRingHom (Int.castRingHom (ZMod s.m))).slp _ _

/-- STATUS: a word function that meets its arithmetic specification, whose program passes `slpEquiv` against a
chain of formulas, computes that chain on residues. -/
theorem Spec.Holds.refines_chain {s : Spec} {f P} (h : s.Holds f P) {t : Chain} {hs}
    (hc : slpEquiv s.m s.prog t hs = true) (hn : s.inp.elems.length = s.prog.nIn) :
    Refines s.m s.inp s.out f P t.eval := by
  intro x hx
  obtain ⟨h1, h2, h3⟩ := h.refines x hx
  exact ⟨h1, h2, h3.trans (slpEquiv_sound hc (ZMod.natCast_self _) _ ((Side.length_res ..).trans hn))⟩

theorem Spec.Holds.refines_slp {s : Spec} {f P} (h : s.Holds f P) {t : Slp} {hs}
    (hc : slpEquiv s.m s.prog t.chain hs = true) (hn : s.inp.elems.length = s.prog.nIn)
    (ht : s.inp.elems.length = t.nIn) : Refines s.m s.inp s.out f P t.eval := by
  intro x hx
  obtain ⟨h1, h2, h3⟩ := h.refines_chain hc hn x hx
  exact ⟨h1, h2, h3.trans (Slp.chain_eval _ _ ((Side.length_res ..).trans ht))⟩

theorem _root_.Isa.Valid.strengthen {env p c f} {P Q : List W → Prop} (h : Valid env p c f P)
    (hq : ∀ x, Q x → P x) : Valid env p c f Q := by
  obtain ⟨T, h⟩ := h
  exact ⟨T, fun β x s u hl hp hx => h β x s u hl hp (hq x hx)⟩

/-- The code meets the contract `c` for inputs in the ranges of `i`; its outputs lie in the ranges of `o` and
are, as residues modulo `m`, the function `g` of the inputs. -/
def Computes (env : Env) (p : Program) (c : Contract) (m : Nat) (i o : Side)
    (g : List (ZMod m) → List (ZMod m)) : Prop :=
  ∃ f, Valid env p c f i.InRange ∧ ∀ x, i.InRange x → o.InRange (f x) ∧ o.res m (f x) = g (i.res m x)

theorem Computes.of {env p c f P m i o g} (hv : Valid env p c f P) (hr : Refines m i o f P g) :
    Computes env p c m i o g :=
  ⟨f, hv.strengthen fun x hx => (hr x hx).1, fun x hx => (hr x hx).2⟩

/-- The routine at the label `name` meets the contract `c` (termination, memory safety, constant time) for all inputs;
for inputs in the ranges of `i` its outputs lie in the ranges of `o` and are, modulo `m`, the function `g` of the inputs. -/
def Routine (env : Env) (p : Program) (name : String) (c : Contract) (m : Nat) (i o : Side)
    (g : List (ZMod m) → List (ZMod m)) : Prop :=
  p.labels.lookup name = some c.entry ∧ ∃ f, Valid env p c f (fun _ => True) ∧
    ∀ x, i.InRange x → o.InRange (f x) ∧ o.res m (f x) = g (i.res m x)

theorem Routine.of {env p name c f P m i o g} (hn : p.labels.lookup name = some c.entry) (hv : Valid env p c f P)
    (hP : ∀ x, P x) (hr : Refines m i o f P g) : Routine env p name c m i o g :=
  ⟨hn, f, hv.strengthen fun x _ => hP x, fun x hx => (hr x hx).2⟩

end NistP.Arith
