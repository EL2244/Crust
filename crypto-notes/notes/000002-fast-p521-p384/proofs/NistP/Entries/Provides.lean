import Mathlib.Data.Nat.ModEq
import Isa.AbiExtract
import NistP.Machine.Compiled
import NistP.Word.NormSound
/-!
# Routines that an entry calls by contract
-/
namespace NistP.Entries
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word

def input (n : Nat) : Isa.Arg := ⟨n, false⟩
def output (n : Nat) : Isa.Arg := ⟨n, true⟩

/-- An entry: outputs may overlap inputs, registers and stack are cleared, nothing is asked of MXCSR;
it uses at most `stack` bytes below the return address, and reaches no code that is marked as being for public data. -/
def Public (env : Env) (p : Program) (name : String) (args : List Isa.Arg) (stack : Nat)
    (spec : List (List Byte) → W → List (List Byte) → Prop) : Prop :=
  ∃ entry, Exported env p name { entry, args, stack, «alias» := true, clears := true } spec ∧
    p.forSecrets entry = true

/-- A function of a lower layer: buffers don't overlap, nothing is cleared, MXCSR has to be `mx` if that is given;
with `status` the last result is `rax`. -/
def Routine (p : Program) (name : String) (args : List Isa.Arg) (stack : Nat) (mx : Option W) (status : Bool)
    (Q : (List W → List W) → Prop) : Prop :=
  ∃ entry kept, Layer p name { entry, args, stack, «alias» := false, clears := false, mx, kept } status Q ∧
    p.forSecrets entry = true

/-- The program that a theorem on a routine speaks of. -/
abbrev programOf {p name g st Q} (_ : Layer p name g st Q) : Program := p

/-- The program meets the contract of `u` for some function with the property `Q`. -/
def Provides (p : Program) (u : Use) (Q : (List W → List W) → Prop) : Prop :=
  ∃ f, Q f ∧ ∀ env, Loaded env p → ∀ F : Calls, F.fn u.f = f → u.Valid env p F

theorem Provides.mono {p u} {Q Q' : (List W → List W) → Prop} (h : Provides p u Q) (hq : ∀ f, Q f → Q' f) :
    Provides p u Q' := let ⟨f, a, b⟩ := h; ⟨f, hq f a, b⟩

theorem Provides.of_layer {p P name g status Q} {L : Reloc} {u : Use} (h : Layer p name g status Q)
    (hc : (L.ok p P && (g.onWords && decide (u.c = L.contract (g.contract p.data.length status)) &&
      u.nArg == (g.places p.data.length false).length)) = true) : Provides P u Q := by
  rw [Bool.and_eq_true] at hc
  obtain ⟨f, hq, h⟩ := h.use hc.1 hc.2
  exact ⟨f, hq, fun env hl F e => h env hl F u.f u.nOut e⟩

def noCalls : Calls := ⟨fun _ _ => [], fun _ _ => True⟩

/-- A function without calls and assumptions as function number `i`. -/
theorem impl_leaf {F : Calls} {i : Nat} {f : Fn} (e : F.fn i = f.eval noCalls)
    (h : (callsBelow 0 f.body && noAssert f.body) = true) : Impl F i f := by
  rw [Bool.and_eq_true] at h
  exact ⟨fun x => by rw [e]; exact (eval_congr h.1 (fun _ c => absurd c (Nat.not_lt_zero _)) x).1,
    fun x _ => pre_of_noAssert h.2 h.1 (fun _ c => absurd c (Nat.not_lt_zero _)) x⟩

theorem of_same (Q : (List W → List W) → Prop) {f g : Fn} (h : sameFn .nil 0 f g = true) (q : Q (g.eval noCalls)) :
    Q (f.eval noCalls) := by
  rwa [show f.eval noCalls = g.eval noCalls from funext (sameFn_sound (Inlines.nil _) h)]

theorem pre_of_all {F : Calls} {f : Fn} (t : ∀ i x, F.pre i x) (h : noAssert f.body = true) (x : List W) : f.Pre F x :=
  fun s hs => by
    cases s with
    | app g a m => exact t _ _
    | assert a => simpa using List.all_eq_true.1 h _ hs
    | _ => trivial

theorem wordSpec_true {F : Calls} {w : Wiring} {f1 f2 : Fn} (t : ∀ i x, F.pre i x)
    (h : (noAssert f1.body && noAssert f2.body) = true) :
    WordSpec w (f1.eval F) (f2.eval F) (f1.Pre F) (f2.Pre F) fun _ _ _ => True := by
  rw [Bool.and_eq_true] at h
  exact fun x => ⟨pre_of_all t h.1 x, fun y _ => ⟨pre_of_all t h.2 y, fun _ _ => trivial⟩⟩

open Lean Elab Command Meta in
/-- `provides T := h for prog, N.A.use` defines `T : Provides prog N.A.use Q` from `h : Layer small .. Q`. -/
elab "provides " t:ident " := " h:ident " for " prog:ident ", " u:ident : command => do
  let L ← liftTermElabM do
    let ty ← inferType (← mkConstWithFreshMVarLevels (← realizeGlobalConstNoOverload h))
    let some small := ty.getAppArgs[0]?.bind (·.constName?) | throwError "not a Layer"
    ofExcept (findReloc (← evalProgram small) (← evalProgram (← realizeGlobalConstNoOverload prog)))
  let rel := (← getCurrNamespace) ++ t.getId ++ `reloc
  liftCoreM (Isa.Core.addDef rel (mkConst ``Reloc) (toExpr L))
  elabCommand (← `(command| def $t:ident := Provides.of_layer (P := $prog) (u := $u)
    (L := $(mkIdent (`_root_ ++ rel))) $h (by cert_decide)))

end NistP.Entries
