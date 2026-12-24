import NistP.Machine.Strict.OrderSound
import NistP.Entries.Provides
/-! # `Strict` for the public functions -/
namespace Isa.Strict
open NistP
open Isa.Core X86

/-- The check for the function at a symbol under the convention of `Public`. -/
def checkPublic (p : Program) (name : String) (args : List Arg) (stack : Nat) (m fuel : Nat) : Bool :=
  match p.labels.lookup name with
  | some entry => check p { entry, args, stack, «alias» := true, clears := true } m fuel
  | none => false

theorem _root_.NistP.Entries.Public.strict {env : Env} {p : Program} {name : String} {args : List Arg} {stack : Nat}
    {spec : List (List Byte) → W → List (List Byte) → Prop} (h : Entries.Public env p name args stack spec) (hl : Loaded env p)
    (m fuel : Nat) (hc : checkPublic p name args stack m fuel = true) : PublicStrict env p name args stack spec := by
  obtain ⟨entry, ⟨hlk, hsv⟩, hfs⟩ := h
  refine ⟨entry, hlk, strict_of_check hl hsv (m := m) (fuel := fuel) ?_, hfs⟩
  unfold checkPublic at hc; rw [hlk] at hc; exact hc


/-- The order check for the function at a symbol under the convention of `Public`, with lfence as the fence. -/
def checkPublicOrder (p : Program) (name : String) (args : List Arg) (stack : Nat) (m fuel : Nat) (loads : Bool) : Bool :=
  match p.labels.lookup name with
  | some entry => checkOrder Isa.Core.Instr.isLfence p { entry, args, stack, «alias» := true, clears := true } m fuel loads
  | none => false

theorem _root_.NistP.Entries.Public.ordered {env : Env} {p : Program} {name : String} {args : List Arg} {stack : Nat}
    {spec : List (List Byte) → W → List (List Byte) → Prop} (h : Entries.Public env p name args stack spec) (hl : Loaded env p)
    (m fuel : Nat) (loads : Bool) (hc : checkPublicOrder p name args stack m fuel loads = true) :
    PublicOrdered env p name args stack spec loads := by
  obtain ⟨entry, ⟨hlk, hsv⟩, hfs⟩ := h
  refine ⟨entry, hlk, ordered_of_check hl hsv (m := m) (fuel := fuel) ?_, hfs⟩
  unfold checkPublicOrder at hc; rw [hlk] at hc; exact hc

/-- Strict, from the order check (which runs the same check). -/
theorem _root_.NistP.Entries.Public.strictOrd {env : Env} {p : Program} {name : String} {args : List Arg} {stack : Nat}
    {spec : List (List Byte) → W → List (List Byte) → Prop} (h : Entries.Public env p name args stack spec) (hl : Loaded env p)
    (m fuel : Nat) (loads : Bool) (hc : checkPublicOrder p name args stack m fuel loads = true) :
    PublicStrict env p name args stack spec := by
  refine h.strict hl m fuel ?_
  unfold checkPublicOrder at hc; unfold checkPublic
  split at hc
  · exact check_of_checkOrder hc
  · cases hc

end Isa.Strict
