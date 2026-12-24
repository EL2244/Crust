import Params
/-! The sizes of the losses of the step to one oracle. -/
namespace MlDsa.Target.Level
/-- The losses are multiples of 2^-δ. At 2^64 queries, 2^10 keys and 2^64 calls they are at most 2^-lossBits, 2^-lossBitsQ and 2^-lossBitsD. -/
abbrev δ : Nat := 400
def lossBits : Nat := 317
def lossBitsQ : Nat := 231
def lossBitsD : Nat := 218
end MlDsa.Target.Level
