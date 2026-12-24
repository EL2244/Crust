import Common.Threshold
/-! # One command to reshare, then an output

The adversary by which each design shows that the loss by a command holds on its game as it stands and is gone on the
stricter win. -/
namespace Common.Threshold.Refused
/-- Sends one command to reshare to machine i in run 0, and returns a. -/
def spoil {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO} (i : τ.Id) (h : Holding τ) (new : Committee τ)
    (aux : τ.Aux) (a : α) : Adversary S α := fun _ => .ask (.step i 0 (.inl (.reshare h new aux))) fun _ => .ret a
end Common.Threshold.Refused
