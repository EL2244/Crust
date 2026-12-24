import Sylvanite.Spec.Math.Tokens.Machine
/-! `Action.ends`: the actions with which a run of the machine ends. -/
namespace Sylvanite.Tok.Client
variable {N A W : Type}
def Action.ends : Action N A W → Bool | .header _ | .count _ | .fail _ => true | _ => false

end Sylvanite.Tok.Client
