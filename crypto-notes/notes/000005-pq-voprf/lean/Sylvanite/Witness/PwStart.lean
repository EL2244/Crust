import Sylvanite.Spec.Passwords.LiveWorks
/-! The start that the honest story needs can be met: an empty ledger and an empty quota table. -/
namespace Sylvanite.Witness.PwStart
open Pw

theorem empty : Start ⟨4, 21600000⟩ (⟨10, 360000⟩, ⟨30, 8640000⟩) (fun _ => (0, 0)) 6 (fun _ => 0) (fun _ => (0, 0)) 10 :=
  ⟨monotone_const, by constructor <;> decide, by constructor <;> decide, ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩

end Sylvanite.Witness.PwStart
