import Rime.Mldsa87.Proof.KeyGeneration.NameTool
import Rime.Mldsa87.Statement.Identity
noncomputable section
namespace Rime.Mldsa87.Witness.Identity
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Identity (unformat scheme hedged GivesUp strip)
def Formats : Prop := ∀ ctx M : Bytes, ctx.length < 256 → unformat (format ctx M) = some (ctx, M)
abbrev opened : Scheme := ⟨Unit, Unit, Unit, fun _ => ((), ()), fun _ _ _ _ => some (), fun _ _ _ _ => true⟩
def Winnable : Prop := hedged opened ((strip opened ()).run fun _ => pure (some (([], []), ()))) = 1
def Meets : Prop := GivesUp opened 0 ∧
  ∀ y c m rnd s, opened.sign (opened.gen y).2 c m rnd = some s → opened.verify (opened.gen y).1 c m s
abbrev leaky : Scheme :=
  ⟨Key, Key, Option Key, fun x => (x, x), fun k _ _ rnd => some (if rnd = 0 then some k else none), fun vk _ _ s => decide (s = some vk)⟩
def namer : Forger leaky := fun _ => (fun s => s.map fun k => (([], [1]), k)) <$> call (([], [0]), 0)
/-- One forger, namer, wins surely with named rnd and with chance at most 2^-256 once the signer draws rnd. The scheme is not
secure: by its definition the public key verifies on each message, and Rime/Witness/IdentityBlindStatement.lean forges with it. -/
def Control : Prop := GivesUp leaky 0 ∧ (∀ vk, Keygen.Asks (·.1.1.length < 256) (namer vk) ∧
    Leaves (∀ y ∈ ·, y.1.1.length < 256) (namer vk) ∧ Law.Calls (fun _ => true) (namer vk) 1) ∧
  euf leaky namer = 1 ∧ hedged leaky ((strip leaky none).run namer) ≤ 1 / 2 ^ 256
def Named : Prop := ∀ (G : Setting) (T : Signer G) j gid (f : Forgery G), ¬ Identity.Hedged (T := T) fun _ => (fun _ => f) <$> call (Call.away j (.ack gid 0))
def Claims : Prop := Formats ∧ Winnable ∧ Meets ∧ Control ∧ Named
end Rime.Mldsa87.Witness.Identity
