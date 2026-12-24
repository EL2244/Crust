import Sylvanite.Proof.Math.Passwords.HardenSyncBase
/-!
Lemmas for the two modes of the thief's game: `grant` and `settle` change only the tickets, and `closed` closes one
session of a functionality.
-/
open ENNReal
namespace Sylvanite.Pw.Harden.Sync
open Final Final.Uc Final.Model Sylvanite.Comp

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard : Stretch → Bytes → Bytes → Bytes} {Leak : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool} {π : Par} {α β γ δ : Type}

theorem grant_fn (f : Uc.Fn) (pre n i t r) : f.grant pre n i t r = { f with tickets := (f.grant pre n i t r).tickets } := by
  unfold Fn.grant; split_ifs <;> rfl
theorem settle_fn {f g : Uc.Fn} {pre v s r o is} (e : f.settle pre v s r o = some (is, g)) :
    g = { f with tickets := g.tickets } := by
  simp only [Fn.settle, Option.bind_eq_bind] at e
  split_ifs at e
  all_goals
    simp only [Option.bind_eq_some_iff] at e
    obtain ⟨ls, -, _, -, e⟩ := e
    split at e
    · split_ifs at e
      · cases e; rfl
      · obtain ⟨g, h, e⟩ := Option.bind_eq_some_iff.1 e
        cases e; exact spend_fn h
    · cases e; rfl
def closed (f : Uc.Fn) (j : ℕ) (s : Uc.Session) : Uc.Fn :=
  { f with sessions := f.sessions.set j (some { s with isOpen := false }) }

end Sylvanite.Pw.Harden.Sync
