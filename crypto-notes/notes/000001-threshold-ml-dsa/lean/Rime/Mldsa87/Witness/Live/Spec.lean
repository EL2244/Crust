import Rime.Mldsa87.Proof.BoxCall
import Rime.Mldsa87.Proof.Figures.NumSpec
import Rime.Witness.Live.Spec
/-! # The stamped form: live runs, and runs that win

A game plays a list of calls with their replies if the calls, sent in order, get these replies with a chance above 0.
The runs stand at 2 of 3 and 2 of 2 alone, with toy primitives, on tables that may collide. In the proofs the pieces,
the nonces and the masks are 0. The runs show that the steps can pass, and no more. A run ends at Sign: no run
combines responses into a signature, and the wins come by luck on the oracles. -/
noncomputable section
namespace Rime.Mldsa87.Live
open Classical Finset Function Shared.Games Common Rime.Mldsa87.Stamped
open Rime.Live (Play Plays sizes)
variable {G : Setting} {T : Signer G}
/-- The world has l corrupt parties, fewer than t, h is honest, and an identity signature fits one context and message. -/
def Fair {n : ℕ} (W : World n) (t l : ℕ) : Prop := #W.C = l ∧ l < t ∧ W.h ∉ W.C ∧ Live.Scheme.Binds W.identity
/-- The KEM decapsulates its own ciphertexts. -/
def Sound {n : ℕ} (W : World n) : Prop := ∀ d m, W.kem.dec (W.kem.gen d).2 (W.kem.enc (W.kem.gen d).1 m).1 = (W.kem.enc (W.kem.gen d).1 m).2
/-- The parties of the runs that the play started, by number. -/
def started (l : Play (Call.Reply (T := T))) : List (Party G) :=
  l.filterMap fun c => match c with | ⟨.start i, some _⟩ => some i | _ => none
/-- The parties of the signers that Recover made, by number. -/
def recovered (l : Play (Call.Reply (T := T))) : List (Party G) :=
  l.filterMap fun c => match c with | ⟨.recover i _, (true, _)⟩ => some i | _ => none
/-- One set of recovery data holds the certification that each honest party's own run sent, and each honest party recovers
from it. -/
def Keyed (l : Play (Call.Reply (T := T))) : Prop := ∃ r : RecoveryData G, ∀ i, Honest i →
  (∃ m rp, (started l)[m]? = some i ∧ ⟨.step m rp, some (.certification r.view r.publicValues (r.certifications i))⟩ ∈ l) ∧ ⟨.recover i r, (true, [])⟩ ∈ l
/-- A claim at 2 of 3 with one corrupt party and at 2 of 2 with one or none, on the row of that size, in some world that
meets Fair and Sound. -/
def Each (P : (ρ : Row) → World ρ.n → Prop) : Prop := ∀ z ∈ sizes, ∃ e ∈ Num.table, e.row.t = z.1 ∧ e.row.n = z.2.1 ∧
  ∃ W, Fair W e.row.t z.2.2 ∧ Sound W ∧ P e.row W
/-- Each honest signer of one set commits, binds one batch and signs one message, and all flag one attempt. -/
def Session {ρ : Row} {W : World ρ.n} (l : Play (Call.Reply (T := signer ρ W))) : Prop :=
  ∃ S : SignerSet (setting ρ W), ∃ cms total sd ctr ctx M m, ∀ j ∈ S.1, Honest j → ∃ s k u salt o,
    (recovered l)[s]? = some j ∧ (∃ r, ⟨.request s k (.commit u salt S), some r⟩ ∈ l) ∧
    ⟨.request s k (.bind u cms total), some (sd j)⟩ ∈ l ∧ ⟨.request s k (.sign u sd ctr ctx M), some o⟩ ∈ l ∧ (o m).isSome
/-- A run from the start of key generation to Sign, in both games. -/
def Whole : Prop := Each fun ρ W => ∃ l, Plays (four ρ W) l ∧ Plays (zero ρ W) l ∧ Keyed l ∧ Session l
/-- The same session in the game after key generation. -/
def After : Prop := Each fun ρ W => ∃ C', W.C ⊆ C'.1 ∧ ∃ l, Plays (dealtGame (signer ρ W) .released C') l ∧
  ∃ S : SignerSet (setting ρ W), ∃ cms total sd ctr ctx M m, ∀ j ∈ S.1, Honest j → ∃ k f u salt o n,
    (∃ r n, ⟨.request j k f (.commit u salt S), (some r, n)⟩ ∈ l) ∧ ⟨.request j k f (.bind u cms total), (some (sd j), [])⟩ ∈ l ∧
    ⟨.request j k f (.sign u sd ctr ctx M), (some o, n)⟩ ∈ l ∧ (o m).isSome
/-- A Sign aborts on its coin: it sets no flag and leaves no record. -/
def Aborts : Prop := Each fun ρ W => ∃ C', W.C ⊆ C'.1 ∧ ∃ l, Plays (dealtGame (signer ρ W) .released C') l ∧
  ∃ j k f u sd ctr ctx M, ⟨.request j k f (.sign u sd ctr ctx M), (some fun _ => none, [])⟩ ∈ l
/-- The box releases a sum. -/
def Releases : Prop := Each fun ρ W => ∃ C', W.C ⊆ C'.1 ∧ ∃ l, Plays (box ρ W C') l ∧
  ∃ n tk mu o k, ⟨.ask n tk mu, some (some o)⟩ ∈ l ∧ (o k).2.isSome
/-- Some program wins each of these games with a chance above 0: zero, the inner game and the game after key generation
under each of the three wins, and the box. -/
def Wins : Prop := Each fun ρ W => (∃ A, 0 < (zero ρ W).chance A) ∧ (∀ c, ∃ A, 0 < (game (signer ρ W) c).chance A) ∧
  ∃ C', W.C ⊆ C'.1 ∧ (∀ c, ∃ B, 0 < (dealtGame (signer ρ W) c C').chance B) ∧ ∃ B, 0 < (box ρ W C').chance B
def Claims : Prop := Whole ∧ After ∧ Aborts ∧ Releases ∧ Wins
end Rime.Mldsa87.Live
