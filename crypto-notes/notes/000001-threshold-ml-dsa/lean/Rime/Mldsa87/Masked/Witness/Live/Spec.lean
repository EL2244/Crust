import Rime.Mldsa87.Masked.Proof.SumsSpec
import Rime.Mldsa87.Model.Rows
import Rime.Witness.Live.Spec
/-! # The masked form at ML-DSA-87: runs of the inner games that can happen

A play is a list of calls with their replies, and a game plays it if the calls, sent in order, can get these replies.
The primitives may be toys, but the identity scheme must refuse a signature on another message. The proofs take the
rows 2 of 2 and 2 of 3 with Gaussian pieces, zero pieces and nonces, and tables of the hash with many collisions. So
the runs show that the steps can pass, and no more. They end at an answered attempt and do not reach Combine. The
claims do not tie the signers of a session to the recovery data of Keyed, and set no order on their requests. -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Live
open Classical Finset Function Shared.Games Common
open Rime.Live (Play Plays sizes)
variable {G : Setting} {T : Signer G}
/-- The world has l corrupt parties, fewer than t, the party h is honest, and a signature fits one context and message. -/
def Fair {n : ℕ} (W : World n) (t l : ℕ) : Prop := #W.C = l ∧ l < t ∧ W.h ∉ W.C ∧ Live.Scheme.Binds W.identity
/-- The KEM decapsulates each of its own ciphertexts. It is no premise of a bound, and ML-KEM-1024 need not meet it. The
claims on honest runs and on T corrupt parties take it as a premise, so they leave out a KEM that can fail. -/
def Sound {n : ℕ} (W : World n) : Prop := ∀ d m, W.kem.dec (W.kem.gen d).2 (W.kem.enc (W.kem.gen d).1 m).1 = (W.kem.enc (W.kem.gen d).1 m).2
/-- The parties of the runs that were started, in order. -/
def started (l : Play (Call.Reply (T := T))) : List (Party G) :=
  l.filterMap fun c => match c with | ⟨.start i, some _⟩ => some i | _ => none
/-- The parties of the processes that Recover made, in order. -/
def recovered (l : Play (Call.Reply (T := T))) : List (Party G) :=
  l.filterMap fun c => match c with | ⟨.recover i _, (true, _)⟩ => some i | _ => none
/-- One set of recovery data holds the certification that a run of each honest party sent, and each honest party recovers
from it. -/
def Keyed (l : Play (Call.Reply (T := T))) : Prop := ∃ r : RecoveryData G, ∀ i, Honest i →
  (∃ m rp, (started l)[m]? = some i ∧ ⟨.step m rp, some (.certification r.view r.publicValues (r.certifications i))⟩ ∈ l) ∧ ⟨.recover i r, (true, [])⟩ ∈ l
/-- Each honest signer takes Commit, Reveal and Sign on one session, and all answer one attempt. -/
def SessionMasked {ρ : Row} {W : World ρ.n} (l : Play (Call.Reply (T := Masked.signer ρ W))) : Prop :=
  ∃ S : SignerSet (Masked.setting ρ W), ∃ cms sealed ctx M m, ∀ j ∈ S.1, Honest j → ∃ s k u salt sd o,
    (recovered l)[s]? = some j ∧ (∃ r, ⟨.request s k (.commit u salt), some r⟩ ∈ l) ∧
    (∃ r, ⟨.request s k (.reveal u S cms sealed ctx M), some r⟩ ∈ l) ∧ ⟨.request s k (.sign u sd), some o⟩ ∈ l ∧ (o m).isSome
/-- A run from the first start to Sign, in the inner game, at some row of each size. -/
def WholeMasked : Prop := ∀ z ∈ sizes, ∃ ρ ∈ rows, ρ.t = z.1 ∧ ρ.n = z.2.1 ∧ ∃ W, Fair W ρ.t z.2.2 ∧ Sound W ∧ ∀ c,
  ∃ l, Plays (game (Masked.signer ρ W) c) l ∧ Keyed l ∧ SessionMasked l
/-- The same sessions in the game after key generation. -/
def DealtMasked : Prop := ∀ z ∈ sizes, ∃ ρ ∈ rows, ρ.t = z.1 ∧ ρ.n = z.2.1 ∧ ∃ W, Fair W ρ.t z.2.2 ∧ ∃ C', W.C ⊆ C'.1 ∧ ∀ c,
  ∃ l, Plays (dealtGame (Masked.signer ρ W) c C') l ∧ ∃ S : SignerSet (Masked.setting ρ W), ∃ cms sealed ctx M m, ∀ j ∈ S.1, Honest j →
    ∃ k f u salt sd o n, (∃ r n, ⟨.request j k f (.commit u salt), (some r, n)⟩ ∈ l) ∧
      (∃ r n, ⟨.request j k f (.reveal u S cms sealed ctx M), (some r, n)⟩ ∈ l) ∧
      ⟨.request j k f (.sign u sd), (some o, n)⟩ ∈ l ∧ (o m).isSome
/-- The box of attempts shows a sum of responses. -/
def Boxes : Prop := ∀ z ∈ sizes, ∃ ρ ∈ rows, ρ.t = z.1 ∧ ρ.n = z.2.1 ∧ ∃ W, Fair W ρ.t z.2.2 ∧ ∃ C', W.C ⊆ C'.1 ∧ ∀ weak,
  ∃ l, Plays (triesMasked ρ W C' weak) l ∧ ∃ m i c o k, ⟨.sign m i c, some o⟩ ∈ l ∧ (o k).2.2.isSome
/-- Each win can be reached in each game, by luck on the oracles. -/
def Wins : Prop := ∀ z ∈ sizes, ∃ ρ ∈ rows, ρ.t = z.1 ∧ ρ.n = z.2.1 ∧ ∃ W, Fair W ρ.t z.2.2 ∧ ∃ C', W.C ⊆ C'.1 ∧
  (∀ c, (∃ A, 0 < (game (Masked.signer ρ W) c).chance A) ∧ ∃ B, 0 < (dealtGame (Masked.signer ρ W) c C').chance B) ∧
  ∀ weak, ∃ B, 0 < (triesMasked ρ W C' weak).chance B
/-- The runs together. -/
def Claims : Prop := WholeMasked ∧ DealtMasked ∧ Boxes ∧ Wins
end Rime.Mldsa87.MaskedForm.Live
