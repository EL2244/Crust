import Rime.Estimates.Model.Rows
import Rime.Estimates.Proof.Sums
import Rime.Estimates.Repair.Model.Signing
import Rime.Estimates.Repair.Proof.Dealt
import Rime.Estimates.Witness.Live.Spec
/-! # Suites 7 and 11: runs of the games, and wins

A play is a list of calls with their replies. A game plays it if the calls, sent in order, get these replies with a
chance above 0. The runs here stand at 5 of 7, with four corrupt parties and with none, and at each row with stock
pieces with any number of corrupt parties below T. The proofs take tables of the oracles with many collisions, an
identity scheme that anyone can forge and an F that gives fixed strings, so they show that the steps can pass, and no
rate. All pieces are 0 in these runs, so the equal shares of Moved do not show that Restore puts each seed at its own
set. The runs end at a masked response. -/
open Rime.Estimates.Rest
noncomputable section
namespace Rime.Estimates.Repair.Live
open Classical Finset Function Shared.Games Common
variable {G : Setting}
export Rime.Estimates.Live (Play script Plays Ends Scheme.Binds Fair Sound sizes Hinted)
variable {T : Signer G}
/-- The parties of the runs that were started, by number. -/
def started (l : Play (Call.Reply (T := T))) : List (Party G) :=
  l.filterMap fun c => match c with | ⟨.start i, some _⟩ => some i | _ => none
/-- The parties of the signers that recover and reload made, by number. -/
def made (l : Play (Call.Reply (T := T))) : List (Party G) :=
  l.filterMap fun c => match c with
    | ⟨.recover i _, (true, _)⟩ => some i | ⟨.reload _ _ q _, (true, _)⟩ => some q | _ => none
/-- The recovery data r hold the certification that a run of each honest party sent, and each honest party recovers from
them. -/
def KeyedAt (l : Play (Call.Reply (T := T))) (r : RecoveryData G) : Prop := ∀ i, Honest i →
  (∃ m rp, (started l)[m]? = some i ∧ ⟨.step m rp, some (.certification r.view r.publicValues (r.certifications i))⟩ ∈ l) ∧ ⟨.recover i r, (true, [])⟩ ∈ l
/-- Some recovery data meet KeyedAt. -/
def Keyed (l : Play (Call.Reply (T := T))) : Prop := ∃ r, KeyedAt l r
/-- Each honest signer j of S takes Commit, Reveal, a Sign with the flag of attempt m set, and a Respond that gives the
response of attempt m, on one session, through the signer sig j. -/
def SessionOf {ρ : Row} {W : World ρ.n} (l : Play (Call.Reply (T := Masked.signer ρ W))) (S : SignerSet (Masked.setting ρ W))
    (sig : Fin ρ.n → ℕ) : Prop :=
  ∃ sw : Fin ρ.n → Masked.Wraps ρ, ∃ cms sd ctx M m, ∀ j ∈ S.1, Honest j → ∃ k u salt f want z,
    (made l)[sig j]? = some j ∧ (∃ u', ⟨.request (sig j) k (.commit u salt), some (cms j, sw j, u')⟩ ∈ l) ∧
    ⟨.request (sig j) k (.reveal u S cms (∑ i ∈ S.1, sw i) ctx M), some (sd j)⟩ ∈ l ∧
    ⟨.request (sig j) k (.sign u sd), some f⟩ ∈ l ∧ f m = true ∧ ⟨.request (sig j) k (.answer u want), some z⟩ ∈ l ∧ (z m).isSome
/-- Some session meets SessionOf. -/
def Session {ρ : Row} {W : World ρ.n} (l : Play (Call.Reply (T := Masked.signer ρ W))) : Prop := ∃ S sig, SessionOf l S sig
/-- The messages come from t different parties other than q. -/
def Helpers (t : ℕ) (q : Party G) (ps : List (Party G × Parcel G)) : Prop :=
  ps.length = t ∧ (ps.map (·.1)).Nodup ∧ ∀ x ∈ ps, x.1 ≠ q
/-- The new seed k takes the place of party q. publish gives a key, each honest helper's message is one that a signer of
that party gave on it, take returns a box, and reload on the box makes the signer n. It equals the signer m that
Recover made on q's first seed, and it helps another honest party in turn. -/
def Moved (l : Play (Call.Reply (T := T))) (s : State T) (r : RecoveryData G) (k : ℕ) (q : Party G) (ps : List (Party G × Parcel G))
    (m n : ℕ) : Prop :=
  ∃ ek b, ⟨.publish k r q, some ek⟩ ∈ l ∧
    (∀ x ∈ ps, Honest x.1 → ∃ h, (made l)[h]? = some x.1 ∧ ⟨.give h q ek, some x.2⟩ ∈ l) ∧
    (∃ ok, ⟨.take k r q ps, (some b, ok, [])⟩ ∈ l) ∧
    (∃ l₁ l₂, l = l₁ ++ ⟨.reload k r q b, (true, [])⟩ :: l₂ ∧ (made l₁).length = n) ∧
    (∃ l₁ l₂, l = l₁ ++ ⟨.recover q r, (true, [])⟩ :: l₂ ∧ (made l₁).length = m) ∧
    (∃ q₂ ek₂ y₂, Honest q₂ ∧ q₂ ≠ q ∧ ⟨.publish k r q₂, some ek₂⟩ ∈ l ∧ ⟨.give n q₂ ek₂, some y₂⟩ ∈ l) ∧
    s.homes[m]? = some (.inl q) ∧ s.homes[n]? = some (.inr k) ∧ (s.signers[n]?).isSome ∧ s.signers[m]? = s.signers[n]?
/-- The caps leave room for this run. -/
def Roomy (M : Caps) (t : ℕ) : Prop := 1 ≤ M.devices ∧ 2 ≤ M.keys ∧ t + 1 ≤ M.messages ∧ t ≤ M.perKey ∧ 1 ≤ M.restores
/-- Key generation, Recover and a session can run, under any caps. -/
def WholeAt (ρ : Row) (f : ℕ) : Prop := ∃ W, Fair W ρ.t f ∧ Sound W ∧
  ∀ (M : Caps) c, ∃ l, Plays (game (M := M) (Masked.signer ρ W) c) l ∧ Keyed l ∧ Session l
/-- A repair can run, and the new signer answers in a session. -/
def MovesAt (ρ : Row) (f : ℕ) : Prop := ∃ W, Fair W ρ.t f ∧ Sound W ∧
  ∀ (M : Caps), Roomy M ρ.t → ∀ c, ∃ l s r k q ps m n, Ends (game (M := M) (Masked.signer ρ W) c) l s ∧ KeyedAt l r ∧
    Honest q ∧ k < M.devices ∧ Helpers ρ.t q ps ∧ (∃ x ∈ ps, Honest x.1) ∧ Moved l s r k q ps m n ∧
    ∃ S sig, q ∈ S.1 ∧ sig q = n ∧ SessionOf l S sig
/-- The same sessions can run in the game after key generation and in the game of the masked signer on residuals. -/
def DealtAt (ρ : Row) (f : ℕ) : Prop := ∃ W, Fair W ρ.t f ∧
  ∃ C', W.C ⊆ C'.1 ∧ ∀ c,
  (∃ l s, Ends (dealtGame (Masked.signer ρ W) c C') l s ∧ s.lost = false ∧ ∃ S : SignerSet (Masked.setting ρ W),
    ∃ sw : Fin ρ.n → Masked.Wraps ρ, ∃ cms sd ctx M m, ∀ j ∈ S.1,
    Honest j → ∃ k fr u salt f want z, (∃ u' n, ⟨.request j k fr (.commit u salt), (some (cms j, sw j, u'), n)⟩ ∈ l) ∧
      (∃ n, ⟨.request j k fr (.reveal u S cms (∑ i ∈ S.1, sw i) ctx M), (some (sd j), n)⟩ ∈ l) ∧
      (∃ n, ⟨.request j k fr (.sign u sd), (some f, n)⟩ ∈ l) ∧ f m = true ∧
      (∃ n, ⟨.request j k fr (.answer u want), (some z, n)⟩ ∈ l) ∧ (z m).isSome) ∧
  ∃ l s, Ends (Rest.dealtGame (Rest.Masked.signer ρ W) c C') l s ∧ s.lost = false ∧
    ∃ S : SignerSet (Masked.setting ρ W), ∃ sw : Fin ρ.n → Masked.Wraps ρ, ∃ cms sd ctx M m,
    ∀ j ∈ S.1, Honest j → ∃ k fr u salt o, (∃ u' n, ⟨.request j k fr (.commit u salt), (some (cms j, sw j, u'), n)⟩ ∈ l) ∧
      (∃ n, ⟨.request j k fr (.reveal u S cms (∑ i ∈ S.1, sw i) ctx M), (some (sd j), n)⟩ ∈ l) ∧
      (∃ n, ⟨.request j k fr (.sign u sd), (some o, n)⟩ ∈ l) ∧ (o m).isSome
/-- Each win can be reached in each game, by luck on the oracles. -/
def WinsAt (ρ : Row) (f : ℕ) : Prop := ∃ W, Fair W ρ.t f ∧
  ∃ C', W.C ⊆ C'.1 ∧ (∀ c, (∀ M : Caps, ∃ A, 0 < (game (M := M) (Masked.signer ρ W) c).chance A) ∧
    (∃ B, 0 < (dealtGame (Masked.signer ρ W) c C').chance B) ∧ ∃ B, 0 < (Rest.dealtGame (Rest.Masked.signer ρ W) c C').chance B) ∧
  ∀ weak, ∃ B, 0 < (triesMasked ρ W C' weak).chance B
/-- The box of attempts can release a sum. -/
def BoxAt (ρ : Row) (f : ℕ) : Prop := ∃ W, Fair W ρ.t f ∧
  ∃ C', W.C ⊆ C'.1 ∧ ∀ weak, ∃ l, Plays (triesMasked ρ W C' weak) l ∧ ∃ m i c o k, ⟨.sign m i c, some o⟩ ∈ l ∧ (o k).2.2.isSome
/-- All runs and wins at a row, with f corrupt parties. -/
def RunsAt (ρ : Row) (f : ℕ) : Prop := WholeAt ρ f ∧ MovesAt ρ f ∧ DealtAt ρ f ∧ BoxAt ρ f ∧ WinsAt ρ f
/-- All runs stand at 5 of 7 and at each row with stock pieces. -/
def Claims : Prop := (∀ z ∈ sizes, ∃ ρ ∈ rows, ρ.t = z.1 ∧ ρ.n = z.2.1 ∧ Hinted ρ ∧ RunsAt ρ z.2.2) ∧
  (∃ ρ ∈ rows, ρ.dist = .uniform) ∧ ∀ ρ ∈ rows, ρ.dist = .uniform → ∀ f < ρ.t, RunsAt ρ f
end Rime.Estimates.Repair.Live
