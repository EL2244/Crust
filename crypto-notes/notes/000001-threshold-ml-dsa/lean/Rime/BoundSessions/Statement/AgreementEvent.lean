import Rime.BoundSessions.Statement.Loose
/-! # Bound sessions: honest signers agree on a session identifier before one answers

The event Apart and its bound after key generation, where the keys of honest pairs are ideal: each Sign is one guess
of 32 bytes. The event needs a set with two honest members. Not claimed: that equal identifiers mean equal sessions (a
collision of the hash), that a pad seed stays shut, a run of a game that reaches the event, and the forms on bytes.
Fresh bytes are uniform and no state is copied. Then the gate on the own pad seed also stops the event, and the test
of tags is needed only where a copy has opened that seed. -/
noncomputable section
namespace Rime.BoundSessions.Agreement.Sessions
open Classical Finset Function Shared.Games Common
variable {G : Setting}
/-- The party l has bound the session identifier, on some set and message. -/
def Bound (log : List (Party G × Note G)) (l : Party G) (ct : Dig) : Prop := ∃ S msg, (l, Note.bind S ct msg) ∈ log
/-- On the records of a key, newest first: an honest party answered a Sign on a session identifier, and for each set on
which it had bound that identifier, some honest member had not bound it at that time. -/
def Apart (G : Setting) (log : List (Party G × Note G)) : Prop := ∃ later i ct pts earlier,
  log = later ++ (i, .answer ct pts) :: earlier ∧
  ∀ S msg, (i, Note.bind S ct msg) ∈ earlier → ∃ l ∈ S.1, Honest l ∧ ¬ Bound earlier l ct
/-- The game after key generation, won by an event on the records of the named key, on a run in which no Load failed. -/
def ending (T : Signer G) (E : List (Party G × Note G) → Prop) (C' : PieceSet G) :
    Game (Dealt.Input G) (Dealt.Call.Reply (T := T)) Dealt.Output :=
  { dealtGame T .weak C' with last := fun _ s => pure (decide (¬ s.lost ∧ s.group.isSome ∧ E s.log)) }
/-- After key generation, Apart has a probability of at most N / 2^256 for N messages and any number of hash calls. -/
def Agrees : Prop := ∀ (ρ : Row) (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)) B N, Sends Dealt.Call.isOra B N →
  (ending (Masked.signer ρ W) (Apart _) C').chance B ≤ N / 2 ^ 256
/-- A control. The signer with no tags and no gates answers a Sign if the openings pass and an attempt has a pick,
whatever the other members have bound. -/
def Loose : Prop := ∀ (ρ : Row) (W : World ρ.n) (g : Group (Masked.setting ρ W)) a room (l : Share.Masked.Link ρ W) u z c sd
  (τ : (x : Ask (Masked.setting ρ W) (Masked.Point ρ W)) → Ask.Reply Masked.Point.Ans x), l.other = some ((u, z), some c) →
  (∀ j ∈ c.S.1, (τ (.h (.commit g.gid j (sd j)))).1 = c.commits j) →
  (∀ r ∈ (fixed τ (Masked.picks g Masked.fips c (∑ j, if j ∈ c.S.1 then (τ (.h (.commit g.gid j (sd j)))).2 else 0))).support,
    ∃ k, (r k).isSome) →
  ∀ r ∈ (fixed τ (Share.Masked.step g a room (.sign u sd) l)).support, r.1.isSome ∧ ∃ pts, r.2.2 = [.answer c.ssid pts]
/-- A party that binds and answers, while an honest member of its set has bound nothing on the identifier, meets Apart. -/
def Met : Prop := ∀ (G : Setting) (i l : Party G) (S : SignerSet G) ct msg pts log, l ∈ S.1 → Honest l → l ≠ i →
  (∀ j S' m, (j, Note.bind S' ct m) ∉ log) → Apart G ((i, .answer ct pts) :: (i, .bind S ct msg) :: log)
def Claims : Prop := Agrees ∧ Loose ∧ Met
end Rime.BoundSessions.Agreement.Sessions
