import Refine.QuorumLock.Statement.Game
import Refine.QuorumLock.Statement.Hash
import Rust.QuorumLockStored.Funs

/-! # The dealt and stored form of a share

The claims are on src/stored.rs, with cSHAKE256 itself as the check. Loads says which strings the public load takes, and Deals which
strings the public deal gives. Moved says what a check left in place guards, short of a collision, and uses nothing of the hash but its length.
A string whose check was changed too, such as an erased one, is refused unless the hash gives this ending. No claim bounds either
event. PublicHides plays the game on the code with both calls.

The check has no key, so by Loads a writer who forms it again can put in any share. A whole string loads as often as it is given, and
under settings with other lengths of payloads and tags. No game lets an adversary read or write an honest party's string. -/

namespace Refine.QuorumLock
open Aeneas Aeneas.Std Result Common Function Rust
open quorum_lock (Params Ext)
open quorum_lock.share (Share)
open _root_.QuorumLock hiding Params Vote
open scoped Classical

/-- The rows, then the columns. -/
def body (s : Share) : Bytes := elemBytes (s.rows.val ++ s.columns.val)
/-- What the check reads: the instance, the number of the party, N and the body. -/
def named (s : Share) : Bytes := bytes s.instance.val ++ [.ofNat 256 (s.index.val + 1), .ofNat 256 s.params.n.val] ++ body s
def check (s : Share) : Bytes := Mldsa.read (stream "stored" (named s)) 0 32
/-- The stored form. -/
def sealed (s : Share) : Bytes := body s ++ check s

/-- **Load** returns on all bytes, and takes exactly the stored forms of shares of this setting, instance and party. -/
def Loads : Prop := ∀ p inst i (b : Slice U8), Valid p → quorum_lock.stored.load p inst i b ⦃ r => (∀ e, r = .Err e → e = .Malformed) ∧
  ∀ s, r = .Ok s ↔ s.params = p ∧ s.instance = inst ∧ s.index = i ∧ Formed s ∧ bytes b.val = sealed s ⦄

/-- **Deal** refuses a seed of zeros. On another seed, under the premises of DealRefines (the field and the sizes serve these alone), it gives the stored forms of the shares of
the inner deal, and each string loads at its own place as this share. A string lies in the wrapper that wipes it at its drop, which no claim covers. -/
def Deals : Prop :=
  (∀ [Ext] p inst (seed : Seed), (∀ x ∈ seed.val, x = 0#u8) → quorum_lock.stored.deal p inst seed = ok (.Err .Malformed)) ∧
  ∀ (F : Type) [Field F] (U : F) [X : Ext] (K T f : ℕ) (p : Params) inst (seed : Seed) (c : alloc.vec.Vec Elem), Root U → Sized p K T f →
    (∀ count : Usize, count.val = (K + 1) * T * (f + 1) → X.hash_coefficients seed inst count = ok c) →
    AllReduced c.val ((K + 1) * T * (f + 1)) → (∃ x ∈ seed.val, x ≠ 0#u8) →
    ∃ shares out, quorum_lock.share.deal p inst seed = ok shares ∧ quorum_lock.stored.deal p inst seed = ok (.Ok out) ∧
      out.val.map (bytes ·.val.val) = shares.val.map sealed ∧
      ∀ (i : Usize) b, out.val[i.val]? = some b → ∃ s, shares.val[i.val]? = some s ∧ quorum_lock.stored.load p inst i b.val.deref = ok (.Ok s)

/-- **Under the same check, a changed body or name needs a collision.** Let a string end in the check of a share, and load under any setting, instance
and party. Then it loads as this share, in a setting with the same N and multipliers, or two inputs have one check. -/
def Moved : Prop := ∀ s s' p inst i (b : Slice U8) x, Formed s → Valid p → bytes b.val = x ++ check s →
  quorum_lock.stored.load p inst i b = ok (.Ok s') →
  (s' = { s with params := p } ∧ p.n = s.params.n ∧ p.terms = s.params.terms) ∨ (named s' ≠ named s ∧ check s' = check s)

/-- The length of a stored share. -/
def StoredLen : Prop := ∀ p, Valid p →
  quorum_lock.stored.Params.stored_len p ⦃ r => r.val = 26 * (p.terms.val + 1) * (p.n.val + 1) + 32 ⦄
def StoredRefines : Prop := Loads ∧ Deals ∧ StoredLen

section Game
variable {P : _root_.QuorumLock.Params} (S : Stage P)
/-- The strings of the public deal on this seed, when the dealer's hash returns the words of Φ. -/
noncomputable def Stage.strings (seed : Seed) (w : World P) (s : P.Slot) (Φ : Polys P) : Option (List (alloc.vec.Vec U8)) :=
  match value (@quorum_lock.stored.deal { S.X w with hash_coefficients := fun _ _ _ => ok (S.words Φ) } S.p (S.R.inst s) seed) with
  | some (.Ok out) => some (out.val.map (·.val))
  | _ => none
/-- The share that party i loads from its string. -/
noncomputable def Stage.loaded (seed : Seed) (w : World P) (s : P.Slot) (Φ : Polys P) (i : P.Honest) : Option Share := do
  let b ← (← S.strings seed w s Φ)[S.R.index i]?
  match value (quorum_lock.stored.load S.p (S.R.inst s) ⟨.ofNat _ (S.R.index i)⟩ b.deref) with
  | some (.Ok share) => some share
  | _ => none
/-- **The game on the public calls.** The host deals a slot on its seed, and each honest party loads its string once, at once. -/
noncomputable def playedPublic (seed : P.Slot → Seed) : Env (Ask S) fun _ => Reply P := { played S with
  answer
    | .deal s Ψ, (w, st) =>
      if st s = none then (unif {Φ : Polys P // Same Ψ Φ}).map fun Φ => (({}, none), w, update st s (some (S.loaded (seed s) w s Φ.1)))
      else .pure (({}, none), w, st)
    | q, x => (played S).answer q x }
end Game

/-- **Hiding on the public calls.** On seeds of the dealer that are not zero this game is the game of CodeHides, so its bound holds. The strings
of corrupt parties, which the game does not show, follow from the polynomials that the adversary gave. The dealer's seed serves only the
test for zeros. That it is secret and uniform, and that an instance is dealt once, is assumed as in Statement.Game. -/
def PublicHides : Prop := ∀ (P : _root_.QuorumLock.Params) (S : Stage P) (seed : P.Slot → Seed), S.Good → (∀ s, ∃ x ∈ (seed s).val, x ≠ 0#u8) →
  playedPublic S seed = played S ∧
  (∀ (A : Prog (Ask S) (fun _ => Reply P) Prop) (Qh Qm : ℕ), P.Valid → A.Calls (Ask.isHash S) Qh → A.Calls (Ask.isMult S) Qm →
    |(playedPublic S seed).Pr A - (idealDealt P).Pr (A.via (toModel S))| ≤ loss P Qh Qm + S.erased) ∧
  ∀ w s Ψ Φ, Same Ψ Φ → ∃ l l', S.strings (seed s) w s Φ = some l ∧ S.strings (seed s) w s Ψ = some l' ∧
    ∀ c ∈ P.Corrupt, ∃ b, l[S.R.index c]? = some b ∧ l'[S.R.index c]? = some b

end Refine.QuorumLock
