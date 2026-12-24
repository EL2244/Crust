import Graupel.Statement.Release.Reading
import Graupel.Statement.Resharing.ReleaseClear
/-! # Graupel across resharing at a true release: how the record reads

Later holds for every record. Noted says which entries a last message adds. InPlay ties the record to the rejection test
on the states that matter in the game, and Decrypts compares the two tests at one party. InClear in Resharing/ReleaseClear
prices the keys on which the evaluator is wrong. Witness/Resharing/ReleaseSpec has controls on the rule. -/
noncomputable section
namespace Graupel.Reshare.Release
open Classical Finset Function Common Common.Threshold
open Graupel.Release (Clear Opens Reached padInputs plaintext)
/-- A forgery that counts at the last message counts at a true release. -/
def Later : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C (A : Adversary F),
  Reshare.forge F .answered C A ≤ forge F C A
/-- Two sharings of the opening key, with other thresholds and polynomials, read each ciphertext alike. That a later
committee holds such a sharing is TrueShares, with its own terms and limits. The bound does not need it. -/
def Reads : Prop := ∀ (E : Evaluator) (κ : Keys) (T T' : ℕ) (c : Fin (T - 1) → RQ) (c' : Fin (T' - 1) → RQ)
  (state state' : Party → State E) (S : Finset Party), 0 < T → T ≤ 128 → 0 < T' → T' ≤ #S →
  (∀ i, (state i).secrets.id = i ∧ (state i).secrets.share = ringElement κ.ok + ∑ k, point i ^ (k.val + 1) • c k) →
  (∀ i, (state' i).secrets.id = i ∧ (state' i).secrets.share = ringElement κ.ok + ∑ k, point i ^ (k.val + 1) • c' k) →
  plaintext state {j | j.val < T} = plaintext state' S
/-- Release.Decrypts for a party with any share and threshold, read with the dealt shares of the first T parties. -/
def Decrypts : Prop := ∀ (E : Evaluator) (κ : Keys) (T : ℕ) (c : Fin (T - 1) → RQ) (dealt : Party → State E) (p : Secrets) (s : State E),
  E.Right κ → 0 < T → T ≤ 128 →
  (∀ i, (dealt i).secrets.id = i ∧ (dealt i).secrets.share = ringElement κ.ok + ∑ k, point i ^ (k.val + 1) • c k) →
  p.table = κ.table → Reached p s → ∀ run t rid view live, s.run run = .told t rid view live → ∀ a, ∀ k ∈ live a,
    E.passes k.1.block ∧ GoodChallenge k.2.2 ∧ (∃ α, k.1.block = E.eval κ.table α) ∧ ∀ α, k.1.block = E.eval κ.table α →
    let r := rejectionTest (generate (seedOf κ.sk) α) a.position k.2.2 κ.s κ.Γ
    ∀ v', Opens dealt {j | j.val < T} s.secrets a k v' ↔ v' = r.1 ∧ r.2 (rangeOf v')
/-- A last message adds one entry for each live attempt with a reported value that meets the record's test, on ciphertexts
or in the clear, with the pad inputs that Release.Tied names. -/
def Noted : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (core : Seat L → Core E L) i (s : State E)
    r t rid view live v' y notes, (core i).held = some s → s.run r = .told t rid view live →
  let Adds (test : Attempt → Kept E × Pick → Fin P4 → Prop) (l : List (Entry L)) := ∀ e, e ∈ l ↔ ∃ a k v,
    live a = some k ∧ v' a = some v ∧ test a k v ∧ e = (i, r, padInputs F.base s.secrets (F.base.hash (.values view v')) a k v)
  let x : Move (scheme F) := .step i r (.inr (.inl (.values v')))
  let reply : x.Reply := some (.inl (.responseShares y), notes)
  Adds (Opens (fun j => (core (0, j)).held.getD s) {j | j.val < L.t 0} s.secrets) (entries F core x reply) ∧
  ∀ κ, Adds (Clear κ) (clearEntries F κ core x reply)
/-- Committee 0 holds a sharing of the opening key, and each machine with a share holds the dealer's table. Each attempt that
waits for step W3 has a good challenge and a block that passes and comes from some streams. -/
def Standing {E : Evaluator} {L : Line} (κ : Keys) (core : Seat L → Core E L) : Prop :=
  (∃ c : Fin (L.t 0 - 1) → RQ, ∀ j, ∃ s ∈ (core (0, j)).held,
    s.secrets.id = j ∧ s.secrets.share = ringElement κ.ok + ∑ k, point j ^ (k.val + 1) • c k) ∧
  ∀ i, ∀ s ∈ (core i).held, s.secrets.table = κ.table ∧ ∀ run t rid view live, s.run run = .told t rid view live →
    ∀ a, ∀ k ∈ live a, E.passes k.1.block ∧ GoodChallenge k.2.2 ∧ ∃ α, k.1.block = E.eval κ.table α
/-- Such states alone matter, on all keys: two records that agree on them give each adversary one chance. So in the game the
test in the clear never holds for want of streams. On keys for which the evaluator is right, the record on ciphertexts and
the record in the clear agree on such states. -/
def InPlay : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C,
  (∀ A e e', (∀ κ core, Standing κ core → e κ core = e' κ core) → forgeWith F C A e = forgeWith F C A e') ∧
  ∀ κ core, Fits C → E.Right κ → Standing κ core → entries F core = clearEntries F κ core
end Graupel.Reshare.Release
