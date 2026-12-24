import Refine.Serac.Statement.Party
/-! # Names along a run, and single use

The rules of section 7 of specs/serac.md along a holder's run. Tidy holds on empty memory, and each step keeps it as long as each
batch that passes ends with a digest that is new to memory. A holder fails other batches (Rounds), so SpentOnce and Leaves apply at each point of a run (RunsOn).
A spent name can come back once memory has lost its digest, which History alone excludes, by its premise on digests. -/
noncomputable section
namespace Refine.Serac
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical
open serac.party (Party)
open Refine.NunatakCores (keyBytes Ident)
open Common (Bytes)

variable {φ : Type}
/-- No item, kit, pool or attempt has the last digest g, and no attempt names an item with it. -/
def Memory.New (m : Memory φ) (g : Bytes) : Prop := g.length = 64 ∧
  (∀ x ∈ m.names ++ m.keys ++ m.kits.map (·.1) ++ m.attempts.flatMap (·.names), x.1 ≠ g) ∧ ∀ x ∈ m.pools, x.1 ≠ g
/-- The names in the memory m of holder j, with the order w of the batch in work. -/
structure Tidy (j : ℕ) (m : Memory φ) (w : Option order.Order) : Prop where
  apart : m.Apart
  /-- A held item that an attempt names for a part has this part and the signers of the attempt. -/
  serve : ∀ a ∈ m.attempts, ∀ h ∈ m.items, ∀ part, a.names[part]? = some h.id → partOf h.item = part ∧ signersOf h.item = a.signers
  bound : ∀ h ∈ m.items, ∀ x, h.state = .bound x → ∃ a ∈ m.attempts, a.key = x ∧ h.id ∈ a.names
  locked : ∀ h ∈ m.items, h.state = .locked → ∃ o ∈ w, h.id ∈ (owed (named o) o.signers.val j).map (·.1)
  /-- All that the order names is held, but for nonces at a helper: each item locked, with its part and signers, and the pool. -/
  held : ∀ o ∈ w, ∀ x ∈ owed (named o) o.signers.val j,
    ∃ h ∈ m.items, h.id = x.1 ∧ h.state = .locked ∧ partOf h.item = x.2 ∧ signersOf h.item = o.signers.val
  pool : ∀ o ∈ w, ∀ n g, o.task = .Nonces n (some g) → ∃ β, (bytes g.val, o.signers.val, β) ∈ m.pools

/-- **Steps on memory keep Tidy.** A pass of attempts leaves each item that is not locked as it is. -/
def Tidies : Prop := ∀ (φ : Type) j (m : Memory φ) w, Tidy j ({} : Memory φ) none ∧ (Tidy j m w →
  Tidy j m.closeFlights w ∧ Tidy j m.fail none ∧ (w = none → ∀ x, Tidy j (m.dropNamed x) none) ∧
  ∀ p, ∀ o ∈ w, ∀ made, Ordered p o → FitMade p j o made → m.New (bytes made.digest.val) →
    let m' := m.pass (named o) o.signers.val made
    Tidy j m' none ∧ ∀ h ∈ m.items, h.state ≠ .locked → h ∈ m'.items)

/-- **The calls of a party keep Tidy,** which does not read the flights. A helper deposits at each pass of nonces that name a pool. -/
def StaysTidy : Prop := ∀ P : Party, let j := P.share.me.val; let m := memory id P.pool
  (∀ w, Tidy j (memory flying P.pool) w ↔ Tidy j m w) ∧
  (∀ b s q o places, Tidy j m none → admitted P b = .ok (s, q, o, places) → Tidy j (m.lock places) (some o)) ∧
  (∀ (o : order.Order) g, let S := o.signers.val; Tidy j m (some o) → m.New g →
    (∀ n pool l y, o.task = .Nonces n pool → holdNonces P S pool g l = some y → Tidy j y.2 none ∧ ∀ x ∈ pool, ¬ S.testBit j →
      ∃ β, (bytes x.val, S, β) ∈ m.pools ∧ nonceDeposits P.share (keyBytes P.layer.val.val) S (bytes x.val) (twin β) g l = some y.1) ∧
    ∀ n l β y, o.task = .Kits n → holdKits P S g l β = some y → Tidy j y.2 none) ∧
  ∀ A secrets b w, (∀ σ r σ', σ.failed = false → Tidy j σ.mem w → Signing.entry P A secrets σ b = some (r, σ') →
      Tidy j σ'.mem (if σ'.failed then none else w)) ∧
    ∀ r σ, Tidy j m w → Signing.signs P A secrets b = some (r, σ) → Tidy j σ.mem (if σ.failed then none else w)

/-- **Each step is sent once.** An entry brings nothing into memory. An attempt leaves ready at Start alone, stays on its message and never
goes back. The count of releases rises exactly when a nonce is erased, except at a false Check. An entry that sends step n finds the attempt no longer waiting for the
reply to step n - 1, under an approval of this message and these signers. A stage erases its block, the last stage also moves its kit to the flight, the first
step of the release erases the nonce, and the last step closes the attempt. -/
def Once : Prop := ∀ P A secrets (σ : Signing.State) b r σ' j w, let m := σ.mem; let m' := σ'.mem; let last := stages P.share.group.profile
  σ.failed = false → Tidy j m w → Signing.entry P A secrets σ b = some (r, σ') →
  m'.names ⊆ m.names ∧ m'.kits ⊆ m.kits ∧ m'.pools ⊆ m.pools ∧
  (∀ a' ∈ m'.attempts, ∃ a ∈ m.attempts, a' = { a with flight := a'.flight } ∧ match a.flight with
    | none => ∀ x' ∈ a'.flight, (b.getD 0 0).val = 0 ∧ x'.message = bytes A.message.val ∧ x'.sent = 0
    | some x => ∃ x' ∈ a'.flight, x'.message = x.message ∧ x.sent ≤ x'.sent ∧ (last ≤ x.sent → x'.kit = x.kit)) ∧
  σ'.releases = σ.releases + (if σ'.failed = false ∧ ∃ h ∈ m.items, partOf h.item = 0 ∧ h.id ∉ m'.names then 1 else 0) ∧
  ∀ len more, r = .ok (len, more) → more ≠ [] → ∃ a ∈ m.attempts, let n := a.flight.elim 0 (·.sent + 1)
    a.signers = A.signers.val ∧ (∀ x ∈ a.flight, x.message = bytes A.message.val ∧ x.waits = false) ∧
    (∀ a' ∈ m'.attempts, a'.key = a.key → ∃ x' ∈ a'.flight, x'.message = bytes A.message.val ∧ x'.sent = n ∧ x'.waits = true) ∧
    (0 < n → n ≤ last + 1 → ∃ h ∈ m.items, a.names[n % (last + 1)]? = some h.id ∧ partOf h.item = n % (last + 1) ∧ h.id ∉ m'.names) ∧
    (0 < n → n = last → ∃ κ ∈ m.kits, κ.1 ∉ m'.kits.map (·.1) ∧ κ.2.signers.val = a.signers ∧
      ∀ a' ∈ m'.attempts, a'.key = a.key → ∀ x' ∈ a'.flight, x'.kit = some κ) ∧
    (n = lastStep P.share.group.profile → a.key ∉ m'.keys)

/-- **Deposits have the lengths that the coordinator tests.** -/
def Deposited : Prop := ∀ (sh : key.Share) layer S pool β, let p := sh.group.profile
  FitShare sh → p.kind = .First →
  (∀ kits, (∀ κ ∈ kits, FitKit p κ) → ∀ b ∈ poolDeposits sh layer S pool β kits,
    b.length = bothBytes (129, 1) + kits.length * bothBytes (1 + T p, 63 + T p)) ∧
  ∀ g nonces j, (∀ y ∈ nonces, FitNonce p j y) → ∀ b ∈ nonceDeposits sh layer S pool β g nonces, b.length = nonces.length * bothBytes (256, 0)

end Refine.Serac
