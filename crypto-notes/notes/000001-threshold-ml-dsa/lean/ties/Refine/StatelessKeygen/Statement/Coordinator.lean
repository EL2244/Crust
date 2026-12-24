import Rust.NunatakStatelessKeygenCoordinator.Funs
import Refine.StatelessKeygen.Statement
/-!
# The coordinator of key generation (section 14.9 of specs/nunatak-stateless.md)

Any coordinator is safe by the design, so its rules bear on progress alone. The claims say that no call panics, whatever the
parties reply and whatever a stored disk holds, that the identities and π are those of the purpose, which replies it
keeps, that each message since a start bears the stamp of a number of its own (numbers begin again at each start, so the caller owes new secret bytes), which outcomes of deliveries it takes, and that the digest of a disk reads the key with which the coordinator started. Between restarts, a named party stays named and gets no request, a certificate that no reply Marks showed arises at
most once, and each Commit that a party reads holds the certificate held or none. No clause carries names or a certificate
over a restart. What else it asks, sends, signs, stores and publishes, whom requests names, what a taken outcome does, when a start refuses and with which kind, and that a run ends are outside.
-/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless keygen.coordinator
open Refine.Stateless (str8 Words64)

/-- The inputs with which a caller starts a coordinator. -/
def ShortStart (u : keygen.seeds.Purpose) (key secret : Slice U8) (earlier : Slice (alloc.vec.Vec U8)) : Prop :=
  ShortPurpose u ∧ Short key.val ∧ Short secret.val ∧ earlier.val.length < 2 ^ 20 ∧ ∀ x ∈ earlier.val, Short x.val

section
variable [Outside]
/-- The states of a coordinator after n calls, on any replies and any stored bytes. -/
inductive Steered : ℕ → Coordinator → Prop
  | new {u key secret fresh earlier c} : ShortStart u key secret earlier →
    Coordinator.new u key secret fresh = ok (.Ok c) → Steered 0 c
  | takeOver {u key secret fresh earlier c} : ShortStart u key secret earlier →
    Coordinator.take_over u key secret fresh earlier = ok (.Ok c) → Steered 0 c
  | restart {u key secret fresh earlier} {x : Slice U8} {c} : ShortStart u key secret earlier → Short x.val →
    stored.Coordinator.restart u key secret fresh earlier x = ok (.Ok c) → Steered 0 c
  | requests {n c l c'} : Steered n c → Coordinator.requests c = ok (l, c') → Steered (n + 1) c'
  | take {n c j y c'} : Steered n c → Coordinator.take c j y = ok c' → Steered (n + 1) c'
  | deliveries {n c l c'} : Steered n c → ending.Coordinator.deliveries c = ok (l, c') → Steered (n + 1) c'
  | delivered {n c j v y c'} : Steered n c → ending.Coordinator.delivered c j v y = ok c' → Steered (n + 1) c'
  | resume {n c b c'} : Steered n c → Coordinator.resume c = ok (b, c') → Steered (n + 1) c'
  | repair {n c j b c'} : Steered n c → ending.Coordinator.repair c j = ok (b, c') → Steered (n + 1) c'

/-- The coordinator has a list, with a certificate or the flag bound. -/
def Kept (c : Coordinator) : Prop := (c.chosen.certificate.isSome ∨ c.chosen.bound) ∧ c.chosen.list.val ≠ []
/-- The certificate came in a party's reply Marks that waits to be weighed. -/
def ShownTo (c : Coordinator) (x : keygen.seeds.Certificate) : Prop :=
  ∃ L y z, some (keygen.wire.Reply.Marks (some (L, x)) y z) ∈ c.replies.val

/-- The certificates in the steps of a request. -/
def Step.certificate : Step → Option Certificate
  | .commit c _ _ => c
  | _ => none
def Request.certificates : Request → List Certificate
  | .one s | .on _ s => s.certificate.toList
  | .whole l => l.flatMap (·.certificate.toList)

/-- The digest, under a key, of all bytes but the last 64. -/
def Calls.seal (C : Calls) (key x : Bytes) : Bytes := C.G "coordinator-disk" (str8 key ++ x.take (x.length - 64))
/-- The bytes end in their digest under the key. -/
def Sealed (C : Calls) (key x : Bytes) : Prop := x.drop (x.length - 64) = C.seal key x
/-- The stamp of message number n, from the caller's fresh bytes. -/
def Calls.stamp (C : Calls) (fresh π : Bytes) (n : ℕ) : Bytes := C.key fresh "keygen-stamp" (π ++ le 8 n)
/-- The messages l bear the stamps of the next numbers of c, in order, each in front of bytes with the property P. The count of c'
has risen by their number, and the fresh bytes stay. -/
def Stamped (C : Calls) (P : Bytes → Prop) (c : Coordinator) (l : List (Usize × alloc.vec.Vec U8)) (c' : Coordinator) : Prop :=
  c'.stamps.fresh = c.stamps.fresh ∧ c'.stamps.count.val = c.stamps.count.val + l.length ∧ ∀ x ∈ l.zipIdx, ∃ y, P y ∧
    bytes x.1.2.val = stamped (C.stamp (bytes c.stamps.fresh.val) (bytes c.pi.val) (c.stamps.count.val + x.2)) y
/-- The digest by which party j names the message x. -/
def Calls.names (C : Calls) (π : Bytes) (j : ℕ) (x : Bytes) : Bytes := C.G "keygen-answers" (π ++ n4 j ++ str8 x)
/-- A coordinator on the purpose u, the key and fresh bytes that are not zeros. It has drawn no stamp, has asked nobody, holds no
reply and awaits no outcome. -/
def Begins (C : Calls) (u : keygen.seeds.Purpose) (key : Slice U8) (fresh : Std.Array U8 32#usize) (c : Coordinator) : Prop :=
  c.ids = u.identities ∧ bytes c.pi.val = C.digest (toPurpose u) ∧ c.key.val = key.val ∧
    ((∀ a ∈ c.asked.val, a = none) ∧ ∀ r ∈ c.replies.val, r = none) ∧ bytes fresh.val ≠ zeros 32 ∧
    c.stamps.fresh = fresh ∧ c.stamps.count.val = 0 ∧ ∀ a ∈ c.stamps.awaited.val, a = none
/-- **The calls that start a coordinator return.** new and take_over give one with no certificate that is not Kept, and restart
gives one only on bytes that are sealed under its key. -/
def Opens (C : Calls) : Prop := ∀ u key secret fresh earlier, ShortStart u key secret earlier →
  Coordinator.new u key secret fresh ⦃ r => ∀ c, r = .Ok c → Begins C u key fresh c ∧ c.chosen.certificate = none ∧ ¬ Kept c ⦄ ∧
  Coordinator.take_over u key secret fresh earlier ⦃ r => ∀ c, r = .Ok c →
    Begins C u key fresh c ∧ c.chosen.certificate = none ∧ ¬ Kept c ⦄ ∧
  ∀ x : Slice U8, Short x.val → stored.Coordinator.restart u key secret fresh earlier x ⦃ r => ∀ c, r = .Ok c →
    Begins C u key fresh c ∧ Sealed C (bytes key.val) (bytes x.val) ⦄
/-- The list with its certificate, the named parties, the waiting replies, the digests of requests, the identities, π, the key and
the source of stamps stay, and a party that counts as asked did so before. -/
def Leaves (c c' : Coordinator) : Prop := c'.chosen = c.chosen ∧ c'.named = c.named ∧ c'.replies = c.replies ∧
  c'.sent = c.sent ∧ c'.ids = c.ids ∧ c'.pi = c.pi ∧ (c'.key, c'.stamps) = (c.key, c.stamps) ∧
  (c'.asked = c.asked ∨ ∀ a ∈ c'.asked.val, a = none)

/-- **The calls on a coordinator** c. -/
structure Steers (C : Calls) (c : Coordinator) : Prop where
  /-- Each request goes to a party that is not named, is the writing of a request under the next stamp (of no stated sizes, so any
  string can stand inside, and no claim says that a party reads it), and the digest of the party's number and the request is noted. A Commit that a party reads holds
  the certificate held or none. Exactly the parties of the requests count as asked, and no reply waits. The identities, π and the key
  stay, a named party stays named, and Kept stays. A certificate held after the call was held before, or was shown in a
  reply that waited, or the call led from a state that is not Kept to one that is. -/
  requests : Coordinator.requests c ⦃ l c' =>
    (∀ x ∈ l.val, x.1.val < 4 ∧ c'.named.val[x.1.val]! = false ∧ Short x.2.val ∧
      bytes (c'.sent.val[x.1.val]!).val = C.names (bytes c'.pi.val) x.1.val (bytes x.2.val) ∧
      ∀ r ∈ Request.read (bytes x.2.val), ∀ y ∈ r.certificates, y ∈ c'.chosen.certificate.map toCertificate) ∧
    (Stamped C (∃ r : Request, · = r.bytes) c l.val c' ∧ c'.stamps.awaited = c.stamps.awaited) ∧
    (∀ j < 4, c'.asked.val[j]!.isSome ↔ j ∈ l.val.map (·.1.val)) ∧
    (∀ r ∈ c'.replies.val, r = none) ∧ c'.ids = c.ids ∧ c'.pi = c.pi ∧ c'.key = c.key ∧
    (∀ j < 4, c.named.val[j]! = true → c'.named.val[j]! = true) ∧ (Kept c → Kept c') ∧
    ∀ x ∈ c'.chosen.certificate, x ∈ c.chosen.certificate ∨ ShownTo c x ∨ ¬ Kept c ∧ Kept c' ⦄
  /-- A reply is kept only from a party that was asked, and only if it names the last request to this party. Nothing else
  changes but the list of refusals. -/
  take : ∀ j y, Coordinator.take c j y ⦃ c' => c' = { c with replies := c'.replies, refusals := c'.refusals } ∧
    c'.replies.val.map (·.map toReply) = match y with
      | .Ok b => match (both (take 64) Reply.read).all (bytes b.val) with
        | some (d, r) => if j.val < 4 ∧ c.asked.val[j.val]!.isSome ∧ d = bytes (c.sent.val[j.val]!).val then
            (c.replies.val.map (·.map toReply)).set j.val (some r) else c.replies.val.map (·.map toReply)
        | none => c.replies.val.map (·.map toReply)
      | .Err _ => c.replies.val.map (·.map toReply) ⦄
  /-- On a state between calls, the inner step names the accused if the complaint of j proves it false beside the kept hello of
  j, and else nobody. The step is private, requests runs it on other states too, and no claim says when requests runs it. -/
  complaint : ∀ (j : Usize) x, j.val < 4 → GoodComplaint x → lists.Coordinator.take_complaint c j x ⦃ b c' =>
    (b = true ↔ ∃ h ∈ c.dealt.hellos.val[j.val]!, x.by = j ∧
      Setting.Proves ⟨C, owned c.ids.val, bytes c.pi.val⟩ (toHello h) (toList c.chosen.list) (toComplaint x)) ∧
    c'.named.val = if b then c.named.val.set x.accused.val true else c.named.val ⦄
  /-- Each delivery goes to a party to which one is due, and is the writing of a delivery under the next stamp. It is Short, as finishNamed asks,
  and its parts have no stated sizes.
  The digest of party and delivery is awaited. Nothing changes but the source of stamps. -/
  deliveries : ending.Coordinator.deliveries c ⦃ l c' => c' = { c with stamps := c'.stamps } ∧
    Stamped C (∃ d : Delivery, · = d.bytes) c l.val c' ∧
    (∀ x ∈ l.val, x.1.val < 4 ∧ c.ending.due.val[x.1.val]! = true ∧ Short x.2.val ∧
      (c'.stamps.awaited.val[x.1.val]!).map (bytes ·.val) = some (C.names (bytes c.pi.val) x.1.val (bytes x.2.val))) ∧
    ∀ j < 4, j ∉ l.val.map (·.1.val) → c'.stamps.awaited.val[j]! = c.stamps.awaited.val[j]! ⦄
  /-- An outcome counts only if a delivery is due to its party and it names the awaited digest, which is then closed. -/
  delivered : ∀ j v y, ending.Coordinator.delivered c j v y ⦃ c' =>
    if j.val < 4 ∧ c.ending.due.val[j.val]! = true ∧ c.stamps.awaited.val[j.val]! = some v then
      Leaves { c with stamps.awaited := c.stamps.awaited.set j none } c' else c' = c ⦄
  /-- The caller is told to wait on a party just if it still counts as asked and no reply is kept, or a delivery is due and its digest is awaited. -/
  awaits : ∀ j, Coordinator.awaits c j ⦃ b => b = true ↔ j.val < 4 ∧ (c.asked.val[j.val]!.isSome ∧ c.replies.val[j.val]!.isNone ∨
    c.ending.due.val[j.val]! = true ∧ c.stamps.awaited.val[j.val]!.isSome) ⦄
  /-- The other calls that change the state. -/
  others : Coordinator.resume c ⦃ _ c' => Leaves c c' ⦄ ∧ ∀ j, ending.Coordinator.repair c j ⦃ _ c' => Leaves c c' ⦄
  /-- A restart on the disk of c succeeds under another key only if the digest of this disk has one value under both keys. The key
  is public, so anyone can form this digest, and an older disk under the same key passes. No clause bounds a disk by Short. -/
  own : ∀ u key secret fresh earlier y c', ShortStart u key secret earlier → Short y.val → stored.Coordinator.disk c = ok y →
    stored.Coordinator.restart u key secret fresh earlier y.deref = ok (.Ok c') →
    C.seal (bytes key.val) (bytes y.val) = C.seal (bytes c.key.val) (bytes y.val)
  /-- The calls that read the state return, and a disk is sealed under the key. The getters named and refusals, which only read a field, have no clause. -/
  reads : stored.Coordinator.disk c ⦃ x => Sealed C (bytes c.key.val) (bytes x.val) ⦄ ∧ Coordinator.published c ⦃ _ => True ⦄ ∧
    Coordinator.status c ⦃ _ => True ⦄ ∧ ∀ j, ending.Coordinator.repair_due c j ⦃ _ => True ⦄ ∧
      ending.Coordinator.owes_repair c j ⦃ _ => True ⦄
end

/-- The claim on the coordinator, for up to 2^20 calls. -/
def Coordinates : Prop := Words64 → ∀ [Outside] (C : Calls), Laws C → Opens C ∧ ∀ n c, n < 2 ^ 20 → Steered n c → Steers C c

end Refine.StatelessKeygen
