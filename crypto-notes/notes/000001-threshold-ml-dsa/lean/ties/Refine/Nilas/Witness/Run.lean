import Refine.Nilas.Witness
/-!
# An honest run on the translated calls

Two parties with threshold two make a key, vouch for it, and answer one signing session through the crate's own
functions. Each call takes the bytes that the calls before it returned, and each returns `Ok`. So each relation between
Rust values and the model's states, which the claims on parties, the coordinator and the verifier take as premises, is met
in one run. The run ends at the two responses. `Statement/Signs.lean` goes on to a signature.
-/
noncomputable section
namespace Refine.Nilas.Witness
open Aeneas Aeneas.Std Result Common Rust nilas

/-- The call returns `Ok` with a value that meets `k`. -/
def Goes {α ε : Type} (r : Result (core.result.Result α ε)) (k : α → Prop) : Prop := ∃ v, r = ok (.Ok v) ∧ k v
/-- A call that changes its state returns `Ok`, and its value and the new state meet `k`. -/
def Moves {α σ : Type} (r : Result (core.result.Result α Abort × σ)) (k : α → σ → Prop) : Prop :=
  ∃ v s, r = ok (.Ok v, s) ∧ k v s
/-- Two replies, as the coordinator takes them. -/
def two (u v : alloc.vec.Vec U8) : Slice (alloc.vec.Vec U8) := .from [u, v] (by have := max_ge; simp; omega)
/-- A list of two parties with threshold two, its signer set, and terms with no free bytes. -/
def pairList : Slice U8 := .from (unbytes pairBytes) (by have := max_ge; simp [pairBytes_length]; omega)
def pairSet : Slice U8 := .from [1#u8, 2#u8] (by have := max_ge; simp; omega)
def plainTerms : certificate.Terms := ⟨0#u64, 0#u64, alloc.vec.Vec.new U8⟩

/-- The identity is of ML-DSA-65, it signs each message, and Verify takes what it signs. -/
def Signs (O : Oracles) (id : certificate.Identity) : Prop := id.set = .MlDsa65 ∧ ∀ m rnd, ∃ σ,
  O.sign 65 (bytes id.secret.val) m rnd = some σ ∧ σ.length = 3309 ∧ O.verify 65 (bytes id.public.val) m σ = true

/-- Two identities that sign, with the keys of the list. -/
def Listed (O : Oracles) (id : ℕ → certificate.Identity) : Prop := (∀ i, Signs O (id i)) ∧
  bytes (id 1).public.val = .replicate 1952 0 ∧ bytes (id 2).public.val = .replicate 1952 1

/-- The run in the group `grp`. Party `i` draws its share from `seed i` and `lasting i` and its nonce from `fresh i`, and it
vouches under `id i`. The certificate passes and gives the coordinator's key, under which the verifier takes what stock Verify
takes. Both parties answer. The values of the first party and of the coordinator hold states of the model, and a signer
holds one run together with its nonce. -/
def Passes (O : Oracles) [nilas.Ext] (grp : list.Group) (id : ℕ → certificate.Identity)
    (seed lasting fresh : ℕ → Std.Array U8 64#usize) (salt salt' rnd : Std.Array U8 32#usize) (ctx M : Slice U8) : Prop :=
  Goes (party.Offer.new grp 1#u8 (seed 1) (lasting 1)) fun u₁ => Goes (party.Offer.new grp 2#u8 (seed 2) (lasting 2)) fun u₂ =>
  Goes (coordinator.Opening.new grp pairSet (two u₁.2 u₂.2) salt plainTerms) fun o =>
  Goes (party.Offer.open u₁.1 grp o.2.deref plainTerms) fun v₁ => Goes (party.Offer.open u₂.1 grp o.2.deref plainTerms) fun v₂ =>
  Goes (coordinator.Opening.finish o.1 grp (two v₁.2 v₂.2)) fun k =>
  Goes (party.Opened.finish v₁.1 grp k.2.deref) fun w₁ => Goes (party.Opened.finish v₂.1 grp k.2.deref) fun w₂ =>
  Goes (party.Statement.vouch w₁.2 grp (id 1) rnd) fun σ₁ => Goes (party.Statement.vouch w₂.2 grp (id 2) rnd) fun σ₂ =>
  Goes (coordinator.Key.certificate k.1 grp (two σ₁ σ₂)) fun cert => Goes (certificate.check grp.list cert.deref) fun key =>
  Moves (party.Signer.commit w₁.1 grp (fresh 1)) fun c₁ s₁ => Moves (party.Signer.commit w₂.1 grp (fresh 2)) fun c₂ s₂ =>
  Goes (coordinator.Key.reveal k.1 grp (two c₁.2 c₂.2) salt' ctx M) fun e =>
  Moves (party.Signer.reveal s₁ grp c₁.1 e.2.deref ctx M) fun b₁ t₁ =>
  Moves (party.Signer.reveal s₂ grp c₂.1 e.2.deref ctx M) fun b₂ t₂ =>
  Goes (coordinator.Session.answer e.1 grp k.1 (two b₁.2 b₂.2)) fun a =>
  Moves (party.Signer.answer t₁ grp b₁.1 a.2.deref) fun z₁ _ => Moves (party.Signer.answer t₂ grp b₂.1 a.2.deref) fun z₂ _ =>
  z₁.val.length = 160 * grp.row.z_bits.val ∧ z₂.val.length = 160 * grp.row.z_bits.val ∧ w₁.2.bytes.val = w₂.2.bytes.val ∧
  nats key.signers.val = [1, 2] ∧ key.pk.val = k.1.pk.val ∧ e.1.kid = k.1.kid ∧ a.1.kid = k.1.kid ∧
  (∀ σ : Slice U8, O.verify 0 (bytes key.pk.val) (Nilas.formatted (bytes ctx.val) (bytes M.val)) (bytes σ.val) = true →
    certificate.Certified.verify key 0#u64 ctx M σ = ok true) ∧
  ∃ P L, GroupIs O grp P L 65 ∧ ListHolds O 65 L grp.list ∧ (∃ r, HoldsOffer O 65 P L u₁.1 r) ∧
    (∃ r, HoldsOpened O 65 P L v₁.1 r) ∧ (∃ r, HoldsSigner O 65 P L w₁.1 r) ∧
    (∃ r, HoldsSigner O 65 P L s₁ r ∧ ∃ o ∈ r.opened, ∃ n, ∃ y ∈ r.nonces n, HoldsNonce P c₁.1 o.kid s₁.share.place.val y) ∧
    (∃ r, HoldsSigner O 65 P L t₁ r ∧ ∃ o ∈ r.opened, ∃ n, ∃ y ∈ r.nonces n,
      HoldsBound O 65 P b₁.1 o.kid t₁.share.place.val y) ∧
    (∃ m, HoldsOpening O 65 P L o.1 m) ∧ (∃ m, HoldsKey O 65 P L k.1 m) ∧ (∃ m, HoldsSession P e.1 m) ∧ ∃ m, HoldsAsked O P a.1 m

/-- **An honest run.** The run passes on all seeds, salts, contexts and messages, for all outside calls whose seed ExpandA
expands and under which the list's identity keys sign. Such calls exist, with the real `H` and ExpandA and with keys that bind nothing. The
crate's Verify refuses the first key, which is all zeros. -/
def HonestRun : Prop :=
  (∀ (O : Oracles) (X : nilas.Ext) id seed lasting fresh salt salt' rnd (ctx M : Slice U8), Runs X O → ExpandsA O →
    Listed O id →
    ctx.val.length ≤ 255 → ctx.val.length + M.val.length + 2 ^ 14 ≤ Usize.max →
    Goes (@list.Group.new X pairList (arr 32#usize O.domain)) fun grp =>
      @Passes O X grp id seed lasting fresh salt salt' rnd ctx M) ∧
  ∃ O X id, Runs X O ∧ RealH O ∧ RealA O ∧ ExpandsA O ∧ Listed O id

end Refine.Nilas.Witness
