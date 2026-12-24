import Gyre.Party.Statement.Coordinator
import Gyre.Party.Statement.Game
import Gyre.Party.Statement.Held
import Gyre.Party.Statement.Stored
import Refine.Gyre.Statement.Records
import Refine.Mldsa.Statement.Listed
import Rust.Gyre.Funs
/-! # The parties of the crate are those of `Gyre.Party`

Each claim holds for all oracles that the calls out of the code answer by, on 64-bit words, and for all bytes that come in. A
relation `R` ties a Rust member to a member of the specification. Each call keeps it, and returns exactly what the
specification returns, so all later results agree too. -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Common gyre Rust
open _root_.Gyre

def outcome {α β : Type} (f : α → β) : core.result.Result α message.Abort → Except Party.Abort β
  | .Ok a => .ok (f a)
  | .Err e => .error (abort e)
/-- What a caller passes whose store holds a whole share under the link seed, or no entry. An empty entry is damaged. -/
def heldAs : Option task.Share → task.Held task.Share
  | none => .Nothing
  | some s => .Whole s
variable [Ext] (O : Party.Oracles)
/-- An approval under the record of the member's own task. -/
def approveOwn (x : member.Member) (context m : Slice U8) : Result (Bool × member.Member) := do
  let record ← task.Committee.name x.task.committee
  online.Member.approve x record context m
/-- The calls on a member keep `R`. Its flag is off for a member that the coordinator replays, which holds no key and is driven
with no identity. The code joins and steps as `joinOwn` and `stepOwn` do, which agree with the calls of the games on a share under its own
link seed and under the identity that the task lists. Damaged bytes under the link seed give no member and no share, and the member
drops the fresh share that it kept. An approval gives false in two cases: under another record than the task's it changes nothing, and on a
context above 255 bytes it withdraws the last approval. -/
structure Simulates (R : Bool → member.Member → Party.Member → Prop) : Prop where
  join : ∀ me task m i link share held fresh, TaskIs task m → Option.Rel ShareIs share held →
    member.Member.join me task i link (heldAs share) fresh ⦃ r => Option.Rel (fun a b => R true a.1 b.1 ∧ bytes a.2.val = b.2) r
      (Party.joinOwn O (identity me []) m i.val (bytes link.val) held (bytes fresh.val)) ⦄
  replay : ∀ task m (i : U32) shape B seed (d : deal.Dealing) (D : Party.Dealing) received, TaskIs task m → m.Valid O →
    BatchIs shape B → (∃ b, Party.batchOf O m b = some B) → i.val ∈ B.listed → bytes d.header.val = D.header →
    Holds d.own.val D.own → D.own.length = B.len → received.val.length ≤ 128 →
    d.links.val.map (bytes ·.val) = B.listed.map (O.dealtKey (bytes seed.val) B.sid i.val) →
    member.Member.replay task i shape seed d received ⦃ x =>
      R false x (Party.replayed m i.val B (bytes seed.val) D (received.val.map (bytes ·.val))) ⦄
  step : ∀ keyed x y me (b : Slice U8), R keyed x y → (keyed = false → me = none) → member.Member.step x me b ⦃ r x' =>
    let s := y.stepOwn O H E Ends (me.map (identity · [])) (bytes b.val)
    outcome (bytes ·.val) r = s.1 ∧ R keyed x' s.2 ⦄
  record : ∀ keyed x y, R keyed x y → task.Committee.name x.task.committee ⦃ r => bytes r.val = y.task.who.name O ⦄
  approve : ∀ keyed x y record (context m : Slice U8), R keyed x y → m.val.length < 2 ^ 62 →
    online.Member.approve x record context m ⦃ ok x' => (bytes record.val = y.task.who.name O → (ok = true ↔ context.val.length ≤ 255) ∧
      R keyed x' (y.approve O (bytes context.val) (bytes m.val))) ∧ (bytes record.val ≠ y.task.who.name O → ok = false ∧ x' = x) ⦄
  take : ∀ keyed x y share held, R keyed x y → Option.Rel ShareIs share held → online.Member.take_share x (heldAs share) ⦃ r x' =>
    Option.Rel (fun a b => ShareIs a.1 b.1 ∧ bytes a.2.val = b.2) r (y.takeShare held).1 ∧ R keyed x' (y.takeShare held).2 ⦄
  damaged : (∀ me task i link fresh, member.Member.join me task i link .Damaged fresh ⦃ r => r = none ⦄) ∧
    ∀ keyed x y, R keyed x y → online.Member.take_share x .Damaged ⦃ r x' => r = none ∧ R keyed x' { y with stored := none } ⦄
/-- **Members.** -/
def Members : Prop := ∃ R, Simulates O R
/-- **Newcomers**, the rule for erasing an old share, the test of certificates, and the test of a proof of a move, which takes no share. -/
def Newcomers : Prop := ∀ task m, TaskIs task m →
  (∀ me i link held h (b : Slice U8) fresh, Option.Rel ShareIs held h → newcomer.receive me task i link (heldAs held) b fresh ⦃ r =>
    ∃ s, Party.Receives O (identity me (bytes fresh.val)) m i.val (bytes link.val) h (bytes b.val) s ∧
      match r, s with
      | .Ok a, .ok c => ShareIs a.1 c.1 ∧ bytes a.2.val = c.2
      | .Err e, .error e' => abort e = e'
      | _, _ => False ⦄) ∧
  (∀ share s (b : Slice U8), ShareIs share s → newcomer.may_erase share task b ⦃ r => r = true ↔ Party.MayErase O s m (bytes b.val) ⦄) ∧
  (∀ share s c (b : Slice U8), ShareIs share s → Small c → newcomer.may_erase_abandoned share c task b ⦃ r =>
    r = true ↔ Party.MayEraseAbandoned O s (committee c) m (bytes b.val) ⦄) ∧
  (∀ sharing s (b : Slice U8), SharingIs sharing s → gyre.task.certified task sharing b ⦃ r =>
    r = true ↔ m.Certified O s (PK.of (s.rho, E s.rho) s.t).encode (bytes b.val) ⦄) ∧
  (∀ me i link b fresh, newcomer.receive me task i link .Damaged b fresh ⦃ r => r = .Err .NotApproved ⦄) ∧
  ∀ b : Slice U8, newcomer.moved task b ⦃ r => r = true ↔ Party.Moved O m (bytes b.val) ⦄
/-- The counts are in range and each identity key has its length. -/
def Sized (c : Party.Committee) : Prop := 1 ≤ c.f ∧ 2 * c.f + 1 ≤ c.T ∧ c.T ≤ c.keys.length ∧ c.keys.length ≤ 128 ∧ ∀ k ∈ c.keys, k.length = 2592
/-- The record is `Sized` and has one link entry of full length for each identity key. No signature is tested. -/
def Nameable (c : Party.Committee) : Prop := Sized c ∧ c.links.length = c.keys.length ∧ ∀ l ∈ c.links, l.length = 6195
/-- **Records**: identities, link keys, stored shares, the message representative `μ`, the texts that callers sign, what a store holds
under a link seed, the fields of a key, and names and link keys on any record. A list with a blank identity key has no purpose. A host's `sign` gives zeros under a context that starts
with gyre/. That no caller outside the crate writes the fields of a key or, without the feature `testing`, reaches `sign_under` is a rule
of Rust's compiler, which the translation does not show. -/
def Records : Prop :=
  (∀ seed, task.Identity.new seed ⦃ r => r.map (fun me => (bytes me.public.val, bytes me.secret.val, bytes me.coins.val)) =
    (Fips204.keyGen Fips204.ml87 Fips204.real Mldsa.used ((bytes seed.val).take 32)).map fun k => (k.1, k.2, (bytes seed.val).drop 32) ⦄) ∧
  (∀ me (context : Slice U8) what fresh (s : String), bytes context.val = Party.text s →
    let σ := (identity me (bytes fresh.val)).sign O s (bytes what.val)
    task.Identity.sign_under me context what fresh ⦃ r => bytes r.val = σ ⦄ ∧ task.Identity.sign me context what fresh ⦃ r =>
      bytes r.val = if Party.text "gyre/" <+: Party.text s then Party.zeros 4627 else σ ⦄) ∧
  (∀ me link purpose fresh, transport.link_record me link purpose fresh ⦃ r =>
    bytes r.val = Party.linkRecord O (identity me (bytes fresh.val)) (bytes link.val) (bytes purpose.val) ⦄) ∧
  (∀ c, Small c → task.Committee.purpose c ⦃ r => (r.isSome ↔ Sized (committee c) ∧ ∀ k ∈ (committee c).keys, Mldsa.Filled Fips204.ml87 k) ∧
      ∀ d ∈ r, bytes d.val = (committee c).purpose O ⦄ ∧
    task.Committee.valid c ⦃ r => r = true ↔ (committee c).Valid O ⦄ ∧
    ((committee c).Valid O → task.Committee.name c ⦃ r => bytes r.val = (committee c).name O ⦄)) ∧
  (∀ s m, ShareIs s m → task.Share.to_bytes s ⦃ r => bytes r.val.val = m.stored O ⦄) ∧
  (∀ b : Slice U8, task.Share.from_bytes b ⦃ r => match r with
    | some s => ∃ m, ShareIs s m ∧ m.stored O = bytes b.val ∧ m.party < 256
    | none => ∀ m : Party.Share, m.stored O = bytes b.val → m.party < 256 → m.committee.length = 64 → m.sharing.name.length = 64 →
        m.link.length = 64 → ¬ Ends m.sharing.rho ⦄) ∧
  (∀ (context m : Slice U8), m.val.length < 2 ^ 62 → online.request context m ⦃ r => r.map (bytes ·.val) =
    if context.val.length ≤ 255 then some (Party.formatted (bytes context.val) (bytes m.val)) else none ⦄) ∧
  (∀ key rho t (context m : Slice U8), KeyIs key rho t →
    let mu (M : Bytes) := take 64 (H (take 64 (H (PK.of (rho, E rho) t).encode) ++ M))
    online.mu_of key m ⦃ r => bytes r.val = mu (bytes m.val) ⦄ ∧ finish.Key.mu key context m ⦃ r => r.map (bytes ·.val) =
      if context.val.length ≤ 255 then some (mu (Party.formatted (bytes context.val) (bytes m.val))) else none ⦄) ∧
  (∀ me record key rho t (context m : Slice U8) fresh, KeyIs key rho t → m.val.length < 2 ^ 62 →
    online.approval me record key context m fresh ⦃ r => r.map (bytes ·.val) = if context.val.length ≤ 255 then
      some ((identity me (bytes fresh.val)).sign O "gyre/approval"
        (O.digest 21 (bytes record.val ++ Party.keyName O rho t ++ Party.formatted (bytes context.val) (bytes m.val)))) else none ⦄) ∧
  (task.HeldShare.read none ⦃ r => r = .Nothing ⦄ ∧
    (∀ b, task.Share.from_bytes b ⦃ s => task.HeldShare.read (some b) ⦃ r => r = s.elim .Damaged .Whole ⦄ ⦄) ∧
    ∀ h, task.HeldShare.as_ref h ⦃ r => r = h ⦄) ∧
  (∀ k, finish.Key.impl.rho k ⦃ r => r = k.rho ⦄ ∧ finish.Key.impl.t k ⦃ r => r.val = k.t.val ⦄ ∧
    finish.Key.impl.encoded k ⦃ r => r.val = k.encoded.val ⦄ ∧ finish.Key.impl.stock k ⦃ r => r = k.stock ⦄) ∧
  ∀ c, task.Committee.name c ⦃ r => (Nameable (committee c) → bytes r.val = (committee c).name O) ∧
      (¬ Nameable (committee c) → bytes r.val = Party.zeros 64) ⦄ ∧
    ∀ i, task.Committee.link_key c i ⦃ r => bytes r.val =
      if 1 ≤ i.val ∧ ((committee c).links.getD (i.val - 1) []).length = 6195 then (committee c).linkKey i.val else [] ⦄
end Refine.Gyre
