import Mathlib
/-!
The model of Appendix A: protocols with ideal cryptography, runs, disabling and the nodes' rules for relay.
Heights are those of the final chain, and blocks that are later replaced do not appear. What the party sends in answer to block `s` can be mined from block `s + 1` on.
-/
namespace Upgrade.Cover

/-- What a witness is made of. -/
inductive Item (Secret Key Msg : Type)
  | preimage (x : Secret)
  | signature (k : Key) (m : Msg)

/-- The events and the transactions (by txid) at each height. -/
structure Outline (Event Tx : Type) where
  events : ℕ → Set Event
  block : ℕ → Set Tx

/-- A protocol, as the one honest party sees it. -/
structure Protocol where
  (Event Tx Wit Secret Key Msg : Type)
  /-- The preimages and signatures in a witness. -/
  items : Wit → Set (Item Secret Key Msg)
  /-- The witness uses no ECC leaf. The witness of a transaction includes those of the inputs that pay its fee. -/
  pqc : Wit → Prop
  /-- The scripts accept the witness. A script reads only the transaction and the outputs that it spends. -/
  completes : Tx → Wit → Prop
  conflict : Tx → Tx → Prop
  /-- `ancestor p t`: `t` spends an output of `p` or of a descendant of `p`. -/
  ancestor : Tx → Tx → Prop
  /-- All that does not depend on witnesses: inputs exist and are unspent, locks have expired, and events come in order. -/
  consistent : Outline Event Tx → Prop
  /-- The preimages that the adversary must hold to cause an event. -/
  needs : Event → Set Secret
  /-- The party's keys. The adversary has all others. -/
  own : Key → Prop
  oneTime : Key → Prop
  /-- What the adversary is given off chain at a height. -/
  given : Outline Event Tx → ℕ → Set (Item Secret Key Msg)
  /-- What the party is given, learns or becomes able to sign at a height. It does not depend on the witnesses sent, so a
  stateful key, which is a family of one-time keys, does not run out by switching. -/
  gets : Outline Event Tx → ℕ → Set (Item Secret Key Msg)
  /-- The height of the event that calls for a transaction on which the party relies. -/
  called : Outline Event Tx → Tx → Option ℕ
  /-- The witness that the party sends when nothing is disabled. -/
  usual : Outline Event Tx → Tx → Wit
  /-- The witness that takes its place. -/
  backup : Outline Event Tx → Tx → Wit
  payout : Outline Event Tx → ℕ

variable {P : Protocol}

/-- The party can complete `t` with `w` unaided, at height `h`. -/
def Makes (o : Outline P.Event P.Tx) (h : ℕ) (t : P.Tx) (w : P.Wit) : Prop :=
  P.completes t w ∧ ∀ i ∈ P.items w, ∃ s ≤ h, i ∈ P.gets o s

/-- The transaction, or one that conflicts with it or with an ancestor, is in a block by height `h`. -/
def Settled (o : Outline P.Event P.Tx) (t : P.Tx) (h : ℕ) : Prop :=
  ∃ s ≤ h, ∃ t' ∈ o.block s, t' = t ∨ P.conflict t t' ∨ ∃ p, P.ancestor p t ∧ P.conflict p t'

/-- The transaction was called for below height `h` and is not settled there. -/
def Pending (o : Outline P.Event P.Tx) (t : P.Tx) (h : ℕ) : Prop :=
  (∃ e, P.called o t = some e ∧ e < h) ∧ ¬ Settled o t h

variable (P) in
/-- A run: the events, the blocks with their witnesses, and what the party sends in answer to each block. -/
structure Run where
  events : ℕ → Set P.Event
  mined : ℕ → P.Tx → P.Wit → Prop
  sent : ℕ → P.Tx → P.Wit → Prop

namespace Run
variable (r : Run P)

def outline : Outline P.Event P.Tx := ⟨r.events, fun h => {t | ∃ w, r.mined h t w}⟩

/-- The adversary has seen the item before block `h`. -/
def Seen (h : ℕ) (i : Item P.Secret P.Key P.Msg) : Prop :=
  (∃ s ≤ h, i ∈ P.given r.outline s) ∨ ∃ s < h, ∃ t w, r.sent s t w ∧ i ∈ P.items w

/-- The adversary can use the item in block `h`: it has seen it, or the key is its own,
or the key is a one-time key that has signed two messages. -/
def Has (h : ℕ) : Item P.Secret P.Key P.Msg → Prop
  | .preimage x => r.Seen h (.preimage x)
  | .signature k m => r.Seen h (.signature k m) ∨ ¬ P.own k ∨
      P.oneTime k ∧ ∃ m₁ m₂, m₁ ≠ m₂ ∧ r.Seen h (.signature k m₁) ∧ r.Seen h (.signature k m₂)

/-- The adversary can put `t` with `w` in block `h`, as far as witnesses go. -/
def Spends (h : ℕ) (t : P.Tx) (w : P.Wit) : Prop := P.completes t w ∧ ∀ i ∈ P.items w, r.Has h i

/-- The runs without disabling, whatever the delays. The adversary orders all transactions. -/
structure Legal : Prop where
  consistent : P.consistent r.outline
  caused : ∀ h, ∀ v ∈ r.events h, ∀ x ∈ P.needs v, r.Has h (.preimage x)
  valid : ∀ h t w, r.mined h t w → r.Spends h t w
  /-- The party learns every preimage in a block. -/
  learnt : ∀ h t w x, r.mined h t w → .preimage x ∈ P.items w → ∃ s ≤ h, .preimage x ∈ P.gets r.outline s
  /-- The party sends the usual witness at the event, or the backup then or later. -/
  sends : ∀ s t w, r.sent s t w → Makes r.outline s t w ∧ ∃ e, P.called r.outline t = some e ∧
    (s = e ∧ w = P.usual r.outline t ∨ e ≤ s ∧ w = P.backup r.outline t)
  answers : ∀ t e, P.called r.outline t = some e → ∃ w, r.sent e t w

/-- The party sends only usual witnesses. -/
def Unswitched : Prop := ∀ s t w, r.sent s t w → P.called r.outline t = some s ∧ w = P.usual r.outline t

end Run
variable (P)

/-- The party relies only on transactions that it can complete. -/
def Able : Prop :=
  ∀ r : Run P, r.Legal → ∀ t e, P.called r.outline t = some e → Makes r.outline e t (P.usual r.outline t)

/-- The party also relies, from no later, on the ancestors of such a transaction that are not settled. -/
structure Ordered : Prop where
  founded : WellFounded P.ancestor
  first : ∀ r : Run P, r.Legal → ∀ t e p, P.called r.outline t = some e → P.ancestor p t →
    Settled r.outline p e ∨ ∃ e' ≤ e, P.called r.outline p = some e'

/-- The cover condition. -/
structure Covered : Prop where
  unaided : ∀ r : Run P, r.Legal → ∀ t e, P.called r.outline t = some e →
    P.pqc (P.backup r.outline t) ∧ Makes r.outline e t (P.backup r.outline t)
  harmless : ∀ r : Run P, r.Legal → ∃ r' : Run P, r'.Legal ∧ r'.Unswitched ∧ r'.outline = r.outline

/-- Conditions on the backup witnesses that the party sends in a run. -/
structure Discreet (r : Run P) : Prop where
  /-- A preimage in the backup witness is in the usual one, or the adversary has it. -/
  preimages : ∀ s t x, r.sent s t (P.backup r.outline t) → .preimage x ∈ P.items (P.backup r.outline t) →
    .preimage x ∈ P.items (P.usual r.outline t) ∨ r.Seen s (.preimage x)
  /-- No one-time key signs two messages. -/
  once : ∀ h k m₁ m₂, P.own k → P.oneTime k → r.Seen h (.signature k m₁) → r.Seen h (.signature k m₂) → m₁ = m₂
  /-- The party's signature in a backup witness completes no other transaction. -/
  whole : ∀ s t k m t' w', r.sent s t (P.backup r.outline t) → .signature k m ∈ P.items (P.backup r.outline t) →
    P.own k → P.completes t' w' → .signature k m ∈ P.items w' → t' = t

/-- Without disabling, the party gets `x` if the transactions on which it relies take `Δ` blocks,
or `D` blocks for those pending at some one height. With `D = Δ`, all take `Δ` blocks. -/
def Guarantees (x Δ D : ℕ) : Prop :=
  ∀ r : Run P, r.Legal → r.Unswitched → ∀ h, (∀ t e, P.called r.outline t = some e →
    Settled r.outline t (e + Δ) ∨ Pending r.outline t h ∧ Settled r.outline t (e + D)) → x ≤ P.payout r.outline

/-- Only the party can make a first witness of the kind `K` for a transaction on which it relies. -/
def Alone (K : P.Wit → Prop) : Prop :=
  ∀ r : Run P, r.Legal → ∀ t e h w, P.called r.outline t = some e → K w → r.Spends h t w →
    ∃ s < h, ∃ w', r.sent s t w' ∧ K w'

/-- How ECC leaves are disabled: `c` is the last height up to which ECC spends are relayed and confirm, nodes hold them
for `lag` blocks more, they may let a PQC witness replace an ECC one, and ECC spends stay valid for `valid` blocks more.
At the heights in `shield`, nodes let no ECC spend outbid a PQC one. -/
structure Disabling where
  c : ℕ
  lag : ℕ
  replace : Prop
  valid : ℕ
  shield : ℕ → Prop

/-- From height `a` until they evict ECC spends, nodes shield PQC ones. -/
def Disabling.Shields (d : Disabling) (a : ℕ) : Prop := ∀ h, a ≤ h → h < d.c + d.lag → d.shield h

variable {P}

/-- The nodes. After the messages that answer block `h`, `t` stands with the witness `held h t`, if any. They hold it,
unless a conflicting spend has outbid it. Then `rival h t` is a witness of that spend, of a pending ancestor or of a
child that pays for it, and an ECC one if there is any. -/
structure Nodes (d : Disabling) (Δ : ℕ) (r : Run P) (held rival : ℕ → P.Tx → Option P.Wit) : Prop where
  /-- Anyone may have sent it. -/
  origin : ∀ h t w, held h t = some w → r.Spends (h + 1) t w
  /-- A witness is accepted unless it is disabled, another one is held, or an ancestor is missing. -/
  accept : ∀ h t w, r.sent h t w → P.pqc w ∨ h < d.c →
    Settled r.outline t h ∨ (∃ w', held h t = some w' ∧ (d.replace → P.pqc w → P.pqc w')) ∨
    ∃ p, P.ancestor p t ∧ ¬ Settled r.outline p h ∧ held h p = none
  /-- A witness stays until the transaction is settled, unless it is an ECC one that is evicted or replaced,
  the witness of an ancestor goes, or an ECC rival is evicted. -/
  keep : ∀ h t w, held h t = some w → held (h + 1) t = some w ∨ Settled r.outline t (h + 1) ∨
    ¬ P.pqc w ∧ (d.c + d.lag ≤ h + 1 ∨ d.replace ∧ ∃ w', held (h + 1) t = some w' ∧ P.pqc w') ∨
    (∃ p, P.ancestor p t ∧ ¬ Settled r.outline p (h + 1) ∧ held (h + 1) p ≠ held h p) ∨
    ∃ w', rival h t = some w' ∧ ¬ P.pqc w' ∧ d.c + d.lag ≤ h + 1
  evict : ∀ h t w, held h t = some w → d.c + d.lag ≤ h → P.pqc w
  /-- Anyone may have sent a rival, which can also be the same transaction brought back after a conflicting one.
  It is evicted like any spend, and a shield keeps it from outbidding a PQC witness with an ECC one. -/
  rivals : ∀ h t w, rival h t = some w → (∃ t', r.Spends (h + 1) t' w) ∧
    (d.c + d.lag ≤ h ∨ d.shield h ∧ (∃ w', held h t = some w' ∧ P.pqc w') → P.pqc w)
  /-- A transaction that is called for settles once one witness has stood for `Δ` blocks that may all contain it
  and its rivals, and the same holds of each ancestor until it is settled. -/
  confirm : ∀ t e s w, P.called r.outline t = some e → e ≤ s → held s t = some w →
    (∀ h, s ≤ h → h < s + Δ → held h t = some w) → P.pqc w ∨ s + Δ ≤ d.c →
    (∀ h w', s ≤ h → h < s + Δ → rival h t = some w' → P.pqc w' ∨ s + Δ ≤ d.c) →
    (∀ p, P.ancestor p t → ∃ w', ∀ h, s ≤ h → h < s + Δ → Settled r.outline p h ∨ held h p = some w' ∧
      (P.pqc w' ∨ h < d.c) ∧ ∀ v, rival h p = some v → P.pqc v ∨ Settled r.outline p d.c) → Settled r.outline t (s + Δ)

/-- The party switches at height `b`. It answers events from there on with backup witnesses, and at `b` sends again what is
pending and may miss the cutoff. Where it cannot make a PQC backup, it has only the usual witness. -/
def Switches (d : Disabling) (Δ b : ℕ) (r : Run P) : Prop :=
  ∀ s t w, r.sent s t w ↔ ∃ e, P.called r.outline t = some e ∧
    let can := P.pqc (P.backup r.outline t) ∧ Makes r.outline s t (P.backup r.outline t)
    (s = e ∧ (e < b ∨ ¬ can) ∧ w = P.usual r.outline t ∨
      (s = e ∧ b ≤ e ∨ s = b ∧ Pending r.outline t b ∧ d.c < e + Δ) ∧ can ∧ w = P.backup r.outline t)

/-- The runs under disabling. -/
structure Disabled (d : Disabling) (Δ b : ℕ) (r : Run P) : Prop where
  legal : r.Legal
  cutoff : ∀ h t w, r.mined h t w → d.c + d.valid < h → P.pqc w
  nodes : ∃ held rival, Nodes d Δ r held rival
  switches : Switches d Δ b r

variable (P) in
/-- The party gets `x` under disabling, if it switches at height `b`. -/
def Safe (x : ℕ) (d : Disabling) (Δ b : ℕ) : Prop := ∀ r : Run P, Disabled d Δ b r → x ≤ P.payout r.outline

end Upgrade.Cover
