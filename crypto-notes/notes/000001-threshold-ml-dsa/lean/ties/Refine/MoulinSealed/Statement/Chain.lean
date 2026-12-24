import Refine.MoulinSealed.Statement.Party
/-! # The claims on the coordinator's side of the layer

The model has no coordinator, so the calls follow the short specification below. Two claims give it a meaning in the model's terms:
what parties seal opens, and what the coordinator wraps passes the outer tests. -/
noncomputable section
namespace Refine.MoulinSealed
open Rust hiding le
open Classical Common MoulinMajority MoulinMajority.Sealed Refine.Moulin Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP moulin_majority
variable {G : Setup} (R : Reading G)
abbrev Heard := Slice (Option Octets)

/-- The group g holds the old parties and then the new ones, in rising order. -/
structure Lists (g : group.Group) (olds news : List (Party G)) : Prop where
  rising : (olds ++ news).Pairwise (· < ·)
  few : (olds ++ news).length ≤ 256
  old : nats g.old.val = olds.map G.point
  new : g.new.val = news.length ∧ nats g.joining.val = news.map G.point
  number : (∀ j ∈ olds, R.number j = G.point j) ∧ ∀ j ∈ news, R.number j = G.point j + 128
/-- The entry at the place of party j is its message w j, of any length that a slice can have. A missing entry is silence. -/
def Hears (L : List (Party G)) (ms : Heard) (w : Party G → Option Bytes) : Prop :=
  ∀ (p : ℕ) j, L[p]? = some j → w j = (ms.val[p]?).join.map (fun x : Octets => bytes x.val) ∧ ∀ m ∈ w j, m.length < 2 ^ 63
/-- The places in l are those of the parties in e. -/
def Marks (L : List (Party G)) (l : Slice Usize) (e : Finset (Party G)) : Prop := ∀ (p : ℕ) j, L[p]? = some j → (j ∈ e ↔ p ∈ nats l.val)
structure Found where (cheaters : List ℕ := []) (disputes : List (ℕ × ℕ) := []) (silent : List ℕ := [])
def FoundIs (f : select.Findings) (x : Found) : Prop :=
  nats f.cheaters.val = x.cheaters ∧ f.disputes.val.map (fun p => (p.1.val, p.2.val)) = x.disputes ∧ nats f.silent.val = x.silent ∧ f.misfit = none
/-- A complaint is one byte that names another party of the set. -/
def blamed (set : List ℕ) (own : ℕ) : Bytes → Option ℕ | [b] => if b.val ≠ own ∧ b.val ∈ set then some b.val else none | _ => none
/-- Silence, complaints and messages that are too short, among the parties A. -/
def lacks (set : List ℕ) (A : List (Party G)) (w : Party G → Option Bytes) (least : Party G → ℕ) : Found where
  cheaters := (A.filter fun j => ∃ m ∈ w j, blamed set (G.point j) m = none ∧ m.length < least j).map G.point
  disputes := A.filterMap fun j => ((w j).bind (blamed set (G.point j))).map (G.point j, ·)
  silent := (A.filter (w · = none)).map G.point
/-- The answers of the parties A to handed tags: silence, a complaint, or another message, which names its sender. -/
def answers (set : List ℕ) (A : List (Party G)) (w : Party G → Option Bytes) : Found :=
  { lacks set A w 0 with cheaters := (A.filter fun j => ∃ m ∈ w j, blamed set (G.point j) m = none).map G.point }
/-- The whole stream at the input of a cover. The model's point holds its first 2^25 bytes. -/
def veil (l : Label) (sum : Mark) (v : Dig) (j : Party G) : ℕ → Fin 256 := R.X.core.g (label (coverLabel l)) (encode [List.ofFn sum, List.ofFn v, R.num j])
/-- Piece k of n bytes. -/
def piece (n k : ℕ) (y : Bytes) : Bytes := (y.drop (n * k)).take n
section
variable (l : Label) (v : Dig) (A : List (Party G)) (e : Finset (Party G)) (w : Party G → Option Bytes) (j : Party G)
/-- The tags for j, by sender. Each sender lists its tags in the order of the other parties. -/
def tagsFor : List Bytes := let r := A.idxOf j
  ((List.range A.length).filter (· ≠ r)).map fun s => piece 48 (if r < s then r else r - 1) ((A[s]?.bind w).getD [])
def sumFor : Mark := total ((tagsFor A w j).map (fix 48))
/-- The bytes before the stream: tags, and in a last message their hashes. -/
def head : ℕ := (if j ∈ e then 112 else 48) * (A.length - 1)
def body : Bytes := (((w j).getD []).drop (head A e j)).mapIdx fun k b => b ^^^ veil R l (sumFor A w j) v j k
def Shut : Prop := (body R l v A e w j).take 48 ≠ List.replicate 48 0
/-- The tag that a has sent for j. -/
def sent (a : Party G) : Mark := fix 48 ((tagsFor A w j).getD ((A.erase j).idxOf a) [])
/-- The senders whose tag for j misses the hash that j lists. -/
def missed : List (Party G) := (((A.erase j).zipIdx.filter fun x => List.ofFn (R.point (.markHash v x.1 j (fix 48 ((tagsFor A w j).getD x.2 [])))) ≠
  piece 64 x.2 (((w j).getD []).drop (48 * (A.length - 1)))).map (·.1))
end
inductive Opening (G : Setup) | found (x : Found) | hand (h : Party G → Bytes) | opened (m : Party G → Option Bytes) (sums : Party G → Bytes)
/-- The messages w of the parties A on the hash v, where those in e get no reply. A last message that stays shut gives disputes, or names
its sender. Another one gets its tags handed back. -/
def opening (l : Label) (v : Dig) (set : List ℕ) (A : List (Party G)) (e : Finset (Party G)) (w : Party G → Option Bytes) : Opening G :=
  let x := lacks set A w (head A e · + 48)
  let ends := A.filter fun j => Shut R l v A e w j ∧ j ∈ e
  let y : Found := { cheaters := (ends.filter (missed R v A w · = [])).map G.point
                     disputes := ends.flatMap fun j => (missed R v A w j).map fun a => (G.point j, G.point a) }
  if x ≠ {} then .found x else if y ≠ {} then .found y
  else if ∃ j ∈ A, Shut R l v A e w j then .hand fun j => if j ∈ A ∧ Shut R l v A e w j then (tagsFor A w j).flatten else []
  else .opened (fun j => if j ∈ A then some ((body R l v A e w j).drop 48) else none) fun j => if j ∈ A then List.ofFn (sumFor A w j) else []
def Shows (L : List (Party G)) (v : alloc.vec.Vec (Option Octets)) (m : Party G → Option Bytes) : Prop := v.val.map (·.map (bytes ·.val)) = L.map m
/-- The result of an opening, by place. -/
def Gives (L : List (Party G)) (r : core.result.Result sealed.chain.Opened sealed.chain.Stop) : Opening G → Prop
  | .found x => ∃ f, r = .Err (.Failed (.Found f)) ∧ FoundIs f x
  | .hand h => ∃ v, r = .Err (.Hand v) ∧ owned v.val = L.map h
  | .opened m sums => ∃ o, r = .Ok o ∧ Shows L o.messages m ∧ owned o.sums.val = L.map sums
/-- The parties whose messages are due in a round. -/
def senders (g : group.Group) (round : ℕ) (olds news : List (Party G)) : List (Party G) := if g.kind = .Reshare ∧ 7 ≤ round then news else olds ++ news
/-- The hashes of private parts. -/
def hashes (parts : List Bytes) : Bytes := parts.flatMap fun y => List.ofFn (first 64 (R.X.gOf "private" [y]))
def none' : sealed.chain.Opened := ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩
/-- The round ends as the inner value q says, with the reply wrapped. A ready batch takes the hash of the layer. -/
def Turns {P : Type} (s : sealed.chain.Preparing P) (o : sealed.chain.Opened)
    (q : core.result.Result (coordinator.Turn sign.Batch) coordinator.Failure × coordinator.Preparing P)
    (r : Result (core.result.Result (coordinator.Turn sign.Batch) sealed.chain.Stop × sealed.chain.Preparing P)) : Prop := letI := R.X.ext
  match q.1 with
  | .Err f => r = .ok (.Err (.Failed f), { s with inner := q.2, ended := true })
  | .Ok (.Reply y) => ∀ z, s.chain.wrap q.2.follower.early.ch.session o y = .ok z → r = .ok (.Ok (.Reply z.1), ⟨q.2, z.2, false⟩)
  | .Ok (.Done b y) => ∀ z, s.chain.wrap q.2.follower.early.ch.session o y = .ok z →
      r = .ok (.Ok (.Done (if z.2.on then { b with ch := { b.ch with view := z.2.view } } else b) z.1), ⟨q.2, z.2, true⟩)
/-- The same in key generation and resharing. The new sharing takes the hash before the last round as its name. -/
def Keys (s : sealed.chain.Keying) (o : sealed.chain.Opened) (q : Outcome (coordinator.Turn committee.Shared) × coordinator.Keying)
    (r : Result (Outcome (coordinator.Turn committee.Shared) × sealed.chain.Keying)) : Prop := letI := R.X.ext
  let id := match q.2 with | .KeyGen f => f.ch.session | .Reshare f => f.ch.session | _ => s.session
  match q.1 with
  | .Err a => r = .ok (.Err a, { s with inner := q.2 })
  | .Ok (.Reply y) => ∀ z, s.chain.wrap id o y = .ok z → r = .ok (.Ok (.Reply z.1), ⟨q.2, s.group, id, z.2⟩)
  | .Ok (.Done x y) => ∀ z, s.chain.wrap id o y = .ok z →
      r = .ok (.Ok (.Done (if s.chain.on then { x with «name» := s.chain.view } else x) z.1), ⟨q.2, s.group, id, z.2⟩)

structure ChainClaim : Prop where
  /-- The whole stream starts with the model's point. -/
  covers : ∀ l sum v j (k : Fin (2 ^ 25)), veil R l sum v j k = R.point (.cover l sum v j) k
  /-- The opening of the messages of a round follows the specification on all messages. -/
  opens : letI := R.X.ext; ∀ (c : sealed.chain.Chain) g olds news (set last : Slice _) e ms w, Lists R g olds news → Hears (olds ++ news) ms w →
    Marks (olds ++ news) last e → senders g c.round.val olds news ≠ [] →
    c.open g set last ms ⦃ r => Gives (olds ++ news) r (opening R .view (digest c.view) (nats set.val) (senders g c.round.val olds news) e w) ⦄
  /-- Disclosures are last messages of all parties under the tags on failed. -/
  failed : letI := R.X.ext; ∀ (c : sealed.chain.Chain) g olds news session ms w, Lists R g olds news → Hears (olds ++ news) ms w →
    olds ++ news ≠ [] → c.on = true →
    c.open_failed g session ms ⦃ r => match opening R .failed (digest session) (olds.map G.point) (olds ++ news) (olds ++ news).toFinset w with
      | .found x => ∃ f, r = .Err f ∧ FoundIs f x | .hand _ => False | .opened m _ => ∃ v, r = .Ok v ∧ Shows (olds ++ news) v m ⦄
  /-- In key generation and resharing each failure is the abort Missing. The old parties send their last message in round 6. -/
  keying : letI := R.X.ext; ∀ (c : sealed.chain.Chain) g olds news ms w, Lists R g olds news → Hears (olds ++ news) ms w →
    senders g c.round.val olds news ≠ [] → c.open_keying g ms ⦃ r =>
      match opening R .view (digest c.view) [] (senders g c.round.val olds news) (if news ≠ [] ∧ c.round.val = 6 then olds.toFinset else ∅) w with
      | .opened m sums => ∃ o, r = .Ok o ∧ Shows (olds ++ news) o.messages m ∧ owned o.sums.val = (olds ++ news).map sums | _ => r = .Err .Missing ⦄
  /-- Each private part gets its sum and then the hashes of all parts, and the hash moves on. -/
  wrap : letI := R.X.ext; ∀ (c : sealed.chain.Chain) session o (y : wire.Reply), c.on = true → c.round.val < 2 ^ 32 → y.private.val ≠ [] →
    y.private.val.length ≤ 256 → (∀ x ∈ y.private.val, x.val.length < 2 ^ 60) → (∀ x ∈ o.sums.val, x.val.length < 2 ^ 60) →
    let parts := (owned y.private.val).mapIdx fun p x => x ++ (owned o.sums.val).getD p []
    c.wrap session o y ⦃ r => r.1.common = y.common ∧ owned r.1.private.val = parts.map (· ++ hashes R parts) ∧
      r.2.on = true ∧ r.2.round.val = c.round.val + 1 ∧
      digest r.2.view = R.X.hashOf "view" [bytes (if c.round.val = 1 then session else c.view).val, bytes y.common.val, hashes R parts] ⦄
  /-- With the layer off, replies and disclosures pass through. -/
  off : letI := R.X.ext; ∀ (c : sealed.chain.Chain), c.on = false → (∀ session o y, c.wrap session o y = .ok (y, c)) ∧ c.encrypts = .ok false ∧
    ∀ g session ms, c.open_failed g session ms ⦃ r => ∃ v, r = .Ok v ∧ v.val = ms.val ⦄
  /-- Each party that got its tags answers with a complaint, is silent, or is named. -/
  handed : letI := R.X.ext; ∀ g olds news (set : Slice U8) (hand : Slice Octets) (h : Party G → Bytes) ms w, Lists R g olds news → Hears (olds ++ news) ms w →
    owned hand.val = (olds ++ news).map h → sealed.chain.handed g set hand ms ⦃ f => FoundIs f (answers (nats set.val) ((olds ++ news).filter (h · ≠ [])) w) ⦄
  /-- The parties that hold no output send their last message at the commit point. -/
  leaving : letI := R.X.ext; ∀ (P : Type) I (s : sealed.chain.Preparing P) olds news, let g := s.inner.follower.early.ch.group; Lists R g olds news →
    sealed.chain.Preparing.leaving I s ⦃ r => nats r.val = if s.inner.follower.stage matches .Early _ then [] else
      (List.range (olds ++ news).length).filter (· ∉ nats g.holders.val) ⦄
  /-- A round of a batch opens the messages from round 3 on, runs the inner round and wraps its reply. No round follows a stop or the result. -/
  batch : letI := R.X.ext; ∀ (P : Type) I (s : sealed.chain.Preparing P) ms, let r := sealed.chain.Preparing.round I s ms
    (s.ended = true → r = .ok (.Err (.Failed (.Abort .OutOfTurn)), s)) ∧ (s.ended = false →
      if s.chain.on = true ∧ 3 ≤ s.chain.round.val then ∀ last o, sealed.chain.Preparing.leaving I s = .ok last →
        s.chain.open s.inner.follower.early.ch.group s.inner.task.group.old.deref last.deref ms = .ok o → match o with
          | .Err stop => r = .ok (.Err stop, { s with ended := true })
          | .Ok o => ∀ q, coordinator.Preparing.round I s.inner o.messages.deref = .ok q → Turns R s o q r
      else ∀ q, coordinator.Preparing.round I s.inner ms = .ok q → Turns R s none' q r)
  /-- The inner identification reads the opened disclosures. -/
  identify : letI := R.X.ext; ∀ (P : Type) I (s : sealed.chain.Preparing P) ms o,
    s.chain.open_failed s.inner.task.group s.inner.follower.early.ch.session ms = .ok o →
    sealed.chain.Preparing.identify I s ms = match o with | .Ok v => identify.Preparing.identify I s.inner v.deref | .Err f => .ok f
  /-- The same rounds in key generation and resharing. -/
  keys : letI := R.X.ext; ∀ (s : sealed.chain.Keying) ms, let r := s.round ms
    if s.chain.on = true ∧ 3 ≤ s.chain.round.val then ∀ o, s.chain.open_keying s.group ms = .ok o → match o with
      | .Err a => r = .ok (.Err a, { s with inner := .Ended })
      | .Ok o => ∀ q, s.inner.round o.messages.deref = .ok q → Keys R s o q r
    else ∀ q, s.inner.round ms = .ok q → Keys R s none' q r
  /-- The messages after the last reply are last messages of all holders. -/
  last : letI := R.X.ext; ∀ (P : Type) I (s : sealed.chain.Preparing P) ms olds o, let g := s.inner.follower.early.ch.group
    s.chain.on = true → g.olds = .ok olds → s.chain.open g s.inner.task.group.old.deref olds.deref ms = .ok o →
    sealed.chain.Preparing.open_last I s ms ⦃ r => match o with
      | .Ok x => r = .Ok x.messages | .Err (.Failed (.Found f)) => r = .Err f | _ => ∃ f, r = .Err f ∧ FoundIs f {} ⦄
  /-- A session starts on the sealed task if the layer is on, in round 1. -/
  starts : letI := R.X.ext; ∀ (on : Bool), let form (t t' : committee.Task) := if on then sealed.sealed_task t = .ok t' else t' = t
    let fresh (c : sealed.chain.Chain) := c.on = on ∧ c.round.val = 1
    (∀ (P : Type) (I : prepare.Program P) x t t' z q, form t t' → coordinator.Preparing.start_on I x t' z = .ok q →
      sealed.chain.Preparing.start I x t z on ⦃ r => r.1.inner = q.1 ∧ r.2 = q.2 ∧ fresh r.1.chain ∧ r.1.ended = false ⦄) ∧
    (∀ c f t t' y, keygen.KeyGen.follow c = .ok f → committee.Task.keygen c = .ok t →
      (if on then sealed.sealed_task t = .ok t' else t' = f.task) → t'.write = .ok y →
      sealed.chain.Keying.keygen c on ⦃ r => r.1.inner = .KeyGen { f with task := t' } ∧ r.1.group = f.ch.group ∧ r.2 = y ∧ fresh r.1.chain ⦄) ∧
    ∀ x set c t t' f y, committee.Task.reshare x set c = .ok (some t) → form t t' → reshare.Reshare.follow t' x c = .ok f → t'.write = .ok y →
      sealed.chain.Keying.reshare x set c on ⦃ r => ∃ s, r = some (s, y) ∧ s.inner = .Reshare f ∧ s.group = t'.group ∧ fresh s.chain ⦄
  /-- Messages that the parties of s seal under shared pair keys open to their inner messages, with the sums that they expect. -/
  honest : ∀ l v set (s e : Finset (Party G)) (K : Party G → Party G → Dig) (hedge : Party G → Dig) (m : Party G → Bytes) w, (∀ a b, K a b = K b a) →
    (∀ j ∈ s, 48 + (m j).length ≤ 2 ^ 25) → (∀ j ∈ s, w j = some (closedBytes (R.asks j (K j) (hedge j) (.close l v s (decide (j ∈ e)) (m j))))) →
    opening R l v set (s.sort (· ≤ ·)) e w = .opened (fun j => if j ∈ s then some (m j) else none) fun j =>
      if j ∈ s then List.ofFn (total ((others s j).map fun a => R.point (.keyed (K j a) (.mark l a j v)))) else []
  /-- A framed reply with its sum and the hashes of all parts passes the outer tests of its reader. -/
  passes : ∀ i keys hedge (common : Bytes) (own : Party G → Bytes) (sum : Party G → Option Mark) handed tags,
    common.length < 2 ^ 32 → R.own handed tags = own i →
    let inner := le 4 common.length ++ common ++ own i; let list := hashes R (R.listed.map fun j => own j ++ (sum j).elim [] List.ofFn)
    Tested R i keys hedge (sum i) (inner ++ (sum i).elim [] List.ofFn ++ list) (.inr (inner, list))
  /-- Beside parties that deviate, findings spare the parties H that seal by the model, unless a false tag has the hash of a true one.
  Handed tags hold a false one, and none from H. -/
  spares : ∀ l v set (s e H : Finset (Party G)) (K : Party G → Party G → Dig) (hedge : Party G → Dig) (m : Party G → Bytes) w, H ⊆ s →
    (∀ a ∈ H, ∀ b ∈ H, K a b = K b a) → (∀ j ∈ H, 48 + (m j).length ≤ 2 ^ 25) →
    (∀ j ∈ H, w j = some (closedBytes (R.asks j (K j) (hedge j) (.close l v s (decide (j ∈ e)) (m j))))) →
    let got (a j) := sent (s.sort (· ≤ ·)) w j a; let due (a j) : Mark := R.point (.keyed (K j a) (.mark l a j v))
    let other (p : ℕ) := ∃ c ∈ s \ H, p = G.point c
    match opening R l v set (s.sort (· ≤ ·)) e w with
    | .found x => (∀ p ∈ x.silent, other p) ∧ (∀ p ∈ x.disputes, other p.1 ∨ other p.2) ∧ ∀ p ∈ x.cheaters, other p ∨
        ∃ j ∈ H, p = G.point j ∧ ∃ a ∈ others s j, got a j ≠ due a j ∧ R.point (.markHash v a j (got a j)) = R.point (.markHash v a j (due a j))
    | .hand h => ∀ j ∈ H, h j = [] ∨ h j = (others s j).flatMap (fun a => List.ofFn (got a j)) ∧ (∃ a ∈ others s j, got a j ≠ due a j) ∧
        ∀ a ∈ others s j, a ∈ H → got a j = due a j
    | .opened shown sums => ∀ j ∈ H, sums j = List.ofFn (total ((others s j).map (due · j))) → shown j = some (m j)
  /-- The bytes of a wrapped reply for party i pass its outer tests, and the coordinator's hash reads the common part and the list that i reads. -/
  meets : letI := R.X.ext; ∀ (c : sealed.chain.Chain) session o (y : wire.Reply) (p : Usize) i keys hedge (own : Party G → Bytes) (sum : Party G → Option Mark)
    handed tags, c.on = true → c.round.val < 2 ^ 32 → R.listed.length ≤ 256 → R.listed[p.val]? = some i → y.common.val.length < 2 ^ 32 →
    owned y.private.val = R.listed.map own → (∀ j ∈ R.listed, (own j).length < 2 ^ 60) → (∀ x ∈ o.sums.val, x.val.length < 2 ^ 60) →
    (∀ (q : ℕ) j, R.listed[q]? = some j → (owned o.sums.val).getD q [] = (sum j).elim [] List.ofFn) → R.own handed tags = own i →
    c.wrap session o y ⦃ z => z.1.to p ⦃ out => ∃ inner list, Tested R i keys hedge (sum i) (bytes out.val) (.inr (inner, list)) ∧
      unframe inner = (bytes y.common.val, own i) ∧
      digest z.2.view = R.X.hashOf "view" [bytes (if c.round.val = 1 then session else c.view).val, (unframe inner).1, list] ⦄ ⦄
end Refine.MoulinSealed
