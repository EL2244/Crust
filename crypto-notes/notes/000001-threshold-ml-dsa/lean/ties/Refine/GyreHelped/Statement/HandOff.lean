import Refine.GyreHelped.Statement.Values
/-! # The hand-off

A helper sends its points less its streams (`Handoff.message`), the coordinator interpolates these messages at the lanes
(`Handoff.coordShare`), and a signer interpolates its streams (`Handoff.signerShare`), one value at a time. Around these steps
stand the rules of a request, the label, the MACs and the signer's nonce. (The crate calls *nonce* the fresh value that a signer
gives out for one hand-off. What the model calls a nonce is an *attempt* here.) -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

/-! ## Requests and the public part of groups -/

/-- The coordinator's naming of a hand-off: groups, signers with a nonce of each, the level, and senders. -/
structure Request where
  (groups signers : List Fq) (nonces : List Bytes) (level : ℕ) (senders : List Fq)
/-- What a message can hold: lists of at most 1,024 numbers below `q`, and 64 bytes for each signer. -/
def Request.Fits (r : Request) : Prop :=
  r.groups.length ≤ 1024 ∧ r.signers.length ≤ 1024 ∧ r.senders.length ≤ 1024 ∧ r.level ≤ 1024 ∧
    r.nonces.length = r.signers.length ∧ ∀ x ∈ r.nonces, x.length = 64
def Request.bytes (r : Request) : Bytes := wire r.groups ++ wire r.signers ++ r.nonces.flatten ++ le 4 r.level ++ wire r.senders
/-- The value `x` holds the request `r`. -/
structure IsRequest (x : hand_off.Request) (r : Request) : Prop where
  groups : Holds x.groups.val r.groups
  signers : Holds x.signers.val r.signers
  nonces : Strings x.nonces.val r.nonces
  level : x.level.val = r.level
  senders : Holds x.senders.val r.senders
/-- The request in a message that holds nothing else. -/
def readRequest (b : Bytes) : Option Request := (read (fun r : {r : Request // r.Fits} => r.1.bytes) b).map (·.1)
/-- The rules: at least one group and none twice, `T` distinct holders with a nonce each, the helpers' level, and distinct
helpers as senders, more than `d + h + level - 1` of them for `d = h + k - 1` and more than `(m + h)/2`. -/
def Request.Rules (P : Setting) (r : Request) : Prop :=
  r.groups ≠ [] ∧ r.groups.Nodup ∧ r.signers.length = P.T ∧ r.signers.Nodup ∧ (∀ j ∈ r.signers, j.val < P.N) ∧
    r.nonces.length = r.signers.length ∧ r.level = P.level ∧ r.senders.Nodup ∧ (∀ a ∈ r.senders, a.val < P.m) ∧
    (P.h + P.k - 1) + P.h + P.level - 1 < r.senders.length ∧ P.m + P.h < 2 * r.senders.length
/-- The signers as holders, in the order of the request. -/
def Request.S (P : Setting) (r : Request) : List (Fin P.N) :=
  r.signers.filterMap fun j => if h : j.val < P.N then some ⟨j.val, h⟩ else none
/-- The senders as helpers, in the order of the request, and as the set `H'`. -/
def Request.A (P : Setting) (r : Request) : List (Fin P.m) :=
  r.senders.filterMap fun a => if h : a.val < P.m then some ⟨a.val, h⟩ else none
def Request.H' (P : Setting) (r : Request) : Finset (Fin P.m) := (r.A P).toFinset
/-- The values that a hand-off shares for each lane. -/
def Setting.width (P : Setting) : ℕ := 3764 + 11 * P.T
/-- The points of the helpers and the lanes. -/
def Setting.points (P : Setting) : Handoff.Points P.m P.k :=
  GyreHelped.points P.m P.k (by have := P.helpers; unfold q; omega)

/-- The public part of a lane: whether it is void, and `D mod 1024`. -/
abbrev Lane := Bool × Vec 6 (Fin 1024)
def Lane.bytes (l : Lane) : Bytes := (if l.1 then 1 else 0) :: (ofFn l.2).flatMap fun x => le 2 x.val
/-- The public part of `g` groups of `k` lanes. -/
def shownBytes {g k : ℕ} (x : Fin g → Fin k → Lane) : Bytes := (ofFn x).flatMap fun y => (ofFn y).flatMap Lane.bytes
/-- `D mod 1024` as values. -/
def Lane.d (l : Lane) : Vec 6 Fq := fun c => (l.2 c).val

variable (O : Oracles) (P : Setting)
/-- The label of a hand-off. -/
def labelOf (rid : Bytes) (r : Request) (shown : Bytes) : Dig := O.digest (label "label") [P.kid, rid, r.bytes, shown]
/-- The stream that helper `a` and signer `j` share for a group, under their pair key. -/
def masks (key : Bytes) (a j : ℕ) (l : Dig) (g : Fq) : ℕ → Fq :=
  O.values (label "hand-off") [key, le 4 a, le 4 j, ofFn l, le 4 g.val]
/-- The MAC of helper `a` on a label for signer `j`. -/
def mac (key : Bytes) (a j : ℕ) (l : Dig) : Bytes := ofFn (O.short (label "mac") [key, le 4 a, le 4 j, ofFn l])
/-- The sum bit by bit of strings of 32 bytes. -/
def xorAll (l : List Bytes) : Bytes := l.foldl (List.zipWith fun x y => .ofNat 256 (x.val ^^^ y.val)) (List.replicate 32 0)

/-! ## A sender -/

/-- What the circuit left at one helper for one group: its points of `ξ`, `x`, `E` and `m`, and for each lane whether it is void
and the opened value `D`. -/
structure Ready (k : ℕ) where
  (xi : Vec 5 Fq) (x e : Vec 6 Fq) (m : Vec 5 Fq) (lane : Fin k → Bool × Vec 6 Fq)
structure IsReady {k : ℕ} (x : circuit.Ready) (g : Ready k) : Prop where
  xi : Holds x.xi.val (ofFn g.xi)
  x' : Holds x.x.val (ofFn g.x)
  e : Holds x.e.val (ofFn g.e)
  m : Holds x.m.val (ofFn g.m)
  d : List.Forall₂ (fun v s => Holds v.val (ofFn (g.lane s).2)) x.d.val (List.finRange k)
  void : x.void.val = ofFn fun s => (g.lane s).1
/-- The public part of a group. -/
def Ready.shown {k : ℕ} (g : Ready k) : Bytes :=
  shownBytes fun (_ : Fin 1) s => ((g.lane s).1, fun c => .ofNat 1024 ((g.lane s).2 c).val)
/-- The helper's points of all that a hand-off shares: `ξ`, `x`, `Ē`, the packed mask, and the tags `⟨Kᵢ, V₀⟩` on its points of `Kᵢ`. -/
def Ready.outputs {k N : ℕ} (g : Ready k) (K : Fin N → Fin 284 → F11) : Share N :=
  (g.xi, g.x, Layer.packE g.e, packMask g.m, fun i => Layer.dot lock (K i) (pack (Layer.packE g.e, g.xi, g.x)))

/-- A helper's lasting key: its number, its points of each `Kᵢ`, and its pair keys with holders and with helpers. -/
structure HelperKey (P : Setting) where
  (me : Fin P.m) (K : Fin P.N → Fin 284 → F11) (holder : Fin P.N → Bytes) (peer : Fin P.m → Bytes)
structure IsHelperKey {P : Setting} (x : key.HelperKey) (y : HelperKey P) : Prop where
  me : x.me.val = y.me
  K : List.Forall₂ (fun v i => HoldsF v.val (ofFn (y.K i))) x.k.val (List.finRange P.N)
  holder : Strings x.holders.val (ofFn y.holder)
  peer : Strings x.peers.val (ofFn y.peer)
  kid : bytes x.kid.val = P.kid
  pin : IsPin x.pin P
/-- A helper that passed a batch: its key, the batch's `rid`, each group with a mark once it is handed off, and the batch's `kid`. -/
structure Sender (P : Setting) where
  (key : HelperKey P) (rid : Bytes) (groups : List (Ready P.k × Bool)) (kid : Bytes)
structure IsSender {P : Setting} (x : hand_off.Sender) (y : Sender P) : Prop where
  key : IsHelperKey x.key y.key
  rid : bytes x.rid.val = y.rid
  groups : List.Forall₂ (fun v g => IsReady v g.1) x.groups.val y.groups
  spent : x.spent.val = y.groups.map (·.2)
  kid : bytes x.kid.val = y.kid

variable {P}
/-- The message of a sender for one group: each point less the streams to the signers. -/
def Sender.sent (s : Sender P) (r : Request) (l : Dig) (n : Fq) (g : Ready P.k) : List Fq :=
  (List.range P.width).map fun c => Handoff.message (fun _ => ((g.outputs s.key.K).flat (r.S P)).getD c 0)
    (fun _ (p : Fin (r.S P).length) => masks O (s.key.holder (r.S P)[p]) s.key.me (r.S P)[p] l n c) s.key.me
/-- **The sender's step.** It refuses a setting with another `kid`, and a request that breaks the rules, leaves it out, or names a group that it lacks or has
handed off. Otherwise it marks the groups, and sends its masked points and a MAC for each signer. -/
def Sender.handOff (s : Sender P) (b : Bytes) : Except Abort Bytes × Sender P :=
  if P.kid ≠ s.kid then (.error .Rule, s) else
  match readRequest b with
  | none => (.error .Malformed, s)
  | some r =>
    if r.Rules P ∧ s.key.me ∈ r.A P ∧ ∀ n ∈ r.groups, ∃ g, s.groups[n.val]? = some (g, false) then
      let named := r.groups.filterMap fun n => s.groups[n.val]?.map fun g => (n, g.1)
      let l := labelOf O P s.rid r (named.flatMap (·.2.shown))
      (.ok (wire (named.flatMap fun x => s.sent O r l x.1 x.2) ++
          (r.S P).flatMap fun j => mac O (s.key.holder j) s.key.me j l),
        { s with groups := s.groups.mapIdx fun i g => (g.1, g.2 || decide (∃ n ∈ r.groups, n.val = i)) })
    else (.error .Rule, s)

/-! ## The coordinator -/

/-- What the coordinator keeps: the label, the request, the public part of each lane and its own share, and the message for
each signer. -/
structure Handed (P : Setting) where
  (label : Dig) (request : Request) (lane : Fin request.groups.length → Fin P.k → Lane)
  (share : Fin request.groups.length → Fin P.k → Share P.N) (takes : List Bytes)
/-- The value `x` holds `y`, whose request keeps the rules. A void lane has no share. -/
structure IsHanded (x : hand_off.Handed) (y : Handed P) : Prop where
  label : bytes x.label.val = ofFn y.label
  request : IsRequest x.request y.request
  rules : y.request.Fits ∧ y.request.Rules P
  shares : x.shares.val.map (·.val.map fun v => nats v.val) = ofFn fun p => ofFn fun s =>
    if (y.lane p s).1 then [] else ((y.share p s).flat (y.request.S P)).map ZMod.val
  dLow : x.d_low.val.map (·.val.map fun v => nats v.val) = ofFn fun p => ofFn fun s => ofFn fun c => ((y.lane p s).2 c).val
  void : x.void.val.map (·.val) = ofFn fun p => ofFn fun s => (y.lane p s).1
  takes : owned x.takes.val = y.takes
/-- A sender's message: `n` values, and `t` MACs. -/
def replyBytes (n t : ℕ) (x : (Fin n → Fq) × (Fin t → Fin 32 → Fin 256)) : Bytes :=
  wire (ofFn x.1) ++ (ofFn x.2).flatMap ofFn
variable (P) in
/-- **The coordinator's step**, on the batch's `rid`, the public part of the named groups, its request and the senders'
messages in the order of the request. -/
def collect (rid shown b : Bytes) (replies : List Bytes) : Except Abort (Handed P) :=
  match readRequest b with
  | none => .error .Malformed
  | some r => if ¬ r.Rules P then .error .Rule else
    match read (shownBytes (g := r.groups.length) (k := P.k)) shown,
      replies.mapM (read (replyBytes (r.groups.length * P.width) P.T)) with
    | some lane, some got => if replies.length ≠ r.senders.length then .error .Malformed else
      let value (a : Fin P.m) (i : ℕ) : Fq := (got[(r.A P).idxOf a]?.bind fun x => (ofFn x.1)[i]?).getD 0
      .ok ⟨labelOf O P rid r shown, r, lane,
        fun p s => .of (r.S P) fun c => Handoff.coordShare P.points (r.H' P) (fun a => value a (p * P.width + c)) s,
        ofFn fun j : Fin P.T => b ++ rid ++ shown ++ xorAll (got.map fun x => ofFn (x.2 j))⟩
    | _, _ => .error .Malformed

/-! ## A signer -/

/-- A holder's lasting key: its number, its shares of `s₁` and of each `σᵢ` (by slot of the transform), its own `K`, and its pair
keys with holders (a private seed at its own place) and with helpers. -/
structure HolderKey (P : Setting) where
  (me : Fin P.N) (s1 : Vec 5 Fq) (sigma : Fin P.N → Fin 256 → F11) (K : Fin 284 → F11) (holder : Fin P.N → Bytes)
  (helper : Fin P.m → Bytes)
structure IsHolderKey (x : key.HolderKey) (y : HolderKey P) : Prop where
  me : x.me.val = y.me
  s1 : Holds x.s1.val (ofFn y.s1)
  sigma : List.Forall₂ (fun v i => HoldsF v.val (ofFn (y.sigma i))) x.sigma.val (List.finRange P.N)
  K : HoldsF x.k.val (ofFn y.K)
  holder : Strings x.holders.val (ofFn y.holder)
  helper : Strings x.helpers.val (ofFn y.helper)
  kid : bytes x.kid.val = P.kid
  pin : IsPin x.pin P
/-- One attempt as a party holds it: its name, the signers in order, `D mod 1024` and the share. -/
structure Attempt (P : Setting) where
  (id : Name) (S : List (Fin P.N)) (d : Vec 6 Fq) (share : Share P.N)
/-- The attempt has `T` distinct signers, and its `D` is reduced modulo 1024. -/
def Attempt.Formed (y : Attempt P) : Prop := y.S.Nodup ∧ y.S.length = P.T ∧ ∀ c, (y.d c).val < 1024
structure IsShare (x : hand_off.Share) (y : Attempt P) : Prop where
  id : bytes x.label.val = ofFn y.id.1 ∧ x.group.val = y.id.2.1 ∧ x.lane.val = y.id.2.2
  S : nats x.signers.val = y.S.map Fin.val
  d : Holds x.d_low.val (ofFn y.d)
  share : Holds x.values.val (y.share.flat y.S)
  formed : y.Formed
/-- The message for a signer: the request, `rid`, the public part and the sum of its MACs. -/
def takeBytes (k : ℕ) (x : {x : Request × Bytes × Bytes × Bytes //
    x.1.Fits ∧ x.2.1.length = 64 ∧ x.2.2.1.length = x.1.groups.length * k * 3073 ∧ x.2.2.2.length = 32}) : Bytes :=
  x.1.1.bytes ++ x.1.2.1 ++ x.1.2.2.1 ++ x.1.2.2.2
/-- **The signer's step.** It tests the rules, its place among the signers and its nonce, strikes the nonce, and tests the MACs.
It then holds its share of each lane that is not void. -/
def accept (key : HolderKey P) (nonces : List Bytes) (b : Bytes) : Except Abort (List (Attempt P)) × List Bytes :=
  match read (takeBytes P.k) b with
  | none => (.error .Malformed, nonces)
  | some ⟨(r, rid, shown, given), _⟩ => if ¬ (r.Rules P ∧ key.me ∈ r.S P) then (.error .Rule, nonces) else
    match read (shownBytes (g := r.groups.length) (k := P.k)) shown with
    | none => (.error .Malformed, nonces)
    | some lane =>
      let nonce := r.nonces.getD ((r.S P).idxOf key.me) []
      let l := labelOf O P rid r shown
      if nonce ∉ nonces then (.error .Nonce, nonces)
      else if given ≠ xorAll ((r.A P).map fun a => mac O (key.helper a) a key.me l) then (.error .Echo, nonces.erase nonce)
      else (.ok ((List.finRange _).flatMap fun p => ((List.finRange P.k).filter fun s => !(lane p s).1).map fun s : Fin P.k =>
          ⟨(l, .ofNat _ r.groups[p].val, .ofNat _ s.val), r.S P, (lane p s).d, .of (r.S P) fun c => Handoff.signerShare P.points (r.H' P)
            (fun a _ => masks O (key.helper a) a key.me l r.groups[p] c) key.me s⟩), nonces.erase nonce)

/-! ## Claims -/

/-- **Keys.** The two calls accept exactly the values that hold a key of the setting, and keep them with its `kid` and pin. Both calls
are private to the crate. -/
def MakesKeys : Prop := ∀ (P : Setting) p, IsPublic p P →
  (∀ me s1 sigma k holders helpers, key.HolderKey.new p me s1 sigma k holders helpers ⦃ r =>
    r = if ∃ y : HolderKey P, IsHolderKey ⟨me, p.kid, s1, sigma, k, holders, helpers, pinOf p⟩ y
      then some ⟨me, p.kid, s1, sigma, k, holders, helpers, pinOf p⟩ else none ⦄) ∧
  ∀ me k holders peers, key.HelperKey.new p me k holders peers ⦃ r =>
    r = if ∃ y : HelperKey P, IsHelperKey ⟨me, p.kid, k, holders, peers, pinOf p⟩ y
      then some ⟨me, p.kid, k, holders, peers, pinOf p⟩ else none ⦄
/-- **Requests.** Encoding gives the stated bytes, decoding accepts these strings alone, and the test of the rules decides them. -/
def Requests : Prop :=
  (∀ x r, IsRequest x r → r.Fits → x.encode ⦃ b => Sent b r.bytes ⦄) ∧
  (∀ b : Slice U8, Small b.val → hand_off.Request.decode b ⦃ x =>
    Gives IsRequest x ((readRequest (bytes b.val)).elim (.error .Malformed) .ok) ⦄) ∧
  ∀ (P : Setting) p x r, IsPublic p P → IsRequest x r → Small r.senders →
    hand_off.rules p x ⦃ y => y = if r.Rules P then .Ok () else .Err .Rule ⦄
/-- **The sender.** From a helper key of the setting, a sender is made exactly when its caller passes the setting's `kid` and shape, and groups that fit and
carry this `kid`, and it has none marked. It shows the public part of a group, says
whether a group is marked, and takes the step above on any bytes. -/
def Sends : Prop := ∀ [X : Ext] (O : Oracles) (P : Setting) p, Plays X O → IsPublic p P →
  (∀ key y kid rid shape groups, IsHelperKey key y → hand_off.Sender.new p key kid rid shape groups ⦃ r => match r with
    | some x => ((bytes kid.val = P.kid ∧ nats shape.val = [P.m, P.h, P.k]) ∧ ∀ g ∈ groups.val, g.kid = kid) ∧
        ∃ G : List (Ready P.k), List.Forall₂ IsReady groups.val G ∧ x.groups = groups ∧
        IsSender x ⟨y, bytes rid.val, G.map (·, false), P.kid⟩
    | none => ¬ (((bytes kid.val = P.kid ∧ nats shape.val = [P.m, P.h, P.k]) ∧ ∀ g ∈ groups.val, g.kid = kid) ∧
        ∃ G : List (Ready P.k), List.Forall₂ IsReady groups.val G) ⦄) ∧
  ((∀ x (g : Ready P.k), IsReady x g → hand_off.shown x ⦃ b => Sent b g.shown ⦄) ∧ ∀ x : circuit.Ready,
    (x.d.val.length ≠ x.void.val.length ∨ ∃ v ∈ x.d.val, v.val.length ≠ 1536) → hand_off.shown x ⦃ b => b.val = [] ⦄) ∧
  ∀ x (s : Sender P), IsSender x s →
    (∀ i, x.is_spent i ⦃ b => b = (s.groups[i.val]?.map (·.2)).getD false ⦄) ∧
    ∀ b : Slice U8, Small b.val → x.hand_off p b ⦃ r x' =>
      Gives Sent r (s.handOff O (bytes b.val)).1 ∧ IsSender x' (s.handOff O (bytes b.val)).2 ⦄
/-- **The coordinator** takes its step on any bytes. -/
def Collects : Prop := ∀ [X : Ext] (O : Oracles) (P : Setting) p rid (shown b : Slice U8) (replies : Slice (alloc.vec.Vec U8)),
  Plays X O → IsPublic p P → Small shown.val → Small b.val → (∀ v ∈ replies.val, Small v.val) →
  hand_off.collect p rid shown b replies ⦃ r =>
    Gives IsHanded r (collect O P (bytes rid.val) (bytes shown.val) (bytes b.val) (owned replies.val)) ⦄
/-- **The signer** takes its step on any bytes. -/
def Accepts : Prop := ∀ [X : Ext] (O : Oracles) (P : Setting) p key (y : HolderKey P) nonces live (b : Slice U8),
  Plays X O → IsPublic p P → IsHolderKey key y → Strings nonces.val live → Small b.val →
  hand_off.accept p key nonces b ⦃ r nonces' =>
    Gives (fun v l => List.Forall₂ IsShare v.val l) r (accept O y live (bytes b.val)).1 ∧
      Strings nonces'.val (accept O y live (bytes b.val)).2 ⦄
end Refine.GyreHelped
