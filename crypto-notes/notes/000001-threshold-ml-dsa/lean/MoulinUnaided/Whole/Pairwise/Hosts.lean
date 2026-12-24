import MoulinUnaided.Whole.Pairwise.Layer
import MoulinUnaided.Whole.Pairwise.Store
/-! # Channels with long-term keys named late: the layer and the game
This module defines the layer that runs channels between parties over the network and the key store. It defines the
game with real long-term keys and three hybrids that move toward the encapsulation scheme and the PRF. It also defines
the game below on keys that it draws and gives away, and an adversary that plays that game and keeps the key store at
level 3 with random functions. It states two claims: a bound on the game with real keys, and the costs and the profile
of the layer. The adversary gets all public keys at the start and may give each party an honest long-term key once, at
any time. One extra call gives the coordinator the pairwise key that a party derives with a corrupt party in any
context, with no session. That call does not test that the party is honest. -/
open _root_.Common Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts
open Classical Finset
open _root_.Common (ofCoins Two Tab lazyT laws)
open _root_.Common (Layer Game Nothing Closed odds onBelow)
variable {G : Setup} {T : Kinds} {α β ι Q' : Type} {R' : Q' → Type}
variable {I σ Q₀ : Type} {R₀ : Q₀ → Type} (B : Net G T I R₀) (N : Hosts G)

/-- The adversary's calls to the layer. `go` drives the network, `key` reads, if the key store has marked it, the pairwise key of party `j` with party `i`
in session `w` or in a stored share that keeps its keys under the number `w`, `outside` passes a valid ciphertext `ct` and an input `y` for
owner `a` to the key store, and `ora` calls an oracle of the game below. One call gives honest long-term keys to
parties that have none, and `aside` gives the coordinator the pairwise key that party `j` derives with the corrupt
party `i` in any context, with no session and with no test that `j` is honest or has a key. -/
inductive Up (B : Net G T I R₀) (N : Hosts G)
  | go (x : B.Q) (e : Given G) | key (w : T.Sid ⊕ ℕ) (j i : Party G) | outside (a : Host N) (ct y : Bytes) | ora (x : Q₀)
  | seat (h : Party G → Option (Host N)) | aside (j : Party G) (i : G.C) (own : Bytes × Block) (label : T.L) (ct : Bytes)
/-- The reply to each call of the adversary. A network call returns the network's reply with what the layer shows, or
nothing. Reading a key may also return nothing. -/
abbrev Up.Reply : Up B N → Type
  | go x _ => Option (B.R x × Shown G) | key .. => Option Block | outside .. => Block | ora x => Option (R₀ x) | seat .. => Unit
  | aside .. => Option Block
/-- The calls that the layer makes. It can call the fields `aim` and `go` of the network and an oracle of the game below.
It can also test whether a message is logged, read the vector that party `i` deals to party `j`, refit a
reply with the streams of honest pairs, and call the key store. -/
inductive Low (B : Net G T I R₀) (N : Hosts G)
  | aim (x : B.Q) | go (x : B.Q) (v : Dealt) | ora (x : Q₀)
  | logged (i : Party G) (n : Title) (d : T.D) (x : T.X) | sealed (d : T.D) (i j : Party G)
  | refit (x : B.Q) (t : Moulin.Engine.Task G) (n : Option (Fin 4)) (π : Party G → Party G → Streams T n) (r : B.R x) | svc (y : Svc N T)
/-- The reply to each call that the layer makes. -/
abbrev Low.Reply : Low B N → Type
  | aim _ => Option (Aim G T) | go x _ => B.R x × Done T | ora x => R₀ x | logged .. => Bool
  | sealed .. => Dealt | refit x .. => B.R x | svc y => y.Reply
/-- Programs that make the layer's calls. -/
abbrev Lay := Coin.Prog (Low B N) (Low.Reply B N)
variable {B N}
/-- Calls the key store with the request `y`. -/
def svc (y : Svc N T) : Lay B N y.Reply := Coin.call (Low.svc y)

/-- The layer's state. It holds the long-term key of each party, the number of ciphertexts drawn ahead that each key has
used, and, for each run number, the ciphertexts sent and the session identifier sid. `rings` gives the pairwise keys
of a party in a session or a stored share, and `out` lists the dropped runs. -/
structure Notes (N : Hosts G) (T : Kinds) where
  (host : Party G → Option (Host N)) (used : Host N → ℕ) (own : ℕ → Party G → Option (Use N ⊕ Bytes × Block)) (rid : ℕ → Option T.Sid)
  (rings : (T.Sid ⊕ ℕ) × Party G → Option (Party G → ℕ)) (out : List ℕ)
/-- The empty state: no party has a key and no run has begun. -/
def Notes.init : Notes N T := ⟨fun _ => none, 0, fun _ _ => none, fun _ => none, fun _ => none, []⟩
/-- The handle in the key store of the pairwise key of party `j` with party `i` under the name `w`, which is a session or the number under which a stored share
keeps its keys. It is 0, the handle of the first key stored, if no key is set. -/
def Notes.key (u : Notes N T) (w : T.Sid ⊕ ℕ) (j i : Party G) : ℕ := (u.rings (w, j)).elim 0 (· i)
/-- Adds the keys `new` under the name `w`. Keys already stored under a name stay. -/
def Notes.keep (u : Notes N T) (w : T.Sid ⊕ ℕ) (new : Party G → Option (Party G → ℕ)) : Notes N T :=
  { u with rings := fun y => u.rings y <|> if y.1 = w then new y.2 else none }
/-- The honest parties of the task `t` to which party `j` sends a ciphertext. -/
def peers (t : Moulin.Engine.Task G) (j : Party G) : Finset (Party G) := {i ∈ (t.old ∪ t.new) \ G.C | Keyed t j i}
/-- The ciphertext between honest parties, drawn ahead, from `j` to `i` at a start of the task `t`. It exists only if both
parties are honest and distinct, `i` has a long-term key, and the cap allows it. The ciphertexts of one start under
one key take that key's next numbers, in rising order of the receiving party. -/
def Notes.slot (u : Notes N T) (t : Moulin.Engine.Task G) (j i : Party G) : Option (Use N) := (u.host i).bind fun a =>
  let n := u.used a + #{i' ∈ peers t j | i' < i ∧ u.host i' = some a}
  if h : (j ∉ G.C ∧ i ∉ G.C ∧ j ≠ i) ∧ n < N.cap then some ⟨(a, ⟨n, h.2⟩), j, i, h.1⟩ else none
/-- Runs `p a b` once for each pair `a < b` of honest parties in `P`, and gives `d` for every other pair. -/
def pairs {β : Type} (P : Finset (Party G)) (d : β) (p : Party G → Party G → Lay B N β) : Lay B N (Party G → Party G → β) :=
  family fun a => family fun b => if a < b ∧ a ∈ P \ G.C ∧ b ∈ P \ G.C then p a b else pure d
variable (K : Kem) (nb : ℕ) (text : Bool) (pk : Host N → Bytes) (tab : Slot N → Bytes)
/-- What the layer adds for the party of `a` after the network's call `x` returns `r` and `done`. At a start, the party
encapsulates to corrupt parties and uses the ciphertexts between honest parties, drawn ahead, for honest parties. At
an echo, it adds tags. With the echo that opens toss 1, an old party also sends each honest new party the vector dealt to it plus
a PRF pad. After the final check, the new parties keep their pairwise keys under the stored share. With `text` true,
the party follows the protocol. After the final check and at a signing request, it then refits the reply with the
streams of honest pairs. With `text` false, it puts 0 in place of the dealt vector and still adds the
PRF pad. It leaves the streams of honest pairs to the game below. -/
def adds (x : B.Q) (a : Aim G T) (e : Given G) (u : Notes N T) (r : B.R x) (done : Done T) :
    Lay B N (Option (B.R x × Shown G) × Notes N T) :=
  let j := a.seat; let t := a.task
  match done, u.rid a.run with
  | .started, _ =>
    let own (i : Party G) : Option (Use N ⊕ Bytes × Block) := if ¬ Keyed t j i then none else
      if i ∈ G.C then some (.inr (K.enc (e.pk i) (e.seed i))) else (u.slot t j i).map .inl
    pure (some (r, { ct := fun i => (own i).elim [] (·.elim (tab ·.slot) (·.1)) }), { u with
      own := Function.update u.own a.run own, used := fun b => u.used b + #{i ∈ peers t j | u.host i = some b} })
  | .echo n d y, some sid => do
    let key := u.key (.inl sid) j
    let tags ← family fun i => if i ∈ (testers t n).erase j then svc (.eval (key i) (.echo ⟨n, j, i, d, y⟩)) else pure 0
    let seals ← family fun i => if n = .inl .one ∧ j ∈ t.old ∧ i ∈ (t.new \ G.C).erase j then do
      pure ((← if text then Coin.call (Low.sealed d j i) else pure 0) + (← svc (.eval (key i) (.encryption sid j i)))) else pure 0
    pure (some (r, { tags, seals }), u)
  | .gated no, some sid => do
    let u := u.keep (.inr no) fun i => if i ∈ t.new then u.rings (.inl sid, i) else none
    if ¬ text then pure (some (r, {}), u) else
    let π ← pairs t.old (Classical.arbitrary _) fun a b => do
      pure (← svc (.eval (u.key (.inl sid) a b) (.pad sid)), ← svc (.eval (u.key (.inl sid) a b) (.share sid)))
    (fun r => (some (r, {}), u)) <$> Coin.call (Low.refit x t none π r)
  | .wave n d, some sid => if ¬ text then pure (some (r, {}), u) else do
    let π ← pairs t.old (Classical.arbitrary _) fun a b => svc (.eval (u.key (.inl sid) a b) (.request n d))
    (fun r => (some (r, {}), u)) <$> Coin.call (Low.refit x t (some n) π r)
  | _, _ => pure (some (r, {}), u)
/-- A call that moves the party of `a`: the tests before it, the network's call, and what the party adds. A start needs a
long-term key for the party and a valid public key for each corrupt receiver. For each honest receiver, it needs a
ciphertext between honest parties, drawn ahead, within the cap and under a valid key. If the party is an old party, it
also needs its keys of the stored share that the task reads. If a test fails, the call gets no reply, but the run is
not dropped. On the reply to round 1, an invalid ciphertext drops the run. Otherwise the party derives its pairwise keys if the
network's call returns an echo. The test of echoes (C4) stops at the first tag that fails, and the run is dropped. -/
def moves (x : B.Q) (a : Aim G T) (e : Given G) (u : Notes N T) : Lay B N (Option (B.R x × Shown G) × Notes N T) :=
  let j := a.seat; let t := a.task
  let drop : Lay B N _ := pure (none, { u with out := a.run :: u.out })
  let go (v : Dealt) := do let (r, done) ← Coin.call (Low.go x v); adds K text tab x a e u r done
  match a.step, u.rid a.run with
  | .start, _ => if (u.host j).isSome ∧ (∀ i, Keyed t j i → if i ∈ G.C then K.key (e.pk i) else ∃ s ∈ u.slot t j i, K.key (pk s.slot.1)) ∧
      ∀ no ∈ B.record t, j ∈ t.old → (u.rings (.inr no, j)).isSome then go 0 else pure (none, u)
  | .first sid label, _ => if ¬ ∀ i, Keyed t j i → K.ct (e.ct i) then drop else do
    let (r, done) ← Coin.call (Low.go x 0)
    if ¬ done matches .echo .. then pure (some (r, {}), u) else
    let ring ← family fun i => match (if Keyed t j i then u.own a.run i else none) with
      | some (.inl s) => svc (.pair s label (e.ct i))
      | some (.inr own) => if h : i ∈ G.C then svc (.pairC j ⟨i, h⟩ own label (e.ct i)) else pure 0
      | none => pure ((B.record t).elim 0 fun no => u.key (.inr no) j i)
    adds K text tab x a e { u.keep (.inl sid) (Function.update (fun _ => none) j ring) with
      rid := Function.update u.rid a.run sid } r done
  | .test n d y, some sid => do
    let key := u.key (.inl sid); let them := (senders t n).erase j
    if ¬ (← (them.sort (· ≤ ·)).allM fun i => svc (.test (key j i) ⟨n, i, j, d, y i⟩ (e.tags i))) then drop else
    if text then
      let _ ← family fun i => if i ∈ them \ G.C then do if ¬ (← Coin.call (Low.logged i n d (y i))) then svc .lose else pure ()
        else pure ()
      if n = .inl .final then let _ ← pairs (t.old ∪ t.new) () fun a b => svc (.agree (key a b) (key b a))
    let v ← family fun i => if n = .inl .one ∧ j ∈ t.new ∧ i ∈ (t.old \ G.C).erase j then do
      pure (e.seals i - (← svc (.eval (key j i) (.encryption sid i j))) - (← if text then Coin.call (Low.sealed d i j) else pure 0))
      else pure (e.opened n t j i)
    go (∑ i, v i)
  | .test .., none => pure (none, u)
  | .other, _ => go 0
/-- The layer between the adversary and the network with its key store. It refuses a call on a run numbered at least `nb`,
on a dropped run, or on a task with more than 256 parties. It answers a call of an oracle only if the network leaves
that oracle free. When a call gives long-term keys, each party keeps the first key it gets. -/
def layer : (x : Up B N) → Notes N T → Lay B N (x.Reply × Notes N T)
  | .go x e, u => do
    let some a ← Coin.call (Low.aim x) | (fun r : B.R x × Done T => (some (r.1, {}), u)) <$> Coin.call (Low.go x 0)
    if nb ≤ a.run ∨ a.run ∈ u.out ∨ 256 < #(a.task.old ∪ a.task.new) then pure (none, u)
    else moves K text pk tab x a e u
  | .key w j i, u => (·, u) <$> svc (.read (u.key w j i))
  | .outside a ct y, u => if K.ct ct then (·, u) <$> svc (.outside a ct y) else pure (0, u)
  | .ora x, u => if B.free x then (fun r : R₀ x => (some r, u)) <$> Coin.call (Low.ora x) else pure (none, u)
  | .seat h, u => (·, { u with host := fun j => (u.host j).or (h j) }) <$> svc (.bind h)
  | .aside j i own label ct, u => if K.ct ct then do (·, u) <$> svc (.read (← svc (.pairC j i own label ct))) else pure (none, u)

/-- `Public N` gives the public key of each owner of a long-term key in `N`. -/
abbrev Public (N : Hosts G) := Host N → Bytes
/-- The drawn keys. Each owner has a public key and a secret key, and each slot holds a ciphertext between honest parties,
drawn ahead, together with its encapsulated key. -/
structure Drawn (N : Hosts G) where (pk sk : Host N → Bytes) (table : Slot N → Bytes × Block)
def Drawn.of (w : Host N → Wide) (m : Slot N → Block) : Drawn N :=
  ⟨fun a => (K.gen (w a)).1, fun a => (K.gen (w a)).2, fun s => K.enc (K.gen (w s.1)).1 (m s)⟩
def hosts : Common.Prog Q' R' (Drawn N) := (fun w : (Host N → Wide) × (Slot N → Block) => .of K w.1 w.2) <$> sample (Common.unif _)
variable (f : Public N → Prf G T) (Λ : Layer I R₀ α (Public N) Nothing Bool) (S : Sight B Λ.σ)
abbrev started (p : Public N) : Game I R₀ α := { Λ with first := fun _ => Λ.first p }
/-- Programs that make calls `Q'` below, call the oracles of the game `Λ`, and call random functions on the inputs of the
key store. -/
abbrev Above (T : Kinds) (R' : Q' → Type) := Common.Prog (Q' ⊕ Λ.Z ⊕ Ora N T) (Two R' (Two Λ.V Ora.Reply))
/-- Runs a program of the game `Λ` inside `Above`. -/
def inside (p : Common.Prog (Empty ⊕ Λ.Z) (Two Nothing Λ.V) β) : Above Λ T R' β :=
  (Hop.raise p).via fun z => Common.call (Sum.inr (Sum.inl z))
/-- The protocol's layer over the game `Λ` and the key store at the level `level`. `start` draws the keys from the input,
and `ora` answers the key store's queries. The adversary wins if `Λ` says so or if a flag that counts as a win is set. -/
def atop (level : ℕ) (start : ι → Above Λ T R' (Drawn N)) (ora : Drawn N → (y : Ora N T) → Above Λ T R' y.Reply) :
    Layer (I × (Host N → Bytes)) (Up.Reply B N) α ι R' Bool where
  σ := Drawn N × Notes N T × B.μ × Λ.σ × Vault N T
  Z := Λ.Z ⊕ Ora N T
  V := Two Λ.V Ora.Reply
  ν := laws Λ.ν fun _ => Common.unif _
  first i := do
    let k ← start i; let y ← inside Λ (Λ.first k.pk)
    pure ((y.1, k.pk), k, .init, B.notes y.1, y.2, .empty)
  host x s := let k := s.1; let tab := (k.table · |>.1)
    let run {γ : Type} (p : Coin.Prog Q₀ R₀ γ) (z : Λ.σ) := inside Λ ((ofCoins p).serve Λ.host z)
    (fun r : (x.Reply × Notes N T) × B.μ × Λ.σ × Vault N T => (r.1.1, k, r.1.2, r.2)) <$>
    (ofCoins (layer K nb true k.pk tab x s.2.1)).serve (fun
      | .aim x, (m, z, v) => (fun r => (r.1, m, r.2, v)) <$> run (B.aim x m) z
      | .go x w, (m, z, v) => (fun r => (r.1.1, r.1.2, r.2, v)) <$> run (B.go x w m) z
      | .ora x, (m, z, v) => (fun r => (r.1, m, r.2, v)) <$> inside Λ (Λ.host x z)
      | .logged i n d x, (m, z, v) => pure (decide (S.logged (m, z) i n d x), m, z, v)
      | .sealed d i j, (m, z, v) => pure (S.sealed z d i j, m, z, v)
      | .refit x t n π r, (m, z, v) => let y := S.refit x t n π (r, z); pure (y.1, m, y.2, v)
      | .svc y, (m, z, v) => (fun r => (r.1, m, z, r.2)) <$> (ofCoins (vault (f k.pk) level tab y v)).via (ora k)) s.2.2
  last a s := (· || s.2.2.2.2.lost) <$> inside Λ (Λ.last a s.2.2.2.1)
variable (N)
def keyed : Game (I × (Host N → Bytes)) (Up.Reply B N) α := atop (N := N) K nb f Λ S 0 (fun _ => hosts K) fun k => fun
  | .dec a y => pure (K.dec (k.sk a) y) | .table s x => pure (f k.pk (k.table s).2 x) | .named _ x => pure (f k.pk 0 x)
variable {N}
/-- The position of the slot `s` in a fixed order of all slots. -/
def place (s : Slot N) : ℕ := Fintype.equivFin _ s
def toKem (s : Slot N) := atop (R' := fun _ : Bytes => Option Block) K nb f Λ S 1
  (fun c₀ : Bytes × Bytes × Block => (fun w : (Host N → Wide) × (Slot N → Block) × (Slot N → Block) =>
    let k := Drawn.of K w.1 w.2.1; let pk := Function.update k.pk s.1 c₀.1
    ⟨pk, k.sk, fun s' => if s' = s then c₀.2 else let c := K.enc (pk s'.1) (w.2.1 s')
      (c.1, if place s' < place s then w.2.2 s' else c.2)⟩) <$> sample (Common.unif _)) fun k => fun
  | .dec a y => if a = s.1 then (fun r : Option Block => r.getD 0) <$> Common.call (Sum.inl y)
      else pure (K.dec (k.sk a) y)
  | .table s x => pure (f k.pk (k.table s).2 x) | .named _ x => pure (f k.pk 0 x)
variable (N)
def toTable := atop (R' := fun y : Slot N × Public N × Input G T => y.2.2.Val) K nb f Λ S 1 (fun _ : Unit => hosts K) fun k => fun
  | .dec a y => pure (K.dec (k.sk a) y) | .table s x => Common.call (Sum.inl (s, k.pk, x)) | .named _ x => pure (f k.pk 0 x)
def toPair := atop (N := N) (R' := fun y : Known G T × Public N × Input G T => y.2.2.Val) K nb f Λ S 2 (fun _ : Unit => hosts K) fun k => fun
  | .dec a y => pure (K.dec (k.sk a) y) | .table s x => Common.call (Sum.inr (Sum.inr (Ora.table s x)))
  | .named n x => Common.call (Sum.inl (n, k.pk, x))
variable (A : I × (Host N → Bytes) → Common.Prog (Up B N) (Up.Reply B N) α)
def joint (k : Block) (y : Public N × Input G T) : y.2.Val := f y.1 k y.2
def links : ℝ := Fintype.card (Slot N) * K.fail +
  #{p : Slot N × Slot N | place p.1 < place p.2 ∧ p.1.1 = p.2.1} * K.clash +
  ∑ s : Slot N, K.cca ((toKem K nb f Λ S s).run A) + prf (joint N f) ((toTable N K nb f Λ S).run A) +
  prf (joint N f) ((toPair N K nb f Λ S).run A) + nb / 2 ^ 256
def given : Game (I × Drawn N) R₀ α := { Λ with
  first := fun _ => do let k ← hosts K; let y ← Λ.first k.pk; pure ((y.1, k), y.2) }
def plain (B : Net G T I R₀) : Layer (I × (Host N → Bytes)) (Up.Reply B N) α (I × Drawn N) R₀ α where
  σ := Drawn N × Notes N T × B.μ × Vault N T
  Z := Ora N T
  V := Ora.Reply
  ν _ := Common.unif _
  first i := pure ((i.1, i.2.pk), i.2, .init, B.notes i.1, .empty)
  host x s := let k := s.1; let tab := (k.table · |>.1)
    let run {γ : Type} (p : Coin.Prog Q₀ R₀ γ) : Common.Prog (Q₀ ⊕ Ora N T) (Two R₀ Ora.Reply) γ :=
      (ofCoins p).via fun y => Common.call (Sum.inl y)
    (fun r : (x.Reply × Notes N T) × B.μ × Vault N T => (r.1.1, k, r.1.2, r.2)) <$>
    (ofCoins (layer K nb false k.pk tab x s.2.1)).serve (fun
      | .aim x, w => (·, w) <$> run (B.aim x w.1)
      | .go x v, w => (fun r => (r.1, r.2, w.2)) <$> run (B.go x v w.1)
      | .ora x, w => (·, w) <$> Common.call (Sum.inl x)
      | .logged .., w => pure (true, w) | .sealed .., w => pure (0, w) | .refit _ _ _ _ r, w => pure (r, w)
      | .svc y, w => (fun r => (r.1, w.1, r.2)) <$> (ofCoins (vault (f k.pk) 3 tab y w.2)).via fun
        | .dec a y => pure (K.dec (k.sk a) y) | y => Common.call (Sum.inr y)) s.2.2
  last a _ := pure a

def Linked : Prop := ∀ (G : Setup) (T : Kinds) (I Q₀ α : Type) (R₀ : Q₀ → Type) (N : Hosts G)
  (Λ : Layer I R₀ α (Public N) Nothing Bool) (B : Net G T I R₀) (S : Sight B Λ.σ) K nb f A,
  (∀ p, ∃ g : Ghost S.tabled, Lawful (below (started Λ p)) 0 g ∧ ∀ a z, g.lost z → (started Λ p).fin a z = 1) →
  (keyed N K nb f Λ S).chance A ≤ links N K nb f Λ S A + (given N K Λ).chance ((plain N K nb f B).run A)
/-- Whether a call is a call of an oracle of the game below. -/
def Up.isOra {N : Hosts G} {B : Net G T I R₀} : Up B N → Bool | .ora _ => true | _ => false
def Passing : Prop := ∀ (G : Setup) (T : Kinds) (I Q₀ α : Type) (R₀ : Q₀ → Type) (N : Hosts G) K nb (f : Public N → Prf G T),
  (∀ (B : Net G T I R₀) w m, B.Costs w m → let L := plain (α := α) N K nb f B
    (∃ ans, L.Reads Up.isOra B.free (fun _ => ()) ans id) ∧
    L.Steps Up.isOra (Sum.elim B.free fun _ => true) (fun _ => True) (2 * w + 1024) ∧
    L.Steps Up.isOra (onBelow (!B.free ·)) (fun _ => True) (2 * m)) ∧
  ∀ (Λ : Layer I R₀ α (Public N) Nothing Bool) (B : Net G T I R₀) (S : Sight B Λ.σ) c, Λ.Profile B.free (fun _ => false) c →
    ∀ (ι Q' : Type) (R' : Q' → Type) level start ora,
      (atop (N := N) (ι := ι) (R' := R') K nb f Λ S level start ora).Profile Up.isOra (fun _ => false) c
end MoulinUnaided.Whole.Pairwise.OnHosts
