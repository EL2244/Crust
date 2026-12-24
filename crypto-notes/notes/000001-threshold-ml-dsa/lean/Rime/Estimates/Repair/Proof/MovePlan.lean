import Rime.Estimates.Repair.Proof.KeyGeneration.Plan
import Rime.Estimates.Repair.Proof.ToolSpec
/-! # Suites 7 and 11: the layers that serve repair

The layer moves plays the inner game over the game below repair. It holds the values of Coins and all hash values
under new seeds in private tables, and it has eight levels. Level 0 computes each call of repair as the game does,
from seeds that the game opened shows. Level 1 gives up on a collision of group identifiers. At level 2 a message to
an honest party has a uniform key in place of the encapsulated one, and at levels 3 and 4 the two hashes of Wrap under
this key are private. At level 5 such a message carries uniform values in place of the wrapped seeds, and the layer
reads at most a difference of seeds for it. At level 6 a mac of a new seed passes only if the layer made it, and at
level 7 the box of a Restore is a private value. Level 7 is toStill, which asks for no seed that honest parties alone
hold. The claims below bound the steps. Seeds goes from the inner game to level 0, Wraps holds the two steps from
level 2 to level 4, Lids goes from level 6 on the game opened to level 7 on the game seeded, and each other step is
one claim. All their terms lie outside the sum over runs. -/
noncomputable section
namespace Rime.Estimates.Repair.Keygen
export Rime.Estimates.Keygen (Barred Pos width HonestParty HiddenKey Hop)
export Rime.Estimates.Repair.Still.Keygen (Fit)
/-- A bound on the calls of one step when a layer of repair stands on one game or layer of key generation, for a signer
whose step makes at most w calls. A layer that also runs the box of secrets needs more, about the square of this
bound. -/
def work (G : Setting) (w : ℕ) : ℕ := 3 * Still.Keygen.work G w
/-- A bound on these calls for N messages, with the first and the last step. -/
def calls (G : Setting) (w N : ℕ) : ℕ := work G w * (N + 2)
end Rime.Estimates.Repair.Keygen
namespace Rime.Estimates.Repair.Moves
open Classical Finset Function Shared.Games Common Rime.Estimates.Repair.Keygen
open Rime.Estimates.Repair.Still (Offer)
open Rime.Estimates.Repair.Still.Keygen (SeedUse Cell Below answer₁ seeded)
variable {G : Setting} {T : Signer G} {α β : Type}
/-- The private tables of the layer. mend holds Coins under a seed, and fresh the other hashes under new seed k. key, wrap
and pad belong to message number m to an honest party. lid gives the mac and the bytes of the box that a Restore
returns at level 7. It is read at the difference d between the restored seeds and those of the first Restore on new
seed k for this group and party. -/
inductive Spot (G : Setting)
  | mend (h : Home G) (gid : Dig) (x : Mend G) | fresh (k : ℕ) (x : SeedUse) | key (m : ℕ)
  | wrap (m : ℕ) (gid : Dig) (j q : ℕ) (ct : G.W.kem.CT) | pad (m : ℕ) | lid (k : ℕ) (gid : Dig) (q : Party G) (d : List Key)
/-- The type of each private value. -/
abbrev Spot.Ans : Spot G → Type
  | mend _ _ x => x.Ans | fresh _ x => x.Ans G | key _ => Key | wrap .. => Dig | pad _ => Fin G.width → Key
  | lid .. => Dig × B (32 * G.width)
/-- The law of each private value. mend and fresh have the law of the hash value that they stand for, and the other values
are uniform. -/
def Spot.law : (c : Spot G) → PMF c.Ans | mend _ _ x => x.law | fresh _ x => x.law G | key _ | wrap .. | pad _ | lid .. => unif _
/-- A program of the layer. It calls the game below repair and the private tables. -/
abbrev Mid (T : Signer G) := Prog (Still.Call T ⊕ Spot G) (Two Still.Call.Reply Spot.Ans)
/-- A call of the game below repair. -/
def below (x : Still.Call T) : Mid T x.Reply := call (Sum.inl x)
/-- A call of a private table. -/
def side (c : Spot G) : Mid T c.Ans := call (Sum.inr c)
/-- A call of the hash of key generation, through the game below. -/
def hash (x : Point G) : Mid T x.Ans := below (.ora (.h x))
/-- How code under the seed h reads the oracles: Coins, the identity seed and the secret of a run come from private
tables, and all other inputs from the game below. -/
def route (h : Home G) : (z : Ora T) → Mid T z.Ans
  | .h (.mend _ gid x) => side (.mend h gid x)
  | .h (.identity _) => side (.fresh (h.getRight?.getD 0) .host)
  | .h (.run _ V r) => side (.fresh (h.getRight?.getD 0) (.run V r))
  | z => below (.ora z)
/-- Honest code under the seed h, as a program of the layer. -/
def text (h : Home G) (p : Y T α) : Mid T (Option α) := p.run.via (route h)
/-- Message number m went from helper i to the key that new seed k made for the group gid and the party q. Its ciphertext
is ct, and it was first sent by signer n of the game below. -/
structure Sent (G : Setting) where (m k : ℕ) (gid : Dig) (i q : Party G) (ct : G.W.kem.CT) (n : ℕ)
/-- A Restore on new seed k for the party q of the group gid made signer n of the game below and returned the box b. -/
structure Lid (G : Setting) where (k : ℕ) (gid : Dig) (q : Party G) (n : ℕ) (b : Box)
/-- The state of the layer. vk, away, pairs, gifts and takes are as in the state of the inner game, and params is the
named description. count is the number of signers below, and signers gives for each signer of the inner game its
number below, its seed, its group and its party. shown lists the keys that publish gave, each with the new seed that
made it. made lists the macs of new seeds with their inputs, near the group identifiers that Check gave with their
public values, and far those of other descriptions. lost says that the layer gave up. -/
structure Over (G : Setting) where
  (vk : Party G → Option G.W.identity.VK) (params : Option (Description G)) (away : List (Description G)) (count : ℕ)
  (signers : List (ℕ × Home G × Dig × Party G)) (pairs : List (ℕ × Dig × Party G)) (shown : List (Dig × Party G × G.W.kem.EK × ℕ))
  (gifts : List (Gift G)) (takes : ℕ) (sent : List (Sent G)) (lids : List (Lid G)) (made : List (ℕ × Dig × ℕ × Bytes × Dig))
  (near : List (Dig × Public G)) (far : List Dig) (lost : Bool)
variable (lv : ℕ) (s : Over G)
/-- It runs Check on r and then f on the group identifier. From level 1 on it gives up if the identifier is one of another
description, or came before with other public values. -/
def checked (r : RecoveryData G) (no : β) (f : Dig → Over G → Mid T (β × Over G)) : Mid T (β × Over G) := do
  match ← s.params.elim (pure none) fun p => text (.inr 0) (check p r) with
  | some g =>
    if 1 ≤ lv ∧ (g.gid ∈ s.far ∨ ∃ y ∈ s.near, y.1 = g.gid ∧ y.2 ≠ r.publicValues) then pure (no, { s with lost := true })
    else f g.gid { s with near := (g.gid, r.publicValues) :: s.near }
  | none => pure (no, s)

/-- The mac and the stream of a box under new seed k. At level 6 it gives up if another input gave the same mac under this
seed. -/
def shut (k : ℕ) (gid : Dig) (j : ℕ) (secret : Bytes) : Mid T ((Dig × B (32 * G.width)) × Over G) := do
  let mac ← side (.fresh k (.mac gid j secret)); let y ← side (.fresh k (.box mac)); let x := (k, gid, j, secret, mac)
  pure ((mac, y), { s with
    made := x :: s.made, lost := s.lost || decide (lv = 6 ∧ ∃ z ∈ s.made, z.1 = k ∧ z.2.2.2.2 = mac ∧ z ≠ x) })
/-- The secret of a box under new seed k, if its mac passes. From level 6 on a mac passes only if shut made it on this
secret. -/
def unshut (k : ℕ) (gid : Dig) (j : ℕ) (b : Box) (tail : Bytes) : Mid T (Option Bytes) :=
  if 6 ≤ lv ∧ ∀ x, (k, gid, j, x, b.2) ∉ s.made then pure none else do
    let secret := xorBytes b.1 (← side (.fresh k (.box b.2))).bytes ++ tail
    if 6 ≤ lv then pure (if (k, gid, j, secret, b.2) ∈ s.made then some secret else none)
    else (fun mac => if mac = b.2 then some secret else none) <$> side (.fresh k (.mac gid j secret))
/-- The box that a Restore returns after it made signer n below. Below level 7 it boxes the seeds of this signer, and
shows them in place of a box if the stream leaves them unchanged. At level 7 the box is a private value. -/
def cover' (k : ℕ) (gid : Dig) (q : Party G) (n : ℕ) : Mid T ((Option Box × List Key) × Over G) :=
  if 7 ≤ lv then do
    let d ← match s.lids.find? fun o => o.k = k ∧ o.gid = gid ∧ o.q = q with
      | some o => (·.getD []) <$> below (.spare n (some o.n) q)
      | none => pure ((held q).map fun _ => 0)
    let y ← side (.lid k gid q d); let b : Box := (y.2.bytes.take (32 * secretLength q), y.1)
    pure ((some b, []), { s with lids := s.lids ++ [⟨k, gid, q, n, b⟩] })
  else do
    let x := (← below (.spare n none q)).getD []; let y ← shut lv s k gid (number q) (flat x)
    let b : Box := (xorBytes (flat x) y.1.2.bytes, y.1.1)
    pure (if b.1 = flat x then ((none, x), y.2) else ((some b, []), { y.2 with lids := s.lids ++ [⟨k, gid, q, n, b⟩] }))

/-- The work that the seed h does for a corrupt party or under another description, from private tables. -/
def labour (h : Home G) (gid : Dig) : (x : Work G) → Mid T (Option x.Reply × Over G)
  | .mend y => (fun r => (some r, s)) <$> side (.mend h gid y)
  | .shut j secret => (fun r => (some r.1, r.2)) <$> shut lv s (h.getRight?.getD 0) gid j secret
  | .unshut j b tail => (·, s) <$> unshut lv s (h.getRight?.getD 0) gid j b tail

/-- The pad of Wrap for the message o, read at the number of helper j, under the uniform key of this message. From level 3
on the inner hash is private, and from level 4 on the pad at the helper that sent the message. -/
def streamOf (o : Sent G) (j : Party G) : Mid T (Fin G.width → Key) :=
  if 4 ≤ lv ∧ j = o.i then side (.pad o.m) else do
    hash (.pad (← if 3 ≤ lv then side (.wrap o.m o.gid (number j) (number o.q) o.ct)
      else do hash (.wrap (← side (.key o.m)) o.gid (number j) (number o.q) o.ct)))
/-- The pad of Wrap under a key that the layer holds. -/
def plain (key : Key) (gid : Dig) (j q : Party G) (ct : G.W.kem.CT) : Mid T (Fin G.width → Key) :=
  (·.getD 0) <$> text (.inr 0) (stream gid q key j ct)
/-- Help by signer n of the game below, which acts for helper i under the seed h. For an honest party q, m numbers the
message and k is the new seed that first showed ek. From level 5 on a message to an honest party carries a private pad
in place of the wrapped seeds. If the same message was sent before, the pad is shifted by the difference between the
seeds of signer n and those of the signer that first sent it. -/
def give (n : ℕ) (h : Home G) (gid : Dig) (i q : Party G) (ek : G.W.kem.EK) (m k : ℕ) : Mid T (Option (Parcel G) × Over G) :=
  if G.W.kem.valid ek then do
    let c := G.W.kem.enc ek (← side (.mend h gid (.coin (number i) (number q) ek)))
    let old := s.sent.find? (·.m = m); let o : Sent G := old.getD ⟨m, k, gid, i, q, c.1, n⟩
    let s := if Honest q ∧ old.isNone then { s with sent := s.sent ++ [o] } else s
    if 5 ≤ lv ∧ Honest q then do
      let y := (List.ofFn (← side (.pad m))).take (common i q).length
      let y ← if old.isSome then (fun d => List.zipWith xor y (d.getD [])) <$> below (.spare n (some o.n) q) else pure y
      pure (some (c.1, y), s)
    else do
      let x := (← below (.spare n none q)).getD []
      let y := hide x (← if 2 ≤ lv ∧ Honest q then streamOf lv o i else plain c.2 gid i q c.1)
      pure (if y = x then none else some (c.1, y), s)
  else pure (none, s)
/-- What one message offers to the Restore of new seed k, whose decapsulation key is dk. From level 2 on a ciphertext that
the layer sent to this key is not decapsulated. From level 5 on, if such a ciphertext comes under the number of the
helper that sent it, its seeds are offered by the number of the signer that first sent it and an offset. -/
def offers (k : ℕ) (gid : Dig) (q : Party G) (dk : G.W.kem.DK) (b : Party G × Parcel G) : Mid T (List (Offer G)) :=
  let open' (y : Fin G.width → Key) : List (Offer G) := (common b.1 q).zip ((hide b.2.2 y).map .inl)
  match if 2 ≤ lv then s.sent.find? fun o => o.k = k ∧ o.gid = gid ∧ o.q = q ∧ o.ct = b.2.1 else none with
  | some o => if 5 ≤ lv ∧ b.1 = o.i then
        (fun y => (common b.1 q).zip ((hide b.2.2 y).map fun d => .inr (o.n, d))) <$> side (.pad o.m)
      else open' <$> streamOf lv o b.1
  | none => open' <$> plain (G.W.kem.dec dk b.2.1) gid b.1 q b.2.1

variable [M : Caps]
/-- The key pair of new seed k for the group gid and the party q. -/
def pairOf (k : ℕ) (gid : Dig) (q : Party G) : Mid T (G.W.kem.EK × G.W.kem.DK) := G.W.kem.gen <$> side (.mend (.inr k) gid (.kem (number q)))
/-- It notes a new signer, below and in the inner game, if ok holds. -/
def Over.join (ok : Bool) (h : Home G) (gid : Dig) (i : Party G) : Over G :=
  if ok then { s with count := s.count + 1, signers := s.signers ++ [(s.count, h, gid, i)] } else s
/-- The replies after the layer gave up: oracle calls pass, and each message is refused. -/
def refused : (x : Call T) → Mid T x.Reply
  | .ora z => below (.ora z) | .name _ => pure () | .recover .. | .reload .. => pure (false, []) | .take .. => pure (none, [], [])
  | .start _ | .step .. | .request .. | .away .. | .publish .. | .give .. | .other .. | .bare .. => pure none
/-- How the layer answers each call at level lv. Oracle calls, calls of key generation, requests and away pass to the game
below, and recover passes after checked. The layer serves publish, give, take and reload within the caps on repairs,
with its private tables and the calls spare and adopt. It serves other and bare from its private tables. -/
def act : (x : Call T) → Over G → Mid T (x.Reply × Over G)
  | .ora z, s => (·, s) <$> below (.ora z)
  | .name p, s => if s.params = none ∧ p ∉ s.away ∧ Injective p.keys ∧ ∀ i, Honest i → s.vk i = some (p.keys i) then
      (·, { s with params := p }) <$> below (.name p) else pure ((), s)
  | .start i, s => (·, s) <$> below (.start i)
  | .step m r, s => (·, s) <$> below (.step m r)
  | .recover i r, s => if Honest i then checked lv s r (false, []) fun gid s =>
      (fun y => (y, s.join y.1 (.inl i) gid i)) <$> below (.recover i r) else pure ((false, []), s)
  | .request n l x, s => (·, s) <$> s.signers[n]?.elim (pure none) fun a => below (.request a.1 l x)
  | .away i x, s => (·, if Honest i ∧ ∀ p ∈ s.params, x.root ≠ some (.inl p) then
      { s with away := (x.root.bind Sum.getLeft?).toList ++ s.away } else s) <$> below (.away i x)
  | .publish k r q, s => if k < M.devices ∧ Honest q then checked lv s r none fun gid s =>
      (addPair s.pairs (k, gid, q)).elim (pure (none, s)) fun l =>
        (fun e => (some e.1, { s with pairs := l, shown := (gid, q, e.1, k) :: s.shown })) <$> pairOf k gid q
    else pure (none, s)
  | .give n q ek, s => match s.signers[n]? with
    | some (n', h, gid, i) => if Honest q then
        match addGift s.gifts (h, gid, i, q, ek), s.shown.reverse.find? fun y => (y.1, y.2.1, y.2.2.1) = (gid, q, ek) with
        | some l, some y => give lv { s with gifts := l } n' h gid i q ek (l.idxOf (h, gid, i, q, ek)) y.2.2.2
        | _, _ => pure (none, s)
      else give lv s n' h gid i q ek 0 0
    | none => pure (none, s)
  | .take k r q l, s => if k < M.devices ∧ Honest q then checked lv s r (none, [], []) fun gid s =>
      match if l.length ≤ G.n ∧ s.takes < M.restores then addPair s.pairs (k, gid, q) else none with
      | some c => do
        let e ← pairOf k gid q; let s := { s with pairs := c, takes := s.takes + 1 }
        let x ← (l.filter fun b => b.2.2.length = (common b.1 q).length).mapM (offers lv s k gid q e.2)
        let y ← below (.adopt r q x.flatten)
        if y.1 then (fun z => ((z.1.1, y.2.1, z.1.2), z.2)) <$> cover' lv { s with count := s.count + 1 } k gid q s.count
        else pure ((none, y.2), s)
      | none => pure ((none, [], []), s)
    else pure ((none, [], []), s)
  | .reload k r q b, s => if k < M.devices ∧ Honest q then checked lv s r (false, []) fun gid s =>
      if b.1.length ≠ 32 * secretLength q then pure ((false, []), s) else if 7 ≤ lv then
        (s.lids.find? fun o => o.k = k ∧ o.gid = gid ∧ o.q = q ∧ o.b = b).elim (pure ((false, []), s)) fun o =>
          (fun y => ((y.1, []), s.join y.1 (.inr k) gid q)) <$> below (.adopt r q ((held q).map (·, .inr (o.n, 0))))
      else do
        (← unshut lv s k gid (number q) b []).elim (pure ((false, []), s)) fun x =>
          (fun y => ((y.1, if y.1 then [] else x), s.join y.1 (.inr k) gid q)) <$>
            below (.adopt r q ((held q).zip ((keys x).map .inl)))
    else pure ((false, []), s)
  | .other h w x, s =>
    if Ours h ∧ (h.isLeft → x matches .mend _) ∧ (∀ p ∈ w.params, s.params ≠ some p) ∧
        (w matches .corrupt _ → ∀ j : Party G, Honest j → number j ≠ x.place) then do
      let gid := (← text h w.gid).getD 0; let far := w matches .foreign ..
      if 1 ≤ lv ∧ far ∧ gid ∈ s.near.map (·.1) then pure (none, { s with lost := true }) else
        labour lv { s with away := w.params.toList ++ s.away, far := if far then gid :: s.far else s.far } h gid x
    else pure (none, s)
  | .bare k x, s => (·, s) <$> if k < M.devices then text (.inr k) (x.answer 0) else pure none
/-- A layer from the inner game to the game below repair. -/
abbrev Between (T : Signer G) := Layer (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G)
  (Party G → Option G.W.identity.VK) (Still.Call.Reply (T := T)) (Forgery G)
/-- The layer at level lv. After it gave up, it hands in the forgery with a context that is too long to win. -/
def moves (T : Signer G) : Between T where
  σ := Over G
  Z := Spot G
  V := Spot.Ans
  ν := Spot.law
  first vk := pure (vk, ⟨vk, none, [], 0, [], [], [], [], 0, [], [], [], [], [], false⟩)
  host x s := if s.lost then (·, s) <$> refused x else act lv x s
  last f s := pure (if s.lost then { f with ctx := List.replicate 256 0 } else f)
/-- The layer that serves the calls of repair by spare and adopt. -/
abbrev toStill (T : Signer G) : Between T := moves 7 T
/-- The game seeded, in which spare shows seeds for an honest party too. -/
def opened (T : Signer G) (c : Win) : Game (Party G → Option G.W.identity.VK) (Still.Call.Reply (T := T)) (Forgery G) :=
  { seeded T c with host := fun x (s : Still.State T) => match x with
      | .spare n o q => pure (s.spared True n o q, s)
      | x => Hop.lower (answer₁ x s) }

/-- A layer from the inner game to the game on the keys of repair. A label names a new seed, a group and a party, and a
tag names a message. -/
abbrev ToLasting (T : Signer G) := Layer (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) Unit
  (Lasting.Reply (K := G.W.kem) (L := ℕ × Dig × Party G) (D := Gift G)) Bool
def Each (P : ∀ {G} (T : Signer G) (_ : Win) (_ : Attacker T) (_ : ℕ → ℝ) (_ : Gains) (_ _ : ℕ), Prop) : Prop :=
  ∀ G (T : Signer G) c C' ld w A (v : Gains) N, Fit T C' ld w → v.Bounds Call.isOra A → Sends Call.isOra A N →
    P T c A (fun lv => (opened T c).chance ((moves lv T).run A)) v N (calls G w N)
def Seeds : Prop := Each fun {G} T c A b v _ n => Hop v n ((game T c).chance A) (b 0) (G.n + M.devices) (G.n + M.devices) 256
def Clashes : Prop := Each fun _ _ _ b v _ n => b 0 ≤ b 1 + v.collide 1 n (1 / 2 ^ 512)
def Kems (toLasting : ∀ {G} (T : Signer G), Win → ToLasting T) : Prop := Each fun {G} T c A b _ _ _ =>
  let B := (toLasting T c).run A
  b 1 ≤ b 2 + ∑ v ∈ range M.keys, ∑ j ∈ range M.perKey,
    (cca G.W.kem ((toLast G.W.kem _ _ M.keys M.perKey v j).run B) + slip G.W.kem ((toSlip G.W.kem _ _ M.keys M.perKey v j).run B))
def Wraps : Prop := Each fun _ _ _ b v _ n =>
  Hop v n (b 2) (b 3) M.messages M.messages 256 ∧ Hop v n (b 3) (b 4) M.messages M.messages 512
def Zeros : Prop := Each fun _ _ _ b _ _ _ => b 4 ≤ b 5 + (M.messages : ℝ) / 2 ^ 256
def Macs : Prop := Each fun _ _ _ b _ N _ => b 5 ≤ b 6 + (N + 1 : ℕ) ^ 2 / 2 ^ 512
def Lids : Prop := Each fun T c A b _ _ _ => b 6 ≤ (seeded T c).chance ((toStill T).run A) + (M.restores : ℝ) / 2 ^ 256
def Heavy : Still.Call T → Bool | .step .. | .recover .. | .request .. | .adopt .. => true | _ => false
def Counts : Prop := ∀ G (T : Signer G) lv, let L := moves lv T
  L.Reads Call.isOra Still.Call.isOra (fun _ => ()) (fun _ => refused) id ∧
  L.Steps Call.isOra (fun _ => true) (fun _ => True) (8 * G.n + 16) ∧
  L.Steps Call.isOra (onBelow (!Still.Call.isOra ·)) (fun _ => True) 2 ∧ L.Steps Call.isOra (onBelow Heavy) (fun _ => True) 1 ∧
  (∀ i, Law.Calls (fun _ => true) (L.first i) 0) ∧ ∀ f s, Law.Calls (fun _ => true) (L.last f s) 0
end Rime.Estimates.Repair.Moves
