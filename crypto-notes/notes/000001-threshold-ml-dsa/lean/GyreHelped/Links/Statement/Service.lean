import GyreHelped.Links.Statement.Kem
/-! # The links of helped Gyre: pair keys, run keys, streams, MACs and nonces

This file states step 0 of helped Gyre's key generation and every later use of its keys as one *link service*, in a real and an
ideal form, for any program that uses it. One random oracle with typed inputs (`Raw`) stands for cSHAKE256 under the labels
that take a key.

**The real service.** In each run of key generation, each honest party takes three steps.
1. `first`: it shows its fresh public key, and sends each peer an encapsulation under the peer's lasting key. The adversary
   names the lasting keys of corrupt peers, as it likes and for each party and run anew.
2. `second`: it takes a fresh key and a ciphertext from each peer, as the adversary delivers them. The *pair key* hashes the
   run, the pair and both secrets, the lower party's first. It sends each peer an encapsulation under the fresh key that it
   took, with a MAC under the pair key on the run, the pair in its direction, both fresh keys and the ciphertext.
3. `third`: it tests all these MACs, and stops for good if one fails. Otherwise the *run key* of each pair hashes the run,
   the pair and both fresh secrets, and the party is *linked*.

A linked party reads streams and other values under its key with a peer (`use`), makes MACs (`tag`), tests the XOR of the
MACs of a set of peers (`test`), and draws nonces. These inputs name the pair in its direction and a value of the client's.
They do not name the run, so the client's value has to, and `lasting` says which of the two keys an input goes under. A
party's key with itself is a private seed of its own, drawn for each run: one that lasts as long as the run's key, and one in
place of a run key. A nonce hashes the lasting private seed, the party, a fresh seed of 32 bytes and a value of the client's (a
helper's task, or a signer's count). The adversary calls the oracle anywhere (`raw`).

**The ideal service** sends the same ciphertexts, and keeps no key for an honest pair. A value under such a key is an entry of
a private table, named by the run, the pair in its direction and the input; a test passes only if each honest author made its
MAC on that input; and a nonce is a fresh entry. A MAC of step 2 is named by the two ciphertexts that the party at hand sent
and took, so that it passes only if both parties took each other's ciphertexts and fresh keys. With a corrupt peer the party
computes its keys as in the real service, except that a key whose ciphertext is that of an honest link, copied by the adversary, is a private
uniform value. A *clash* is one input of one pair that honest parties use in two runs.

**What stays ideal.**
* Corruption is static and nothing is erased. So run keys do no work here: the claims would hold with pair keys in their
  place, and they say nothing on erased run keys under a later corruption.
* KEM keys, the coins of encapsulations and the two private seeds are independent draws, where the design hashes them from the
  party's lasting decapsulation seed and a fresh seed. So the adversary has no call at a fresh seed, the step in which a solver
  of IND-CCA lacks the decapsulation seed is left out, and nothing is claimed for a source of randomness that repeats
  or that the adversary knows.
* A run is named by its number, which stands for the hash of its task and of its one committee. So names of runs do not
  collide, and no two honest parties hold different committees. The adversary may call the oracle under any name, and only the
  runs that start count: at most `S` of them are served, and links are counted over these.
* Honest parties hold each other's true lasting keys, and a lasting key serves step 2 of this one committee alone.
* Input checks of the KEM are left out, which gives the adversary more, and calls are classical.

**The claim** (`Hides`). On the ideal KEM service, a client of the real links returns true no more often than it returns
true or clashes on the ideal links, but for `(4 Q + n²)/2^256` for `Q` calls of the oracle by the adversary and tests of MACs
and `n` links in the runs that start, and `N_n²/2^257` for each honest party that draws at most `N_n` nonces. Equal ciphertexts cost nothing here.
The term `n²/2^256` pays for the tests of step 3 and for secrets or keys of one pair that meet, with room to spare. The last
term pays for a seed that repeats, also where the task or the count would tell the nonces apart. -/
noncomputable section
namespace GyreHelped.Links
open Classical Finset Function Common Common.Channels
open scoped BigOperators

/-- The vocabulary of the links: runs, parties with their order, the members of the committee and the honest ones, the client's
inputs `Y` of values with their types, its inputs `Z` of MACs, what a nonce hashes beside its seeds (`A`), and which inputs go
under the lasting keys. -/
structure Net : Type 1 where
  (R P Y Z A : Type) [finR : Fintype R] [finP : Fintype P] [order : LinearOrder P] (members honest : Finset P)
  (Out : Y → Type) [finOut : ∀ y, Fintype (Out y)] [someOut : ∀ y, Inhabited (Out y)] (lasting : Y ⊕ Z → Bool)
attribute [instance] Net.finR Net.finP Net.order Net.finOut Net.someOut

namespace Net
variable (N : Net) (κ : Capsule Key) (S : ℕ)
/-- A key pair: the lasting one of a party (`none`), or its fresh one in the run that started as number `σ` of at most `S`. -/
abbrev Pair := Option (Fin S) × N.P
/-- A link: the number under which its run started, whether it goes under a fresh key, and an honest sender and another honest
receiver. -/
abbrev Link := {x : Fin S × Bool × N.P × N.P // x.2.2.1 ∈ N.honest ∧ x.2.2.2 ∈ N.honest ∧ x.2.2.1 ≠ x.2.2.2}
variable {S}
/-- The key pair of party `a` that takes encapsulations in the run that started as number `σ`. -/
def pair (σ : Fin S) (fresh : Bool) (a : N.P) : N.Pair S := (if fresh then some σ else none, a)
/-- The key pair under which a link goes. -/
def host (x : N.Link S) : N.Pair S := N.pair x.1.1 x.1.2.1 x.1.2.2.2
/-- The link from `a` to `b`, if both are honest. -/
def link (σ : Fin S) (fresh : Bool) (a b : N.P) : Option (N.Link S) :=
  if h : a ∈ N.honest ∧ b ∈ N.honest ∧ a ≠ b then some ⟨(σ, fresh, a, b), h⟩ else none
/-- The number under which run `r` started, in the list of the runs that started. -/
def slot (S : ℕ) (l : List N.R) (r : N.R) : Option (Fin S) := if h : r ∈ l ∧ l.idxOf r < S then some ⟨l.idxOf r, h.2⟩ else none
/-- The list after a party takes step 1 in run `r`. -/
def enter (l : List N.R) (r : N.R) : List N.R := if r ∈ l then l else l ++ [r]

/-- The inputs of the oracle: a pair key or run key from two secrets, the MAC of step 2, a value, a MAC, and a nonce. -/
inductive Raw
  | pair (fresh : Bool) (r : N.R) (a b : N.P) (s t : Key)
  | link (k : Key) (r : N.R) (a b : N.P) (e e' : κ.EK) (c : κ.CT)
  | use (k : Key) (a b : N.P) (y : N.Y) | tag (k : Key) (a b : N.P) (z : N.Z) | nonce (k : Key) (a : N.P) (seed : Key) (x : N.A)
variable {N κ}
abbrev Raw.Out : Raw N κ → Type | .pair .. | .link .. | .tag .. => Key | .use _ _ _ y => N.Out y | .nonce .. => Digest
def Raw.law : (x : Raw N κ) → PMF x.Out
  | .pair .. | .link .. | .tag .. => unif Key | .use _ _ _ y => unif (N.Out y) | .nonce .. => unif Digest
/-- The input of the key of `a` with `b`, from the secret that `a` sent and the one that it took: the lower party's first. -/
abbrev ordered (fresh : Bool) (r : N.R) (a b : N.P) (mine theirs : Key) : Raw N κ :=
  .pair fresh r (min a b) (max a b) (if a < b then mine else theirs) (if a < b then theirs else mine)
variable (N κ)
/-- The calls of the service. In `use` the flag says whether the input goes from `me` to the peer or back. -/
inductive Ask
  | first (r : N.R) (a : N.P) (keys : N.P → κ.EK) | second (r : N.R) (a : N.P) (fresh : N.P → κ.EK) (cts : N.P → κ.CT)
  | third (r : N.R) (a : N.P) (cts : N.P → κ.CT) (tags : N.P → Key) | raw (x : Raw N κ)
  | use (r : N.R) (me peer : N.P) (out : Bool) (y : N.Y) | tag (r : N.R) (me peer : N.P) (z : N.Z)
  | test (r : N.R) (me : N.P) (S : Finset N.P) (z : N.P → N.Z) (τ : Key) | nonce (r : N.R) (me : N.P) (x : N.A)
/-- Where a party stands in a run's links: before step 1; after it, with what it sent; after step 2, with its pair keys, the
ciphertexts that it sent and took under lasting keys, the fresh keys that it took and the fresh secrets that it sent; linked,
with its pair keys and run keys; or stopped. -/
inductive End
  | idle | first (sent : N.P → Option (κ.CT × Key))
  | second (lasting : N.P → Key) (cts : N.P → Option (κ.CT × κ.CT)) (fresh : N.P → κ.EK) (sent : N.P → Key)
  | linked (lasting run : N.P → Key) | failed
abbrev Ends := N.R → N.P → End N κ
variable {N κ}
abbrev Ask.Reply : Ask N κ → Type
  | .first .. => Option (κ.EK × (N.P → Option κ.CT)) | .second .. => Option (N.P → Option (κ.CT × Key)) | .third .. => Bool
  | .raw x => x.Out | .use _ _ _ _ y => N.Out y | .tag .. => Key | .test .. => Prop | .nonce .. => Digest
def Ends.put (b : Ends N κ) (r : N.R) (a : N.P) (e : End N κ) : Ends N κ := update b r (update (b r) a e)
/-- The key of a linked party with a member of the committee, for an input. -/
def Ends.key (b : Ends N κ) (r : N.R) (me peer : N.P) (x : N.Y ⊕ N.Z) : Option Key := match b r me with
  | .linked l k => if peer ∈ N.members then some (if N.lasting x then l peer else k peer) else none
  | _ => none
/-- Runs `f` for each other member of the committee. -/
def peers {Q β : Type} {R : Q → Type} (a : N.P) (f : N.P → Prog Q R β) : Prog Q R (N.P → Option β) :=
  eachOf fun b => if b ∈ N.members.erase a then some <$> f b else pure none

/-! ## The real service -/
/-- The real service calls the KEM service and the oracle. -/
abbrev Code (N : Net) (κ : Capsule Key) (S : ℕ) := Prog (Kem.Ask κ (N.Pair S) (N.Link S) ⊕ Raw N κ) (Two Kem.Ask.Reply Raw.Out)
variable {S : ℕ}
def kem (x : Kem.Ask κ (N.Pair S) (N.Link S)) : Code N κ S x.Reply := call (R := Two Kem.Ask.Reply Raw.Out) (.inl x)
def oracle (x : Raw N κ) : Code N κ S x.Out := call (R := Two Kem.Ask.Reply Raw.Out) (.inr x)
/-- An encapsulation under the key `e`: the link `x` if the key is an honest peer's own, and else a fresh one. -/
def encapsulate (x : Option (N.Link S)) (e : κ.EK) : Code N κ S (κ.CT × Key) := x.elim (sample (κ.encaps e)) fun x => kem (.link x)
/-- The real service, with the public keys `pub` and each party's two private seeds `own` in each run. Its state holds the
parties' places and the list of the runs that started, of which the first `S` are served. -/
def real (pub : N.Pair S → κ.EK) (own : N.R → N.P → Key × Key) :
    (x : Ask N κ) → Ends N κ × List N.R → Code N κ S (x.Reply × Ends N κ × List N.R)
  | .first r a keys, (b, l) => match b r a, N.slot S (N.enter l r) r with
    | .idle, some σ => if a ∈ N.honest then do
        let sent ← peers a fun p => encapsulate (N.link σ false a p) (keys p)
        pure (some (pub (some σ, a), fun p => (sent p).map (·.1)), b.put r a (.first sent), N.enter l r)
      else pure (none, b, l)
    | _, _ => pure (none, b, l)
  | .second r a fresh cts, (b, l) => match b r a, N.slot S l r with
    | .first sent, some σ => do
      let y ← peers a fun p => do
        let s : Key ← kem (.open (none, a) (cts p))
        let k : Key ← oracle (ordered false r a p (((sent p).map (·.2)).getD 0) s)
        let c ← encapsulate (if fresh p = pub (some σ, p) then N.link σ true a p else none) (fresh p)
        let τ : Key ← oracle (.link k r a p (pub (some σ, a)) (fresh p) c.1)
        pure (k, c, τ)
      pure (some fun p => (y p).map fun y => (y.2.1.1, y.2.2),
        b.put r a (.second (update (fun p => ((y p).map (·.1)).getD 0) a (own r a).1)
          (fun p => (sent p).map (·.1, cts p)) fresh fun p => ((y p).map (·.2.1.2)).getD 0), l)
    | _, _ => pure (none, b, l)
  | .third r a cts tags, (b, l) => match b r a, N.slot S l r with
    | .second lasting _ fresh sent, some σ => do
      let ok ← peers a fun p => (fun (τ : Key) => tags p = τ) <$> oracle (.link (lasting p) r p a (fresh p) (pub (some σ, a)) (cts p))
      if ∀ p, ∀ y ∈ ok p, y then do
        let run ← peers a fun p => do
          let s : Key ← kem (.open (some σ, a) (cts p))
          show Code N κ S Key from oracle (ordered true r a p (sent p) s)
        pure (true, b.put r a (.linked lasting (update (fun p => (run p).getD 0) a (own r a).2)), l)
      else pure (false, b.put r a .failed, l)
    | _, _ => pure (false, b, l)
  | .raw x, u => (·, u) <$> oracle x
  | .use r me p out y, u => (·, u) <$> (u.1.key r me p (.inl y)).elim (pure default) fun k =>
      if out then oracle (.use k me p y) else oracle (.use k p me y)
  | .tag r me p z, u => (·, u) <$> (u.1.key r me p (.inr z)).elim (pure 0) fun k => oracle (.tag k me p z)
  | .test r me T z τ, u => if u.1 r me matches .linked .. then do
      let τs ← eachOf fun p => if p ∈ T then (u.1.key r me p (.inr (z p))).elim (pure 0) fun k =>
        show Code N κ S Key from oracle (.tag k p me (z p)) else pure 0
      pure (τ = ∑ p, τs p, u)
    else pure (False, u)
  | .nonce r me x, u => match u.1 r me with
    | .linked l _ => do let seed ← sample (unif Key); (·, u) <$> oracle (.nonce (l me) me seed x)
    | _ => pure (0, u)
/-- A program over the links, which gets the lasting public keys. -/
abbrev Client (N : Net) (κ : Capsule Key) := (N.P → κ.EK) → Prog (Ask N κ) Ask.Reply Prop
/-- The client on the real links, as a client of the KEM service. -/
def onKem (S : ℕ) (B : Client N κ) : Kem.Client κ (N.Pair S) (N.Link S) := fun pub => do
  let own ← sample (unif (N.R → N.P → Key × Key))
  aside Raw.law (Prod.fst <$> (B fun a => pub (none, a)).serve (real pub own) (fun _ _ => .idle, []))

/-! ## The ideal service -/
/-- The entries of the private table: a key with a corrupt peer on a copied ciphertext, a MAC of step 2 named by the
ciphertexts that its end sent and took, a value or a MAC of an honest pair in a run, and the nonce numbered `n`. -/
inductive Hidden (N : Net) (κ : Capsule Key)
  | key (r : N.R) (fresh : Bool) (a b : N.P)
  | link (r : N.R) (a b : N.P) (cts : Option (κ.CT × κ.CT)) (e e' : κ.EK) (c : κ.CT)
  | use (r : N.R) (a b : N.P) (y : N.Y) | tag (r : N.R) (a b : N.P) (z : N.Z) | nonce (a : N.P) (n : ℕ)
abbrev Hidden.Out : Hidden N κ → Type | .key .. | .link .. | .tag .. => Key | .use _ _ _ y => N.Out y | .nonce .. => Digest
def Hidden.law : (x : Hidden N κ) → PMF x.Out
  | .key .. | .link .. | .tag .. => unif Key | .use _ _ _ y => unif (N.Out y) | .nonce .. => unif Digest
/-- The public and the private table. -/
abbrev Cell (N : Net) (κ : Capsule Key) := Raw N κ ⊕ Hidden N κ
abbrev Cell.Out : Cell N κ → Type := Two Raw.Out Hidden.Out
def Cell.law : (x : Cell N κ) → PMF x.Out | .inl x => x.law | .inr x => x.law
abbrev Tables (N : Net) (κ : Capsule Key) := Prog (Cell N κ) Cell.Out
def pub (x : Raw N κ) : Tables N κ x.Out := call (R := Cell.Out) (.inl x)
def priv (x : Hidden N κ) : Tables N κ x.Out := call (R := Cell.Out) (.inr x)
/-- The state of the ideal service: the parties' ends, the MACs made for honest peers, the inputs that honest pairs used in each
run, the count of nonces, and the runs that started. -/
structure Book (N : Net) (κ : Capsule Key) where
  (ends : Ends N κ) (made : List (Hidden N κ)) (used : List (N.R × N.P × N.P × (N.Y ⊕ N.Z))) (nonces : ℕ)
  (started : List N.R)
def Book.empty : Book N κ := ⟨fun _ _ => .idle, [], [], 0, []⟩
/-- One input of one pair was used in two runs. -/
def Book.Clash (b : Book N κ) : Prop := ∃ x ∈ b.used, ∃ x' ∈ b.used, x.2 = x'.2 ∧ x.1 ≠ x'.1
section Ideal
variable (z : Kem.Seeds κ (N.Pair S) (N.Link S))
/-- The ciphertext of the link `x` with no secret, or a fresh encapsulation under `e`. -/
def enclose (x : Option (N.Link S)) (e : κ.EK) : Tables N κ (κ.CT × Key) :=
  x.elim (sample (κ.encaps e)) fun x => pure ((z.links x).1, 0)
/-- The key of `a` with the peer `p`, from the secret that it sent and the ciphertext that it took: none for an honest peer, a
private value if the ciphertext is that of a link, and else as in the real service. -/
def keyWith (fresh : Bool) (r : N.R) (σ : Fin S) (a p : N.P) (mine : Key) (c : κ.CT) : Tables N κ Key :=
  if p ∈ N.honest then pure 0 else
  if (Kem.owner N.host (fun x => (z.links x).1) (N.pair σ fresh a) c).isSome then priv (.key r fresh a p)
  else pub (ordered fresh r a p mine (κ.decaps (z.keys (N.pair σ fresh a)).2 c))
/-- The ideal service. -/
def ideal : (x : Ask N κ) → Book N κ → Tables N κ (x.Reply × Book N κ)
  | .first r a keys, b => match b.ends r a, N.slot S (N.enter b.started r) r with
    | .idle, some σ => if a ∈ N.honest then do
        let sent ← peers a fun p => enclose z (N.link σ false a p) (keys p)
        pure (some ((z.keys (some σ, a)).1, fun p => (sent p).map (·.1)),
          { b with ends := b.ends.put r a (.first sent), started := N.enter b.started r })
      else pure (none, b)
    | _, _ => pure (none, b)
  | .second r a fresh cts, b => match b.ends r a, N.slot S b.started r with
    | .first sent, some σ => do
      let own := (z.keys (some σ, a)).1
      let cell (p : N.P) (c : κ.CT) : Hidden N κ := .link r a p ((sent p).map (·.1, cts p)) own (fresh p) c
      let y ← peers a fun p => do
        let k ← keyWith z false r σ a p (((sent p).map (·.2)).getD 0) (cts p)
        let c ← enclose z (if fresh p = (z.keys (some σ, p)).1 then N.link σ true a p else none) (fresh p)
        let τ : Key ← if p ∈ N.honest then priv (.link r a p ((sent p).map (·.1, cts p)) own (fresh p) c.1)
          else pub (.link k r a p own (fresh p) c.1)
        pure (k, c, τ)
      pure (some fun p => (y p).map fun y => (y.2.1.1, y.2.2), { b with
        ends := b.ends.put r a (.second (fun p => ((y p).map (·.1)).getD 0) (fun p => (sent p).map (·.1, cts p)) fresh
          fun p => ((y p).map (·.2.1.2)).getD 0)
        made := N.honest.toList.filterMap (fun p => (y p).map fun y => cell p y.2.1.1) ++ b.made })
    | _, _ => pure (none, b)
  | .third r a cts tags, b => match b.ends r a, N.slot S b.started r with
    | .second lasting names fresh sent, some σ => do
      let own := (z.keys (some σ, a)).1
      let ok ← peers a fun p => if p ∈ N.honest then
          (if .link r p a ((names p).map .swap) (fresh p) own (cts p) ∈ b.made then
            (fun (τ : Key) => tags p = τ) <$> priv (.link r p a ((names p).map .swap) (fresh p) own (cts p)) else pure False)
        else (fun (τ : Key) => tags p = τ) <$> pub (.link (lasting p) r p a (fresh p) own (cts p))
      if ∀ p, ∀ y ∈ ok p, y then do
        let run ← peers a fun p => keyWith z true r σ a p (sent p) (cts p)
        pure (true, { b with ends := b.ends.put r a (.linked lasting fun p => (run p).getD 0) })
      else pure (false, { b with ends := b.ends.put r a .failed })
    | _, _ => pure (false, b)
  | .raw x, b => (·, b) <$> pub x
  | .use r me p out y, b => (b.ends.key r me p (.inl y)).elim (pure (default, b)) fun k =>
      if p ∈ N.honest then
        (if out then (·, { b with used := (r, me, p, .inl y) :: b.used }) <$> priv (.use r me p y)
          else (·, { b with used := (r, p, me, .inl y) :: b.used }) <$> priv (.use r p me y))
      else (·, b) <$> if out then pub (.use k me p y) else pub (.use k p me y)
  | .tag r me p t, b => (b.ends.key r me p (.inr t)).elim (pure (0, b)) fun k =>
      if p ∈ N.honest then (·, { b with made := .tag r me p t :: b.made, used := (r, me, p, .inr t) :: b.used }) <$> priv (.tag r me p t)
      else (·, b) <$> pub (.tag k me p t)
  | .test r me T t τ, b => if b.ends r me matches .linked .. then do
      let τs ← eachOf fun p => if p ∈ T then (b.ends.key r me p (.inr (t p))).elim (pure 0) fun k =>
        if p ∈ N.honest then (if .tag r p me (t p) ∈ b.made then priv (.tag r p me (t p)) else pure (0 : Key))
        else show Tables N κ Key from pub (.tag k p me (t p)) else pure 0
      pure ((∀ p ∈ T ∩ N.honest, .tag r p me (t p) ∈ b.made) ∧ τ = ∑ p, τs p,
        { b with used := (T ∩ N.honest).toList.map (fun p => (r, p, me, .inr (t p))) ++ b.used })
    else pure (False, b)
  | .nonce r me _, b => if b.ends r me matches .linked .. then
      (·, { b with nonces := b.nonces + 1 }) <$> priv (.nonce me b.nonces) else pure (0, b)
end Ideal
/-- The chance that the client returns true, or that a clash happens, on the ideal links. -/
def chance (S : ℕ) (B : Client N κ) : ℝ := (Env.random Cell.law).Pr do
  let z ← sample (Kem.seeds κ (N.host (S := S)))
  let y ← (B fun a => (z.keys (none, a)).1).serve (ideal z) .empty
  pure (y.1 ∨ y.2.Clash)

/-- The adversary's calls of the oracle and the tests of MACs. -/
def Ask.guesses : Ask N κ → Bool | .raw _ | .test .. => true | _ => false
/-- The steps that decapsulate. -/
def Ask.opens : Ask N κ → Bool | .second .. | .third .. => true | _ => false
/-- The nonces of party `a`. -/
def Ask.draws (a : N.P) : Ask N κ → Bool | .nonce _ me _ => me = a | _ => false
end Net

/-- **Real links hide their keys.** On the ideal KEM service, a client returns true on the real links at most as often as it
returns true or clashes on the ideal ones, but for guesses of keys and MACs and for seeds that repeat. -/
def Hides : Prop := ∀ (N : Net) (κ : Capsule Key) (B : N.Client κ) (S Q Nn : ℕ), N.honest ⊆ N.members →
  (∀ e, (B e).Calls Net.Ask.guesses Q) → (∀ e a, (B e).Calls (Net.Ask.draws a) Nn) →
  Kem.chance N.host true (Net.onKem S B) ≤ Net.chance S B + (4 * Q + (Fintype.card (N.Link S) : ℝ) ^ 2) / 2 ^ 256 +
    #N.honest * (Nn : ℝ) ^ 2 / 2 ^ 257
/-- **Decapsulations asked for.** Each distinguisher of the KEM asks for at most one decapsulation for each party in each of
the client's steps 2 and 3. -/
def Decaps : Prop := ∀ (N : Net) (κ : Capsule Key) (B : N.Client κ) (S a : ℕ), (∀ e, (B e).Calls Net.Ask.opens a) →
  ∀ m w, (Kem.opener N.host (Net.onKem S B) m w).Calls Sum.isRight (Fintype.card N.P * a)
end GyreHelped.Links
