import Adaptive.Records.Statement
import Adaptive.Records.Statement.Signing
import Adaptive.Tables.Statement
/-! # Lasting links give ideal frames

Each pair of parties that may meet has a *low* and a *high* end. The low end has one key pair of a KEM for this peer
alone, and signs a *card* with both names and the public key. The high end tests the card, encapsulates on coins that
are a function of pair and key, and signs a *capsule* with the names, the key and the ciphertext. The low end
decapsulates only under a capsule that passes. All processes of a party, at all times, get the same keys, coins and
secret. A record's tag and pad are values of a random oracle on the secret, the ciphertext and the cell.

The game is the real game of Adaptive.Tables, whose player is the code of the links around the adversary. There honest
code names the secret that it holds (the sender's, or what the receiver decapsulates), and the box puts in the value.
The adversary gets all public keys and ciphertexts at the start, drives the protocol, carries cards, capsules and
records, picks each context, asks for signatures on any text outside the links, queries the oracle in superposition, and
makes parties fall at any time, which shows their secret keys, seeds and coins. A signature of a fallen party passes
untested, which covers keys that the adversary chose. Toward a key other than the peer's own, the adversary names the
coins. This covers each way to make them that reads no hidden value. Statement/Seeds covers coins from a hidden seed.

The bound has one term of EUF-CMA for each party and one advantage against the KEM for each pair, whatever the number
of processes, restarts, connections and sessions. The solvers never ask for a decapsulation, so these are advantages of
IND-CPA. Their sum, with equal secrets and a search for a secret, is the term find. A classical adversary pays it once,
beside failures and equal ciphertexts. With d layers of quantum queries the bound is at least 4 d find, a factor of 2^66
at d = 2^64. Statement/Weak has the smaller factor of weak tests, and Statement/Static the linear form for fixed falls.

*Left out.* The pairs are named before the run. Seeds and coins are fresh draws, one for each pair, where a specification
derives them from one seed for each party (Statement/Seeds closes this). The protocol's code cannot reach the identity
keys, and an honest key signs each outside text on request. So objects that a protocol signs under the same keys stay
ideal inside the machine. One use of Logged covers all texts, and the later steps start from the logged game, where an
adversary can fetch the strings for such objects by sign. That translation is not stated here. An answer of the oracle is a long string, of which a call shows the part that its cell reads. A secret that is fresh
for a connection and erased later is a part of the context here, so nothing is claimed on reads after an erasure. What
the claim on records leaves out, and what it says of clashes, holds here too. -/
noncomputable section
namespace Adaptive.Records
open Classical Common Function Quantum Tables Net
variable {G I α K S T : Type} {RG : G → Type}

/-- What identity keys sign. -/
inductive Text (E EK CT : Type) | card (e : E) (ek : EK) | capsule (e : E) (ek : EK) (ct : CT) | other (m : Bytes)
/-- The parts of the links: n parties, the pairs E, a signature scheme, a KEM on coins with secrets in K, the encoding of
texts, and the answers Y of the oracle with the part that each cell reads. -/
structure Link (N : Net G RG I α) (K S T : Type) [Fintype T] [Nonempty T] : Type 1 where
  (n : ℕ) (E Sd Cn EK DK CT Y : Type) (Γ : Scheme)
  [finE : Fintype E] [finSd : Fintype Sd] [neSd : Nonempty Sd] [finCn : Fintype Cn] [neCn : Nonempty Cn] [finY : Fintype Y] [neY : Nonempty Y]
  (who : Fin n → N.P) (lo hi : E → Fin n)
  (gen : Sd → EK × DK) (enc : EK → Cn → CT × K) (dec : DK → CT → K)
  (text : Text E EK CT → Bytes) (cut : (z : N.Cell S T) → Y → z.Val)
  apart : ∀ e e', s(who (lo e), who (hi e)) = s(who (lo e'), who (hi e')) → e = e'
  text_inj : Injective text
  cut_law : ∀ z, (unif Y).map (cut z) = z.law
attribute [instance] Link.finE Link.finSd Link.neSd Link.finCn Link.neCn Link.finY Link.neY
variable {N : Net G RG I α} [Fintype T] [Nonempty T] (L : Link N K S T)
namespace Link
/-- The slot lies between the two ends of e. -/
def Joins (e : L.E) (k : N.Slot S) : Prop := s(k.src, k.dst) = s(L.who (L.lo e), L.who (L.hi e))
/-- One key and one encapsulation for each pair. A secret counts beside its own ciphertext and names. -/
abbrev box : Box K :=
  { Sd := L.Sd, Cn := L.Cn, EK := L.EK, DK := L.DK, CT := L.CT, B := L.E, E := L.E, X := L.CT × N.Cell S T, Y := L.Y, ν := 1
    gen := L.gen, enc := L.enc, dec := L.dec, dest := id, may := fun pub x _ e => x.1 = pub.2 e ∧ L.Joins e x.2.slot }

/-! ## Cards and capsules -/
/-- Calls of the signature service, and for the coins or the seed of a pair. -/
inductive Aux | sig (x : L.Γ.Call L.n) | coins (e : L.E) | seed (e : L.E)
abbrev Aux.Reply : L.Aux → Type | .sig x => x.Reply | .coins _ => L.Cn | .seed _ => L.Sd
/-- What an end has taken: the high end a card, beside coins in case the key is not the peer's own, and the low end a capsule. -/
abbrev Setup := (L.EK × L.Cn ⊕ L.CT) × L.Γ.Sig
variable {L}
def Setup.mine (u : L.Setup) (e : L.E) : N.P := L.who (if u.1.isLeft then L.hi e else L.lo e)
def Setup.peer (u : L.Setup) (e : L.E) : N.P := L.who (if u.1.isLeft then L.lo e else L.hi e)
section
variable (fell : N.P → Prop) (pub : L.box.Public)
def aux (x : L.Aux) : Prog L.Aux (Aux.Reply L) (x.Reply L) := call x
/-- The test of a signature of j, which a fallen party passes. -/
def vouched (j : Fin L.n) (t : Text L.E L.EK L.CT) (s : L.Γ.Sig) : Prog L.Aux (Aux.Reply L) Prop :=
  if fell (L.who j) then pure True else aux (.sig (.check j (L.text t) s))
/-- The ciphertext and the secret that an end gets from what it has taken. -/
def accept (e : L.E) : L.Setup → Prog L.Aux (Aux.Reply L) (Option (L.CT × L.box.Place))
  | (.inl (ek, v), s) => vouched fell (L.lo e) (.card e ek) s >>= fun ok => pure (if ¬ ok then none else
      if ek = pub.1 e then some (pub.2 e, .sent e) else some ((L.enc ek v).1, .str (L.enc ek v).2))
  | (.inr ct, s) => vouched fell (L.hi e) (.capsule e (pub.1 e) ct) s >>= fun ok => if ¬ ok then pure none else
      if ct = pub.2 e then pure (some (ct, .got e)) else (fun d => some (ct, .str (L.dec (L.gen d).2 ct))) <$> aux (.seed e)
/-- card and wrap give the signed set-up of a pair, and sign a signature on a text outside the links. The other calls
show secrets of fallen parties. -/
inductive Admin (L : Link N K S T) | card (e : L.E) | wrap (e : L.E) (ek : L.EK) (v : L.Cn) (s : L.Γ.Sig)
  | sign (j : Fin L.n) (m : Bytes) | key (j : Fin L.n) | seed (e : L.E) | coins (e : L.E)
abbrev Admin.Reply : L.Admin → Type
  | .card _ | .sign .. => Option L.Γ.Sig | .wrap .. => Option (L.CT × Option L.Γ.Sig) | .key _ => Option L.Γ.SK
  | .seed _ => Option L.Sd | .coins _ => Option L.Cn
/-- The answers to these calls. -/
def admin : (x : L.Admin) → Prog L.Aux (Aux.Reply L) x.Reply
  | .card e => aux (.sig (.sign (L.lo e) (L.text (.card e (pub.1 e)))))
  | .wrap e ek v s => accept fell pub e (.inl (ek, v), s) >>= fun o => o.elim (pure none) fun y =>
      (fun s' => some (y.1, s')) <$> aux (.sig (.sign (L.hi e) (L.text (.capsule e ek y.1))))
  | .sign j m => aux (.sig (.sign j (L.text (.other m))))
  | .key j => if fell (L.who j) then some <$> aux (.sig (.show j)) else pure none
  | .seed e => if fell (L.who (L.lo e)) then some <$> aux (.seed e) else pure none
  | .coins e => if fell (L.who (L.hi e)) then some <$> aux (.coins e) else pure none
end

/-! ## The game -/
/-- hash queries the oracle. seal sends message i from the end of e that took u, and open hands a record to a process at that end. -/
inductive Call (L : Link N K S T) | pub (x : N.Pub) | hash (k : K) (ct : L.CT) (z : N.Cell S T) | admin (x : L.Admin)
  | «seal» (e : L.E) (u : L.Setup) (i : ℕ) (k : N.Slot S)
  | «open» (e : L.E) (u : L.Setup) (p : N.Pid) (k : N.Slot S) (t : T) (c : N.Body k.hd)
abbrev Call.Reply : L.Call → Type
  | .pub x => x.Reply N | .hash _ _ z => z.Val | .admin x => x.Reply | .seal _ _ _ k => Option (T × N.Body k.hd)
  | .open .. => Option N.View
/-- The adversary gets the protocol's input, the keys and ciphertexts of the pairs, and the identity keys. -/
abbrev Input (L : Link N K S T) := I × L.box.Public × (Fin L.n → L.Γ.PK)
/-- What lies beside the box: the calls of the protocol's code, and the signature service. -/
abbrev Side (L : Link N K S T) := G ⊕ L.Γ.Call L.n
abbrev Side.Reply (L : Link N K S T) : L.Side → Type := Two RG (Scheme.Call.Reply L.Γ L.n)
abbrev Code (L : Link N K S T) := Prog (L.box.Call L.Side) (Box.Call.Reply L.box (Side.Reply L))
def machine {β : Type} (p : Prog G RG β) : L.Code β := p.via fun y => call (Box.Call.other (Sum.inl y))
def keys {β : Type} (p : Prog L.Aux (Aux.Reply L) β) : L.Code β := p.via fun
  | .sig x => call (Box.Call.other (Sum.inr x)) | .coins e => call (Box.Call.sender e) | .seed e => call (Box.Call.receiver e)
/-- A cell under the secret p and the ciphertext ct. -/
def read (p : L.box.Place) (ct : L.CT) (z : N.Cell S T) : L.Code z.Val :=
  (fun y => L.cut z (y.getD (Classical.arbitrary _))) <$> call (Box.Call.hash (M := L.box) (fun _ => p) (ct, z))
/-- The code of the links, with the count of clashes. -/
def code (pub : L.box.Public) : (x : L.Call) → N.St × N.Tally S → L.Code (x.Reply × N.St × N.Tally S)
  | .pub x, s => (fun y => (y.1, y.2, s.2)) <$> machine (N.pub x s.1)
  | .hash k ct z, s => (·, s) <$> read (.str k) ct z
  | .admin x, s => (·, s) <$> keys (admin (N.fell s.1) pub x)
  | .seal e u i k, s => if k.src = u.mine e ∧ k.dst = u.peer e then keys (accept (N.fell s.1) pub e u) >>= fun o =>
      match o, pick fun b => (N.out s.1)[i]? = some (k.src, k.dst, ⟨k.hd, b⟩) with
      | some y, some b => (fun w => (some w, s.1, if k.Bare (N.fell s.1) then s.2 else book s.2 k i)) <$> sealBy (read y.2 y.1) k b
      | _, _ => pure (none, s)
    else pure (none, s)
  | .open e u p k t c, s => if k.dst = u.mine e ∧ k.src = u.peer e ∧ N.owner s.1 p = some k.dst then
      keys (accept (N.fell s.1) pub e u) >>= fun o => o.elim (pure (none, s)) fun y =>
        openBy (read y.2 y.1) k t c >>= fun b => b.elim (pure (none, s)) fun b =>
          (fun v => (some v.1, v.2, s.2)) <$> machine (N.take p k.src ⟨k.hd, b⟩ s.1)
    else pure (none, s)
abbrev Foe (L : Link N K S T) := Attacker L.Input L.Call Call.Reply α
/-- The protocol and the links around the adversary, with its own registers and operations. -/
def player (r : ℕ) (A : L.Foe) : L.box.Player (Side.Reply L) Prop := ⟨A.S, A.start, fun pub =>
  after (machine N.start) fun y => after (keys (aux (.sig .keys))) fun vk =>
    (A.tree (y.1, pub, vk)).serve (code pub) (fun a s => (· ∧ s.2.2 ≤ r) <$> machine (N.win a s.1)) (y.2, fun _ => [], 0)⟩
variable [Fintype K] [Nonempty K]
/-- **The game on real links**: the chance of a win with at most r clashes. -/
def real (E : Env G RG) (r : ℕ) (A : L.Foe) : ℝ := Box.chance Box.State.point (L.Γ.beside L.n False E) (player r A) id

/-! ## From links to records on cells -/
/-- The relay holds all keys. It keeps the last look at the network, the state of the box and the texts that each party was asked to sign. -/
structure Held (L : Link N K S T) where
  (seen : N.Shown) (box : L.box.State) (book : L.Γ.Book L.n)
/-- Its code calls the game on records, and a private table for strings that are no secret of a pair. -/
abbrev Relay (L : Link N K S T) := Prog (N.Real S T ⊕ K × L.CT × N.Cell S T) (Two Real.Reply fun _ => L.Y)
def up (x : N.Real S T) : L.Relay x.Reply := call (Sum.inl x)
/-- Cards, capsules and secrets, from its own keys, with logged signatures. -/
def own {X : Type} {RX : X → Type} : (x : L.Aux) → L.box.State × L.Γ.Book L.n → Prog X RX (x.Reply L × L.box.State × L.Γ.Book L.n)
  | .sig x, s => (fun y => (y.1, s.1, y.2)) <$> Scheme.serve True x s.2
  | .coins e, s => pure (s.1.coins.2 e, { s.1 with seen := insert e s.1.seen }, s.2)
  | .seed e, s => pure (s.1.coins.1 e, { s.1 with seen := s.1.seen ∪ {e' | e' = e} }, s.2)
def Held.run {β : Type} (s : L.Held) (p : Prog L.Aux (Aux.Reply L) β) : L.Relay (β × L.Held) :=
  (fun y => (y.1, ⟨s.seen, y.2.1, y.2.2⟩)) <$> p.serve own (s.box, s.book)
/-- A cell under the secret of a pair is the cell of the game on records. -/
def Held.read (s : L.Held) (p : L.box.Place) (ct : L.CT) (z : N.Cell S T) : L.Relay z.Val :=
  match s.box.symbol (ct, z) 0 p with
  | .inl _ => (·.getD (L.cut z (Classical.arbitrary _))) <$> up (.peek z)
  | .inr k => L.cut z <$> cell (k, ct, z)
def Held.step (s : L.Held) (x : N.Real S T) : L.Relay (x.Reply × L.Held) := do
  let y ← up x
  pure (y, { s with seen := ← up (.pub .look) })
/-- Its answers. Records between parties that have not fallen go to the game below, and it works out the others itself. -/
def Held.host : (x : L.Call) → L.Held → L.Relay (x.Reply × L.Held)
  | .pub (.ask y), s => (·, s) <$> up (.pub (.ask y))
  | .pub x, s => s.step (.pub x)
  | .hash k ct z, s => (·, s) <$> s.read (.str k) ct z
  | .admin x, s => s.run (admin s.seen.fell s.box.pub x)
  | .seal e u i k, s => if k.src = u.mine e ∧ k.dst = u.peer e then s.run (accept s.seen.fell s.box.pub e u) >>= fun o =>
      o.1.elim (pure (none, o.2)) fun y => if k.Bare s.seen.fell then
        (pick fun b => s.seen.heads[i]? = some (k.src, k.dst, k.hd) ∧ s.seen.body i = some ⟨k.hd, b⟩).elim (pure (none, o.2))
          fun b => (fun w => (some w, o.2)) <$> sealBy (o.2.read y.2 y.1) k b
      else (·, o.2) <$> up (.seal i k)
    else pure (none, s)
  | .open e u p k t c, s => if k.dst = u.mine e ∧ k.src = u.peer e ∧ s.seen.owner p = some k.dst then
      s.run (accept s.seen.fell s.box.pub e u) >>= fun o => o.1.elim (pure (none, o.2)) fun y =>
        if k.Bare s.seen.fell then openBy (o.2.read y.2 y.1) k t c >>= fun b => b.elim (pure (none, o.2)) fun b =>
          o.2.step (.pub (.inject p k.src ⟨k.hd, b⟩))
        else o.2.step (.open p k t c)
    else pure (none, s)
variable (L) in
/-- **The relay**, a layer between the adversary and the game on records. -/
def relay : Layer L.Input (Call.Reply (L := L)) α I (Real.Reply (N := N) (S := S) (T := T)) α :=
  ⟨L.Held, K × L.CT × N.Cell S T, fun _ => L.Y, fun _ => unif L.Y, fun i => do
      let b ← sample (L.Γ.start L.n); let z ← sample (unif L.box.Coins); let s := L.box.deal (fun e => (L.gen (z.1 e)).1) z
      pure ((i, s.pub, fun j => (b.key j).1), ⟨← up (.pub .look), s, b⟩),
    Held.host, fun a _ => pure a⟩

/-! ## The claims -/
/-- The calls that may be made in superposition. -/
def queried : L.Call → Bool | .pub (.ask _) | .hash .. => true | _ => false
/-- The classical calls that may hold a string as a key. -/
def keyed : L.Call → Bool | .hash .. | .seal .. | .open .. => true | _ => false
/-- The adversary makes q queries in d layers, and h classical queries and calls on records. Of these, n hand over a
record. The protocol answers a query by one call at most, which the environment answers from a table. -/
structure Fits (E : Env G RG) (A : L.Foe) (a : G → Bool) (q d h n : ℕ) : Prop where
  grows : N.Grows
  counts : A.Meets keyed (Law.Plain queried · 1) q d h
  opens : ∀ i, Law.Calls (· matches .open ..) (A.shadow i) n
  oracle : ∀ y s, Law.Plain a (N.oracle y s) 1
  tabled : Tabled E a
end Link
open Link
/-- A claim on each link, environment, bound r on clashes and adversary that fit. -/
def EachLink (C : ∀ {G I α K S T : Type} {RG : G → Type} {N : Net G RG I α} [Fintype T] [Nonempty T] [Fintype K] [Nonempty K]
    (L : Link N K S T) (_ : Env G RG) (_ : ℕ) (_ : L.Foe) (_ : G → Bool) (_ _ _ _ : ℕ), Prop) : Prop :=
  ∀ (G I α K S T : Type) (RG : G → Type) (N : Net G RG I α) [Fintype T] [Nonempty T] [Fintype K] [Nonempty K]
    (L : Link N K S T) E r (A : L.Foe) a q d h n, Fits E A a q d h n → C L E r A a q d h n
/-- The three steps. Signatures become logged. The player meets the premises of Adaptive.Tables, so that the forms
that end in the table game apply, WBoth and NBoth among them. The game on tables is the game on records around the relay. -/
def Steps : Prop := EachLink fun L E r A a q d h _ => let P := player r A; let E' := L.Γ.beside L.n True E
  real E r A ≤ Box.chance Box.State.point E' P id +
    ∑ j, (L.Γ.scheme _).euf E (Scheme.forger ((Box.game Box.State.point Prop).run P.shadow ()) j) ∧
  (P.Meets Box.strings (Law.Plain (Box.queried (Sum.elim a fun _ => false)) · 1) q d (2 * h) ∧ Tabled E' (Sum.elim a fun _ => false)) ∧
  Box.chance Box.State.entry E' P id = E.Pr ((Net.real r).run (L.relay.run A.shadow) ())
/-- **Lasting links realize frames.** p is the chance over ideal frames, under the simulator around the relay. For a
classical adversary q = d = 0, and the bound is a sum. -/
def Lasts : Prop := EachLink fun {_ _ _ K _ T _ N _ _ _ _} L E r A _ q d h n =>
  let P := player r A; let pairs : ℝ := Fintype.card L.E; let η : ℝ := 8 * (q + 2 * h) / Fintype.card K
  let p := E.Pr (N.ideal ((simulator r).run (L.relay.run A.shadow)))
  let find := (∑ e, Box.advantage (L.Γ.beside L.n True E) P e + pairs * (pairs - 1) / Fintype.card K + η) / (1 - η * (d + 1))
  η * (d + 1) < 1 → real E r A ≤ ∑ j, (L.Γ.scheme _).euf E (Scheme.forger ((Box.game Box.State.point Prop).run P.shadow ()) j) +
    (√(p + (n + r) / Fintype.card T + (find + pairs * L.box.fails + L.box.twins)) + 2 * √(d * find)) ^ 2
/-- The solvers for the KEM ask for no decapsulation. The relay passes each query of the protocol on, makes one move for
each move or record handed over, and answers a query by one call at most, with no draw and no change of state. The limits
of Frugal on calls in superposition hold here too. -/
def Thrifty : Prop := EachLink fun {_ _ _ _ S T _ N _ _ _ _} L _ r A _ _ _ _ _ =>
  (∀ e i, Law.Calls (· matches .inl (.inr _)) ((Box.solver (player r A) e).shadow i) 0) ∧
  (∀ (B : L.Input → Prog L.Call Call.Reply _) i (k : ℕ),
    (∀ o : N.O → Bool, (∀ j, Law.Calls (fun | .pub (.ask y) => o y | _ => false) (B j) k) →
      Law.Calls (fun | .pub (.ask y) => o y | _ => false) (L.relay.run B i) k) ∧
    ((∀ j, Law.Calls (fun | .pub (.act _) | .pub (.inject ..) | .open .. => true | _ => false) (B j) k) →
      Law.Calls (fun | .pub (.act _) | .pub (.inject ..) | .open .. => true | _ => false) (L.relay.run B i) k)) ∧
  Law.Pointwise queried (Sum.elim (fun x : N.Real S T => x matches .pub (.ask _) | .peek _) fun _ => true) 1 (Held.host (L := L))
def LinkClaim : Prop := Logged ∧ Steps ∧ Lasts ∧ Thrifty
end Adaptive.Records
