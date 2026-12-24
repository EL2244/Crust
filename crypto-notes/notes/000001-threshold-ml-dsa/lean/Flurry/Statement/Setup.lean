import Flurry.Statement.Strong
/-! # The full game: pair keys from a KEM, vouches by signatures

Each party has a lasting identity key and a lasting KEM key. Once the list of all keys is fixed, party `i` encapsulates a secret
to each `j > i` and signs the ciphertext. Party `j` joins on one signed ciphertext from each `i < j`: it tests the signatures, tests
that the ciphertexts differ, and decapsulates. The pair key is `G` on the secret, the list's name, the sender and the receiver, and
the adversary may call `G` at such inputs. The secret serves no other step. A maker vouches for a key by signing it. The verifier holds the list, and
takes a key with `T` vouches from distinct makers, and then stock signatures under that key.

The set-up runs as a layer, `front`, between the adversary and the steps of `Flurry.Statement.Game`. It hands each party its
row of pair keys by the call `name`, which the adversary cannot make, and in this file the parties' code reads that row for
honest peers too. The two schemes are any programs on `H`.

What the game leaves out.
- It has one list, one place for each party and one Join. The name `h` stands for the hash of the list. The adversary picks
  it, and honest parties sign strings under it only for this list and any other string on request. So collisions of the
  list's hash, and a use of a KEM key for a second list, are left out. (`Wit.Replays` and `Wit.Hides` show only that one secret
  gives unequal keys under two labels, and that one of them hides the other.)
- All honest parties run Pair when the list is fixed, on fresh coins. The verifier reads neither terms nor clock. -/
noncomputable section
open Common
namespace Flurry.Setup
open Classical Finset Function Strong
variable (G : Setting) (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey) {w : ℕ}

/-- The byte strings that identity keys sign for a list with the name `h`. -/
structure Strings where (vouch : Bytes → Vouch G → Bytes) (pair : Bytes → Party G × Party G × K.CT → Bytes)
variable {G K}
/-- The forms are injective (vouches on keys of the standard's 1,952 bytes), and no vouch reads as a pair message. -/
def Strings.Apart (S : Strings G K) : Prop :=
  ∀ h, Set.InjOn (S.vouch h) {r | r.pk.length = 1952} ∧ Injective (S.pair h) ∧ ∀ r x, S.vouch h r ≠ S.pair h x
def Strings.Reserved (S : Strings G K) (h m : Bytes) : Prop := (∃ r, m = S.vouch h r) ∨ ∃ x, m = S.pair h x
variable (G K)
/-- The adversary sends a request of the game, fixes the list with the corrupt parties' keys, lets a party join, asks a
maker for its vouch, or asks an honest party to sign another string. -/
inductive Move
  | core (x : Call G) | list (h : Bytes) (vk : Party G → I.PK) (ek : Party G → K.EK)
  | join (j : Party G) (c : Party G → K.CT × I.Sig) | vouch (κ : ℕ) | other (i : Party G) (m : Bytes)
variable {G I K}
abbrev Move.Value : Move G I K → Type
  | core x => x.Value | list .. => Party G → Party G → Option (K.CT × Option I.Sig) | join .. => Unit | _ => Option I.Sig
abbrev Move.Reply (x : Move G I K) : Type := Option x.Value
/-- The steps that use lasting secret keys or fresh coins. Encaps and Decaps name the list, the sender and the receiver. -/
inductive Ext (G : Setting) (K : Kem Bytes (fun _ => Out) PairKey)
  | sign (i : Party G) (m : Bytes) | encaps (h : Bytes) (i j : Party G) (ek : K.EK) | decaps (h : Bytes) (i j : Party G) (c : K.CT)
abbrev Ext.Ans (I : SigScheme Bytes fun _ => Out) : Ext G K → Type
  | sign .. => Option I.Sig | encaps .. => K.CT × PairKey | decaps .. => PairKey
/-- The input of `G` that gives the pair key from the secret `s`. -/
abbrev keyAt (s : PairKey) (h : Bytes) (i j : Party G) : GIn G := .pair s (.key h i j)
/-- The end of a step: the secret of the KEM makes way for the pair key, which `g` reads off `G`. -/
def Ext.hashed {Q : Type} {R : Q → Type} (g : PairKey → Bytes → Party G → Party G → Prog Q R PairKey) :
    (x : Ext G K) → x.Ans I → Prog Q R (x.Ans I)
  | sign .., σ => pure σ
  | encaps h i j _, c => (c.1, ·) <$> g c.2 h i j
  | decaps h i j _, s => g s h i j
/-- What the layer calls: the game below and these steps. -/
abbrev Below (G : Setting) (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey) :=
  Two (Call.Reply (G := G)) (Ext.Ans (G := G) (K := K) I)
/-- The list's name and identity keys, the ciphertexts and keys that honest parties made, the parties that joined, the
strings that honest parties signed, and the signatures that passed a test. -/
structure Desk (G : Setting) (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey) where
  (h : Option Bytes) (vk : Party G → I.PK) (sent : Party G → Party G → Option (K.CT × PairKey)) (joined : Finset (Party G))
  (signed : List (Party G × Bytes)) (passed : List (Party G × Bytes × I.Sig))
def below (x : Call G) : Act (Desk G I K) (Below G I K) x.Value := do need (← up (call (Sum.inl x)))
def ext (x : Ext G K) : Act (Desk G I K) (Below G I K) (x.Ans I) := up (call (Sum.inr x))
def signs (i : Party G) (m : Bytes) : Act (Desk G I K) (Below G I K) (Option I.Sig) := do
  modify fun d => { d with signed := (i, m) :: d.signed }; ext (.sign i m)
/-- A signature test, on `H`. A signature that passes is noted. -/
def passes (i : Party G) (m : Bytes) (s : I.Sig) : Act (Desk G I K) (Below G I K) Unit := do
  test (← up ((I.verify ((← get).vk i) m s).via fun y => (askH y).via fun x => call (Sum.inl x)))
  modify fun d => { d with passed := (i, m, s) :: d.passed }
variable (S : Strings G K) (strict : Prop) (ek : Party G → K.EK) (own : Party G → PairKey)
/-- The layer's steps. The real game has `strict` false. With `strict` true a party joins only on the ciphertexts that its honest
peers made, and takes their keys without decapsulation. -/
def host : (x : Move G I K) → Act (Desk G I K) (Below G I K) x.Value
  | .core x => do
    let d ← get
    test (match x with
      | .name .. | .peek | .vouch _ => False | .offer g i | .enter g i .. => d.h = some g ∧ i ∈ d.joined | _ => True)
    below x
  | .list h vk' ek' => do
    let d ← get; test (d.h = none ∧ ∀ x ∈ d.signed, ¬ S.Reserved h x.2)
    let out ← each G.N fun i => each G.N fun j => if i ∉ G.C ∧ i < j then do
        let c ← ext (.encaps h i j (if j ∈ G.C then ek' j else ek j)); pure (some (c, ← signs i (S.pair h (i, j, c.1))))
      else pure none
    modify fun d => { d with
      h := h, vk := fun i => if i ∈ G.C then vk' i else d.vk i, sent := fun i j => (out i j).map (·.1) }
    pure fun i j => (out i j).map fun y => (y.1.1, y.2)
  | .join j c => do
    let d ← get; let h ← need d.h
    test (j ∉ G.C ∧ j ∉ d.joined ∧ Set.InjOn (fun i => (c i).1) {i | i < j})
    let _ ← each G.N fun i => if i < j then passes i (S.pair h (i, j, (c i).1)) (c i).2 else pure ()
    test (strict → ∀ i < j, i ∉ G.C → (d.sent i j).map (·.1) = some (c i).1)
    let row ← each G.N fun i => if i = j then pure (own j) else if j < i then pure ((d.sent j i).elim 0 (·.2))
      else if strict ∧ i ∉ G.C then pure ((d.sent i j).elim 0 (·.2)) else ext (.decaps h i j (c i).1)
    below (.name j row); modify fun d => { d with joined := insert j d.joined }
  | .vouch κ => do
    let h ← need (← get).h; below (.vouch κ); let x ← need (← below .peek).vouched.head?; signs x.1 (S.vouch h x.2)
  | .other i m => do
    let d ← get; test (i ∉ G.C ∧ ∀ h ∈ d.h, ¬ S.Reserved h m); signs i m
/-- The adversary's output: signatures under a key, with the makers that vouch for it and their vouches. -/
structure Output (G : Setting) (I : SigScheme Bytes fun _ => Out) (w : ℕ) where
  (f : Many G w) (V : Finset (Party G)) (vouches : Party G → I.Sig)
/-- The adversary starts from `ρ`, `A` and the public keys, of which those of corrupt parties play no part. -/
abbrev Adversary (G : Setting) (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey) (w : ℕ) :=
  (Rho × Mat) × (Party G → I.PK) × (Party G → K.EK) → Prog (Move G I K) Move.Reply (Output G I w)
/-- The verifier's test of the certificate: `T` makers or more, each with a vouch that passes. -/
def certified (o : Output G I w) : Act (Desk G I K) (Below G I K) Unit := do
  let h ← need (← get).h; test (o.V ⊆ o.f.r.D ∧ G.T ≤ #o.V)
  let _ ← each G.N fun j => if j ∈ o.V then passes j (S.vouch h o.f.r) (o.vouches j) else pure ()
/-- The layer around the adversary. It gives the signatures, whether the certificate passed, and its desk. -/
def front (vk : Party G → I.PK) (𝒜 : Adversary G I K w) (a : Rho × Mat) :
    Prog (Call G ⊕ Ext G K) (Below G I K) (Many G w × Prop × Desk G I K) := do
  let (o, d) ← (𝒜 (a, vk, ek)).serve (fun x => (host S strict ek own x).run) ⟨none, vk, fun _ _ => none, ∅, [], []⟩
  let (ok, d) ← (certified S o).run d
  pure (o.f, ok.isSome, d)
variable {Z α : Type} {V : Z → Type}
/-- Runs a program against the parties' code, which reads the named rows of keys. `hash` is `H`, `G` is a private oracle, and `e`
does the steps with lasting keys, up to the secrets of the KEM, which are hashed here. The result is read off the program's output, the verifier's test and the history. -/
def run (hash : Bytes → Prog Z V Out) (e : (x : Ext G K) → Prog Z V (x.Ans I))
    (p : Rho × Mat → Prog (Call G ⊕ Ext G K) (Below G I K) (Many G w × Prop × Desk G I K))
    (out : Many G w × Prop × Desk G I K → Prop → Mem G → α) : Prog Z V α := aside GIn.law do
  let a ← sample (unif (Rho × Mat))
  let low : (x : Bytes ⊕ GIn G) → Prog (Z ⊕ GIn G) (Two V GIn.Ans) (Low G x) := fun
    | .inl y => (hash y).via fun z => call (Sum.inl z)
    | .inr x => call (Sum.inr x)
  let (y, s) ← (p a).serve (fun
    | .inl x, s => ((step (real a.2) a.1 a.2 x).run s).via low
    | .inr x, s => (·, s) <$> (((e x).via fun z => call (Sum.inl z)) >>= x.hashed fun s h i j => call (Sum.inr (keyAt s h i j))))
    (.empty, ⟨Mem.named, 0, 0, 0⟩)
  let (r, s') ← (readingAll (real a.2) a.2 (fun _ ok _ m _ => out y ok m) a.1 y.1 s.2).via low
  pure (r s.1 s')
/-- The steps with the parties' own keys, on `H`. -/
def keyed (sk : Party G → I.SK) (dk : Party G → K.DK) : (x : Ext G K) → P (x.Ans I)
  | .sign i m => I.sign (sk i) m
  | .encaps _ _ _ e => K.encaps e
  | .decaps _ _ j c => K.decaps (dk j) c
/-- The certificate passes, and the signatures pass and outnumber the complete requests. -/
def Wins (y : Many G w × Prop × Desk G I K) (ok : Prop) (m : Mem G) : Prop := y.2.1 ∧ Outnumbers y.1 ok m
/-- **The game.** -/
def chance (𝒜 : Adversary G I K w) : ℝ := Pr do
  let id ← each G.N fun _ => I.keygen; let kem ← each G.N fun _ => K.keygen; let own ← sample (unif _)
  run call (keyed (fun i => (id i).2) fun i => (kem i).2) (front S False (fun i => (kem i).1) own (fun i => (id i).1) 𝒜) Wins

/-! ## The reductions -/
/-- **To the identity key of party `p`.** It runs the game with the challenge key at `p`, and outputs a signature of `p` that passed
a test on a string that `p` did not sign. -/
def toEuf [Inhabited I.Sig] (𝒜 : Adversary G I K w) (p : Party G) : I.Forger (Bytes × I.Sig) := fun pk => do
  let onH {β : Type} (x : P β) : Prog (Bytes ⊕ Bytes) (Two (fun _ => Out) fun _ => Option I.Sig) β :=
    x.via fun y => call (Sum.inl y)
  let id ← onH (each G.N fun _ => I.keygen); let kem ← onH (each G.N fun _ => K.keygen); let own ← sample (unif _)
  let e := keyed (fun i => (id i).2) fun i => (kem i).2
  run (fun y => call (Sum.inl y)) (fun
      | .sign i m => if i = p then call (Sum.inr m) else onH (e (.sign i m))
      | x => onH (e x))
    (front S False (fun i => (kem i).1) own (update (fun i => (id i).1) p pk) 𝒜)
    fun y _ _ => ((y.2.2.passed.find? fun x => x.1 = p ∧ (p, x.2.1) ∉ y.2.2.signed).map (·.2)).getD default
/-- The pairs of honest parties, in the order of the hybrids. -/
def pairs (G : Setting) : Finset (Party G × Party G) := {x | x.1 < x.2 ∧ x.1 ∉ G.C ∧ x.2 ∉ G.C}
/-- **To the KEM key of party `j`, for the ciphertext from `i`.** It runs the strict game. Honest pairs before `(i, j)` hash uniform
secrets, the pair `(i, j)` hashes the challenge, and later pairs hash their encapsulated secrets. Whether or not the certificate passes, it accepts if the
signatures pass and outnumber the complete requests, under a key for
which an honest party vouched. -/
def toKem (𝒜 : Adversary G I K w) (x : Party G × Party G) (ch : K.EK × K.CT × PairKey) :
    Prog (Bytes ⊕ K.CT) (Two (fun _ => Out) fun _ => Option PairKey) Prop := do
  let onH {β : Type} (x : P β) : Prog (Bytes ⊕ K.CT) (Two (fun _ => Out) fun _ => Option PairKey) β :=
    x.via fun y => call (Sum.inl y)
  let id ← onH (each G.N fun _ => I.keygen); let kem ← onH (each G.N fun _ => K.keygen)
  let u ← sample (unif (Party G → Party G → PairKey))
  let e := keyed (fun i => (id i).2) fun i => (kem i).2
  run (fun y => call (Sum.inl y)) (fun
      | .encaps h i j k => if (i, j) = x then pure ch.2 else
          (fun c => (c.1, if (i, j) ∈ pairs G ∧ toLex (i, j) < toLex x then u i j else c.2)) <$> onH (e (.encaps h i j k))
      | .decaps h i j c => if j = x.2 then (·.getD 0) <$> call (Sum.inr c) else onH (e (.decaps h i j c))
      | y => onH (e y))
    (front S True (update (fun i => (kem i).1) x.2 ch.1) (fun j => u j j) (fun i => (id i).1) 𝒜)
    fun y => Beyond y.1
/-- A call of `G` for a pair key, as a call of the game. -/
def askKey (s : PairKey) (h : Bytes) (i j : Party G) : Prog (Call G) Call.Reply PairKey :=
  (fun r : Option PairKey => r.getD 0) <$> call (Call.g (keyAt s h i j))
/-- **To the game with ideal set-up.** The layer runs strictly, with lasting keys of its own on `H`, and reads pair keys off the
game's `G`. The game ignores those of honest pairs. -/
def toIdeal (𝒜 : Adversary G I K w) : Player G (Many G w) := fun rho A => do
  let id ← (each G.N fun _ => I.keygen).via askH; let kem ← (each G.N fun _ => K.keygen).via askH
  let y ← (front S True (fun i => (kem i).1) 0 (fun i => (id i).1) 𝒜 (rho, A)).via fun
    | .inl x => call x
    | .inr x => (keyed (fun i => (id i).2) (fun i => (kem i).2) x).via askH >>= x.hashed askKey
  pure y.1

/-! ## The claim -/
def Move.isHash : Move G I K → Bool | core x => x.isHash | _ => false
/-- `𝒜` makes at most `qS` moves that are no hash calls, of which at most `qD` ask for an offer, a token or an invitation, and at most
`v` ask for a Reveal. -/
def Moves (𝒜 : Adversary G I K w) (qS qD v : ℕ) : Prop := ∀ i, (𝒜 i).Calls (!·.isHash) qS ∧
  (𝒜 i).Calls (fun | .core x => x.isDraw | _ => false) qD ∧ (𝒜 i).Calls (fun | .core x => x.isReveal | _ => false) v
/-- Each algorithm of the two schemes calls `H` at most `qI` times, and Verify and Decaps draw nothing. For ML-DSA this
needs a cap on the passes of the signer's loop. -/
def Bounded (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey) (qI : ℕ) : Prop :=
  let all := fun _ : Bytes => true
  I.keygen.Calls all qI ∧ (∀ k m, (I.sign k m).Calls all qI) ∧ (∀ k m s, (I.verify k m s).Calls all qI ∧ NoDraw (I.verify k m s)) ∧
  K.keygen.Calls all qI ∧ (∀ k, (K.encaps k).Calls all qI) ∧ ∀ k c, (K.decaps k c).Calls all qI ∧ NoDraw (K.decaps k c)
/-- The probability that a ciphertext decapsulates to another key. -/
def failure (K : Kem Bytes (fun _ => Out) PairKey) : ℝ := Pr do
  let k ← K.keygen; let c ← K.encaps k.1; pure ((← K.decaps k.2 c.1) ≠ c.2)
/-- The bound `x` of the game with uniform pair keys, after the step from hashes of hidden secrets of 256 bits to such keys. The game
makes `m` hash calls of its own. For a classical adversary with `q` hash calls this is `x + (q + m)/2^256`. The search for a secret is
priced apart from the search for a pair key in `x`, which costs the figures 1 bit on this term, and 2 bits for quantum calls. One
joint step might save them (this step is open). -/
def hashing (r : Rules) (m : ℕ) (x : ℝ) : ℝ := (√(x + r.hideE 1 m (1 / 2 ^ 256)) + r.hideX 1 m (1 / 2 ^ 256)) ^ 2
/-- The bound: forgeries under honest identity keys, IND-CCA and failures of the KEM for each honest pair, the search for a secret of
the KEM at `G`, and the terms of `Strong.IdealBound`, whose lattice terms are ML-DSA-65's own MLWE, SelfTargetMSIS and MSIS. The
set-up's hash calls count among the game's own. -/
def bound [Inhabited I.Sig] (eS a1 a2 : ℝ) (qI : ℕ) (𝒜 : Adversary G I K w) (qS qD v : ℕ) (r : Rules) : ℝ :=
  let r' := r.under id (2 * (qI + 1) * G.N ^ 2 * (qS + 2))
  ∑ p ∈ G.Cᶜ, I.euf World.rom.env (toEuf S 𝒜 p) + ∑ x ∈ pairs G, (K.cca World.rom.env (toKem S 𝒜 x) + failure K) +
    hashing r' (mine G (2 * qS)) (Strong.terms eS a1 a2 (toIdeal S 𝒜) (2 * qS) qD v r')
/-- **Flurry is unforgeable.** Let fewer than `T` parties be corrupt. The probability that a certificate and `m` distinct
signatures on one message pass, while fewer than `m` requests on that message under the vouched string were bound by all their honest
signers, is at most `bound`. -/
def Unforgeable : Prop := ∀ (G : Setting) eS a1 a2, G.Fit eS → G.Keeps a1 a2 →
  ∀ (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (K : Kem Bytes (fun _ => Out) PairKey) (S : Strings G K) qI,
  S.Apart → Bounded I K qI → ∀ (w : ℕ) (𝒜 : Adversary G I K w) qS qD v (r : Rules), Moves 𝒜 qS qD v → r.Bounds Move.isHash 𝒜 →
  chance S 𝒜 ≤ bound S eS a1 a2 qI 𝒜 qS qD v r
/-- The claim for a classical adversary with `q` hash calls, and for a quantum adversary with `q` quantum hash calls in `d`
layers and `h` classical ones, at its classical shadow. -/
def Adversaries : Prop := ∀ (G : Setting) eS a1 a2, G.Fit eS → G.Keeps a1 a2 →
  ∀ (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (K : Kem Bytes (fun _ => Out) PairKey) (S : Strings G K) qI,
  S.Apart → Bounded I K qI → ∀ (w qS qD v q : ℕ),
  (∀ 𝒜 : Adversary G I K w, Moves 𝒜 qS qD v → (∀ i, Law.Calls Move.isHash (𝒜 i) q) →
    chance S 𝒜 ≤ bound S eS a1 a2 qI 𝒜 qS qD v (.counted q)) ∧
  ∀ (𝒜 : Quantum.Attacker _ (Move G I K) Move.Reply (Output G I w)) d h, 𝒜.Caps Move.isHash 1 q d h →
    Moves 𝒜.shadow qS qD v → chance S 𝒜.shadow ≤ bound S eS a1 a2 qI 𝒜.shadow qS qD v (.quantum q d h)
/-- **The reductions' calls.** Against an adversary with `q` hash calls on all paths of its program, the reductions of `Strong` call `H` at most
`q + 3 qS + 7 w` times. Those of this file add `qS` and the calls of the two schemes, and each calls its signing or decapsulation oracle
at most `2 N² (qS + 1)` times. The bounds count hash calls only on the paths whose draws can occur, and `IdealCalls` and `FullCalls` (in `Statement/Calls.lean`) count the calls of `H` under that weaker premise. -/
def Calls : Prop := ∀ (G : Setting) (w q qS qD v : ℕ),
  (∀ ℬ : Player G (Many G w), (∀ rho A, (ℬ rho A).Calls Call.isHash q) → Sends ℬ qS qD v → ∀ τ a t,
    Law.Calls (fun _ => true) (Strong.toSis ℬ τ a t) (q + 3 * qS + 7 * w) ∧ Law.Calls (fun _ => true) (toMsis ℬ a) (q + 3 * qS + 7 * w)) ∧
  ∀ (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (K : Kem Bytes (fun _ => Out) PairKey) (S : Strings G K) qI
    (𝒜 : Adversary G I K w), 0 < G.N → Bounded I K qI → (∀ i, (𝒜 i).Calls Move.isHash q) → Moves 𝒜 qS qD v →
    let m := q + 4 * qS + 7 * w + 2 * qI * G.N ^ 2 * (qS + 2); let n := 2 * G.N ^ 2 * (qS + 1)
    (∀ p pk, Law.Calls Sum.isLeft (toEuf S 𝒜 p pk) m ∧ Law.Calls Sum.isRight (toEuf S 𝒜 p pk) n) ∧
    ∀ x ch, Law.Calls Sum.isLeft (toKem S 𝒜 x ch) m ∧ Law.Calls Sum.isRight (toKem S 𝒜 x ch) n
/-- The count of signing and decapsulation calls follows from the moves alone, so it also holds at the shadow of a quantum
adversary. At the caps of `Figures` it is above `2^79`, and `FewOwnCalls` (in `Statement/Calls.lean`) gives `2^64 + 128` signatures and 128 decapsulations there. -/
def OwnCalls : Prop := ∀ (G : Setting) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (K : Kem Bytes (fun _ => Out) PairKey)
  (S : Strings G K) (qI w qS qD v : ℕ) (𝒜 : Adversary G I K w), 0 < G.N → Bounded I K qI → Moves 𝒜 qS qD v →
  let n := 2 * G.N ^ 2 * (qS + 1)
  (∀ p pk, Law.Calls Sum.isRight (toEuf S 𝒜 p pk) n) ∧ ∀ x ch, Law.Calls Sum.isRight (toKem S 𝒜 x ch) n
/-- The game answers a hash call by one call of its oracles, with no draw and no change of state, as the quantum model asks. -/
def Forwards : Prop := ∀ (G : Setting) (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey) (S : Strings G K)
  strict ek own rho A, Law.Pointwise Move.isHash (Sum.elim Call.isHash fun _ => false) 1
    (fun x : Move G I K => (host S strict ek own x).run) ∧
  Law.Pointwise Call.isHash (fun _ => true) 1 fun x : Call G => (step (real A) rho A x).run
end Flurry.Setup
