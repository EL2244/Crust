import Flurry.Witness.JoinClaims
/-! # An honest run of the full game reaches a signature

An honest coordinator plays the game of `Setup.Unforgeable` in any group: it fixes the list, lets the makers join, makes a key on
true sums, collects the vouches, moves some signers to new processes and runs one session. `Reaches` says that each session on
vectors that passes the verifier's bounds, with a gap under `γ₂`, can occur in the game, with its own key and signature as the
output. `RowsSign` gives such sessions on the rows of the specification, with ML-DSA-65 as the identity scheme.

The claims hold for each pair of functions in place of `H` and `G`, so no lucky answer of a hash carries the run. The chance on random
oracles follows, and says less, since a constant function has a positive chance there. No claim gives a rate of success.
Corrupt parties take no part in the run, all openings are 0, the list's name, the salts and the terms are empty, and no process restarts after a crash. -/
noncomputable section
open Common
namespace Flurry.Wit.Full
open Classical Finset Function Setup Strong
variable {G : Setting} {I : SigScheme Bytes fun _ => Out} {K : Kem Bytes (fun _ => Out) PairKey} {α : Type}

/-- A pair of functions in place of `H` and `G`. -/
abbrev Tables (G : Setting) := (z : Bytes ⊕ GIn G) → Low G z
abbrev Tables.H (g : Tables G) : Bytes → Out := fun y => g (.inl y)
/-- The full game as a program that calls both hashes, with the event `E` read at its end. -/
def game (S : Strings G K) (𝒜 : Adversary G I K 1) (E : Many G 1 × Prop × Desk G I K → Prop → Mem G → Prop) :
    Prog (Bytes ⊕ GIn G) (Low G) Prop := do
  let id ← (each G.N fun _ => I.keygen).via fun y => call (Sum.inl y)
  let kem ← (each G.N fun _ => K.keygen).via fun y => call (Sum.inl y)
  let own ← sample (unif _); let a ← sample (unif (Rho × Mat))
  let y ← (front S False (fun i => (kem i).1) own (fun i => (id i).1) 𝒜 a).serve
    (keyedBelow (fun i => (id i).2) (fun i => (kem i).2) a) (.empty, ⟨Mem.named, 0, 0, 0⟩)
  let r ← readingAll (real a.2) a.2 (fun _ ok _ m _ => E y.1 ok m) a.1 y.1.1 y.2.2
  pure (r.1 y.2.1 r.2)
/-- The probability of a true result when both hashes are random oracles. -/
def chanceOf (p : Prog (Bytes ⊕ GIn G) (Low G) Prop) : ℝ := Pr (aside GIn.law p)
/-- At the event `Wins` it is the game of the bound. -/
def Same : Prop := ∀ G I K (S : Strings G K) (𝒜 : Adversary G I K 1), Setup.chance S 𝒜 = chanceOf (game S 𝒜 Wins)
/-- The program can return `a` when the functions `g` answer its calls. -/
def May {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Z V α) (a : α) : Prop := fixed g p a ≠ 0

/-! ## The coordinator -/
/-- The makers, the signers, the signers that move to a new process before the session, and the formatted message. -/
structure Roles (G : Setting) where (D S R : Finset (Party G)) (msg : Bytes)
/-- The reserve that a signer pays at Reveal. -/
def Roles.cost (e : Roles G) : ℕ := charge (G.P * 2 ^ 32) (#e.S - G.T + 1)
/-- There are `T` or more signers, all of them makers. The game allows the offers to open, no party up to the last maker is
corrupt, and a maker's first budget covers the reserve. -/
def Roles.Ok (e : Roles G) : Prop := G.T ≤ #e.S ∧ e.S ⊆ e.D ∧ e.R ⊆ e.S ∧ #e.D ≤ G.U ∧ (∀ j ∈ e.D, ∀ i ≤ j, i ∉ G.C) ∧
  e.cost ≤ initial G.T (G.row #e.D).B #e.D
/-- A coordinator stops at the first refused move. -/
abbrev Plan (G : Setting) (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey) :=
  OptionT (Prog (Move G I K) Move.Reply)
def move (x : Move G I K) : Plan G I K x.Value := OptionT.mk (call x)
def ask (x : Call G) : Plan G I K x.Value := move (.core x)
/-- It also stops if a vouch or a response is missing. -/
def got (o : Option α) : Plan G I K α := OptionT.mk (pure o)
/-- Runs `f` for the parties of `D` in order. The entries of other parties are `a`. -/
def among {M : Type → Type 1} [Monad M] (D : Finset (Party G)) (a : α) (f : Party G → M α) : M (Party G → α) :=
  each G.N fun j => if j ∈ D then f j else pure a
/-- The number of parties of `D` before `j`. The game numbers states in the order in which they arise. -/
def place (D : Finset (Party G)) (j : Party G) : ℕ := #{i ∈ D | i < j}
/-- What the coordinator keeps of a key: the string to vouch for, the vector `t`, the digests, and each maker's sum of dealings
and tag for Enter. -/
structure Made (G : Setting) where (r : Vouch G) (t : Vec 6 Fq) (ds : Party G → Dig) (dealt : Party G → Share) (v : Party G → Tag)
variable (e : Roles G)
/-- The makers offer, open, agree, finish and check. The coordinator sends the true sums and reads `t` off the openings. -/
def makeKey (a : Rho × Mat) : Plan G I K (Made G) := do
  let o ← among e.D 0 fun j => ask (.offer [] j)
  let p : Opening G := ⟨[], e.D, fun j => (o j).1.1, [], []⟩
  let kid ← ask (.g (.key p)); let r := byPlace e.D (← ask (.g (.turn kid)))
  let sum := ∑ j ∈ e.D, rot (r j) (o j).1.2
  let sp ← among e.D 0 fun j => ask (.open (place e.D j) p sum)
  let tag ← among e.D 0 fun i => among (e.D.erase i) 0 fun j => ask (.agree (place e.D i) j)
  let dealt (i : Party G) := ∑ j ∈ e.D, rot (r j) ((o j).2 i)
  let v ← among e.D 0 fun i => ask (.finish (place e.D i) sp (dealt i))
  let _ ← among e.D () fun i => ask (.check (place e.D i) fun j => tag j i)
  let pad ← among e.D 0 fun j => ask (.g (.commit (.piece [] j) (sp j)))
  let t := plain (sum - ∑ j ∈ e.D, rot (r j) (pad j).2)
  pure ⟨⟨e.D, kid, (PK.of a t).encode, []⟩, t, p.ds, dealt, v⟩
/-- A new process of each party of `R` enters, and the old one, which still runs, hands it the reserve as a gift. Gifts from peers do
not run here. -/
def handOver (k : Made G) : Plan G I K (Party G → Unit) := among e.R () fun i => do
  let nu ← ask (.enter [] i k.r k.ds (k.dealt i) (k.v i))
  let tag ← ask (.give (place e.D i) i nu e.cost)
  let _ ← ask (.take (#e.D + place e.R i) {i} (fun _ => e.cost) fun _ => tag)
/-- The number of the key with which a signer signs, and of its token. -/
def Roles.key (i : Party G) : ℕ := if i ∈ e.R then #e.D + place e.R i else place e.D i
def Roles.token (i : Party G) : ℕ := #e.D + #e.R + place e.S i
/-- The signers commit, reveal on the true sum and answer. The coordinator adds the responses and the steering shift, and makes
the hints from public values. -/
def session (A : Mat) (k : Made G) : Plan G I K Sig := do
  let o ← among e.S 0 fun i => ask (.commit (e.key i))
  let mu ← muOf (fun y => ask (.h y)) k.r.pk e.msg
  let L (i : Party G) := (o i).1
  let g := byPlace e.S (← ask (.g (.spin k.r.kid mu [] e.S L)))
  let sum := ∑ i ∈ e.S, rot (g i) (o i).2
  let sd ← among e.S 0 fun i => ask (.reveal (e.key i) (e.token i) [] e.S L sum e.msg)
  let zs ← among e.S 0 fun i => do got (← ask (.answer (e.token i) sd)).1
  let pad ← among e.S 0 fun i => ask (.g (.commit (.token k.r.kid i) (sd i)))
  let W := dec (lowPart (G.row #e.D).b (sum - ∑ i ∈ e.S, rot (g i) (pad i).2))
  let κ : ZMod 512 := (ShortLived.pick (G.row #e.D).R A W).val
  let V := W + rot κ (ShortLived.column A)
  let ch ← challengeOf (fun y => ask (.h y)) mu (highBits V)
  let z := ∑ i ∈ e.S, zs i + rot κ (Pi.single 0 1)
  let w := A.app z - scale ch.2 (scaleUp (high k.t))
  pure ⟨ch.1, z, makeHint (V - w) w⟩
/-- **The honest coordinator.** `blank` fills the places that no step reads, and stands in at Join where a lower party's ciphertext or signature is missing. -/
def coordinator (blank : K.CT × I.Sig) : Adversary G I K 1 := fun i =>
  (·.getD ⟨⟨⟨∅, 0, [], []⟩, ⟨0, 0, 0⟩, [], 0, Nat.zero_le _, Fin.elim0⟩, ∅, fun _ => blank.2⟩) <$> OptionT.run do
    let c ← move (.list [] i.2.1 i.2.2)
    let _ ← among e.D () fun j => move (.join j fun l => ((c l j).bind fun y => y.2.map (y.1, ·)).getD blank)
    let k ← makeKey e i.1
    let v ← among e.D blank.2 fun j => do got (← move (.vouch (place e.D j)))
    let _ ← handOver e k
    let sg ← session e i.1.2 k
    pure ⟨⟨k.r, .of i.1 k.t, e.msg, 1, le_rfl, fun _ => sg⟩, e.D, v⟩
/-- It meets the premises of the bound on moves and on calls of the hashes. -/
def Counts : Prop := ∀ G I K (e : Roles G) blank, let 𝒜 := coordinator (I := I) (K := K) e blank
  Moves 𝒜 (G.N ^ 2 + 12 * G.N + 1) (3 * G.N) G.N ∧ ∀ i, Law.Calls Move.isHash (𝒜 i) (2 * G.N + 7)
/-- The certificate passes on vouches that all makers made, and the one signature passes the verifier with its limit of 55 hints.
All signers bound one request on the message, and answered it at the challenge `c`, which lies under the peak. -/
def Signed (c : Fin 256 → ℤ) (y : Many G 1 × Prop × Desk G I K) (ok : Prop) (m : Mem G) : Prop :=
  y.2.1 ∧ (∀ x ∈ y.2.2.passed, (x.1, x.2.1) ∈ y.2.2.signed) ∧ (∀ j ∈ e.D, (j, y.1.r) ∈ m.vouched) ∧
  ok ∧ y.1.m = 1 ∧ (∀ i, Common.weight (y.1.sig i).h ≤ 55) ∧ y.1.msg = e.msg ∧ G.Peak c ∧
  ∃ ct ∈ complete m y.1.r e.msg, ct.S = e.S ∧ ∀ i ∈ e.S, (i, ct, c) ∈ m.charged

/-! ## The session on vectors -/
/-- The seed and the matrix, a piece and a nonce for each party, and the words that turn pieces and nonces. -/
structure Draws (G : Setting) where (a : Rho × Mat) (x y : Party G → Pair) (turn spin : Fin G.N → ZMod 512)
variable (H : Bytes → Out) (u : Draws G)
/-- The samplers can give these pieces and nonces. -/
def Possible : Prop := (∀ j ∈ e.D, G.piece (u.x j) ≠ 0) ∧ ∀ j ∈ e.S, (G.row #e.D).nonce (u.y j) ≠ 0
def key : Vec 6 Fq := ∑ j ∈ e.D, rot (byPlace e.D u.turn j) (image u.a.2 (u.x j))
/-- The sum of the rounded images of the nonces, the shift that steers it, and the steered sum. -/
def nonces : Vec 6 Fq := dec (∑ j ∈ e.S, rot (byPlace e.S u.spin j) (enc (G.row #e.D).b (image u.a.2 (u.y j))))
def shift : ZMod 512 := (ShortLived.pick (G.row #e.D).R u.a.2 (nonces e u)).val
def commitment : Vec 6 Fq := nonces e u + rot (shift e u) (ShortLived.column u.a.2)
def mu : Bytes := take 64 (H (take 64 (H (PK.of u.a (key e u)).encode) ++ e.msg))
def tilde : Bytes := take 48 (H (mu e H u ++ w1Encode (highBits (commitment e u))))
def challenge : Fin 256 → ℤ := sampleInBall (H (tilde e H u))
/-- The sum of the nonces, the challenge times the key, and the shift. -/
def response : Share := ∑ j ∈ e.S, rot (byPlace e.S u.spin j) (modq (u.y j).1) +
  scale (challenge e H u) (∑ j ∈ e.D, rot (byPlace e.D u.turn j) (modq (u.x j).1)) + rot (shift e u) (Pi.single 0 1)
/-- What the verifier computes in place of the steered sum. -/
def near : Vec 6 Fq := u.a.2.app (response e H u) - scale (challenge e H u) (scaleUp (high (key e u)))
def signature : Sig := ⟨tilde e H u, response e H u, makeHint (commitment e u - near e H u) (near e H u)⟩
/-- The challenge lies under the peak, the response is short, the gap is under `γ₂`, and 55 hints are enough. -/
def Passes : Prop := G.Peak (challenge e H u) ∧ size (centred (response e H u)) < 524288 - 196 ∧
  size (centred (commitment e u - near e H u)) < 261888 ∧ Common.weight (signature e H u).h ≤ 55
/-- The key id, and the word of `G` that turns the nonces, when all openings are 0. -/
def kidAt (g : Tables G) : Dig :=
  g (.inr (.key ⟨[], e.D, fun j => if j ∈ e.D then (g (.inr (.commit (.piece [] j) 0))).1 else 0, [], []⟩))
def spinAt (g : Tables G) : Fin G.N → ZMod 512 := g (.inr (.spin (kidAt e g) (mu e g.H u) [] e.S
  fun j => if j ∈ e.S then (g (.inr (.commit (.token (kidAt e g) j) 0))).1 else 0))
/-- The words of the draws are those that `G` gives in this run. -/
def Words (g : Tables G) : Prop := u.turn = g (.inr (.turn (kidAt e g))) ∧ u.spin = spinAt e u g
/-- The parties' lasting keys, and the ciphertext and secret from each party to each other one. -/
structure Keys (G : Setting) (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey) where
  (id : Party G → I.PK × I.SK) (kem : Party G → K.EK × K.DK) (link : Party G → Party G → K.CT × PairKey)
/-- Under `H` the schemes can give these keys. Each identity key can sign each string so that the test passes. The ciphertexts to one
party differ, and each can decapsulate to its secret. -/
def Keys.Work (Λ : Keys G I K) (H : Bytes → Out) : Prop :=
  (∀ i, May H I.keygen (Λ.id i) ∧ ∀ m, ∃ s, May H (I.sign (Λ.id i).2 m) (some s) ∧ May H (I.verify (Λ.id i).1 m s) True) ∧
  ∀ j, May H K.keygen (Λ.kem j) ∧ (Injective fun i => (Λ.link i j).1) ∧
    ∀ i, May H (K.encaps (Λ.kem j).1) (Λ.link i j) ∧ May H (K.decaps (Λ.kem j).2 (Λ.link i j).1) (Λ.link i j).2
/-- The run is signed under these public identity keys and on these ciphertexts of honest parties, and its output is the key and the signature of the session on vectors. -/
def Outputs (Λ : Keys G I K) (y : Many G 1 × Prop × Desk G I K) (ok : Prop) (m : Mem G) : Prop :=
  Signed e (challenge e H u) y ok m ∧ y.1.pk = .of u.a (key e u) ∧ (∀ i, y.1.sig i = signature e H u) ∧
  (y.2.2.vk = fun i => (Λ.id i).1) ∧ ∀ i j, i ∉ G.C → i < j → (y.2.2.sent i j).map (·.1) = some (Λ.link i j).1
/-- **Each session that passes can occur in the game.** Take any group that fits, roles that meet `Ok`, any functions `H` and `G`, any
lasting keys that can work under `H`, and draws that the samplers can give, turned by the words that `G` gives. If the session on vectors passes, the honest run
can output its key and signature under these functions, and so has a positive chance on random oracles. -/
def Reaches : Prop := ∀ (G : Setting) eS, G.Fit eS → ∀ I K (S : Strings G K) (e : Roles G) blank (g : Tables G) (Λ : Keys G I K) u,
  e.Ok → Λ.Work g.H → Possible e u → Words e u g → Passes e g.H u →
  let p := game S (coordinator e blank) (Outputs e g.H u Λ)
  May g p True ∧ 0 < chanceOf p

/-! ## The rows of the specification -/
/-- The draws with the pieces `x` and the words of `G`. The signer `i` draws the nonce whose turned first part is -1 at the first place
and 0 elsewhere, which the steering shift 0 cancels. All other nonces are 0. -/
def lone (g : Tables G) (a : Rho × Mat) (x : Party G → Pair) (i : Party G) : Draws G :=
  let turn := g (.inr (.turn (kidAt e g))); let spin := spinAt e ⟨a, x, 0, turn, 0⟩ g
  ⟨a, x, Pi.single i (rot (-byPlace e.S spin i) (Pi.single 0 (-1)), 0), turn, spin⟩
/-- The turned pieces add up to parts of sizes up to 10,000 and 1,200. -/
def Small : Prop := size (∑ j ∈ e.D, rot (byPlace e.D u.turn j) (u.x j).1) ≤ 10000 ∧
  size (∑ j ∈ e.D, rot (byPlace e.D u.turn j) (u.x j).2) ≤ 1200
/-- Identity keys that ML-DSA-65 can draw, and distinct keys of the toy KEM to each party. -/
def Keys.Drawn {full L} (Λ : Keys G (World.rom.mldsa full Stock.key L 55) openKem) : Prop :=
  (∀ i, ∃ s ∈ Stock.key.support, ∃ a, Λ.id i = ((a, Common.shown full (image a.2 s)), a, s)) ∧
  ∀ j, (Injective fun i => (Λ.link i j).1) ∧ ∀ i, (Λ.link i j).1 = (Λ.link i j).2
/-- **An honest run signs on the rows.** Take up to 128 parties at either budget, fewer than `T` of them corrupt, roles that meet `Ok`, ML-DSA-65 with any cap on its loop as the identity
scheme, and the toy KEM. The premises of the bound hold. Take any matrix, any functions `H` and `G`, any keys (distinct ones of the KEM to each party) that the schemes can
draw, and pieces that the sampler can give and that meet `Small`. If the challenge lies under the peak, the run can end in a
signature under the sum of these pieces. It sets no hint, so it does not test the rows' bits, radius or widths, and its response is
the challenge times the key with no mask. By a Gaussian estimate a drawn key meets `Small` with a chance near 0.996 at 40 makers,
0.72 at 64, 0.12 at 86 and `10^-6` at 128. -/
def RowsSign : Prop := ∀ large N T U (C : Finset (Fin N)), N ≤ 128 → #C < T → let G := Rows.setting large N T U C
  ∀ e : Roles G, e.Ok → ∀ full L, 0 < L → let I := World.rom.mldsa full Stock.key L 55
  G.Fit (1 / 2 ^ 77) ∧ G.Keeps 25 (if large then 6 else 7.5) ∧ Bounded I openKem (2 * L + 4) ∧
  ∀ (S : Strings G openKem) blank (g : Tables G) (Λ : Keys G I openKem) a x, ∀ i ∈ e.S, let u := lone e g a x i
    Λ.Drawn → (∀ j ∈ e.D, G.piece (x j) ≠ 0) → Small e u → G.Peak (challenge e g.H u) →
    let p := game S (coordinator e blank) (Outputs e g.H u Λ)
    Common.weight (signature e g.H u).h = 0 ∧ May g p True ∧ 0 < chanceOf p
/-- The premises on draws can be met: the sampler can give each piece with coefficients up to 143, pieces up to 78 and 9 meet
`Small` under all turns, keys can be drawn, and some answer of `H` gives a challenge of 49 signs under the peak. -/
def Draw : Prop := ∀ large N T U (C : Finset (Fin N)), N ≤ 128 → let G := Rows.setting large N T U C
  (∀ x : Pair, size x.1 ≤ 143 → size x.2 ≤ 143 → G.piece x ≠ 0) ∧
  (∀ (e : Roles G) (u : Draws G), (∀ j, size (u.x j).1 ≤ 78 ∧ size (u.x j).2 ≤ 9) → Small e u) ∧
  (∀ full L, ∃ Λ : Keys G (World.rom.mldsa full Stock.key L 55) openKem, Λ.Drawn) ∧
  ∃ o, sampleInBall o ∈ Ball ∧ G.Peak (sampleInBall o)
/-- The test on the budget holds on the rows if all makers sign, and at the larger budget if `T` passes two thirds of the makers. -/
def Room : Prop := ∀ large N T U (C : Finset (Fin N)) (e : Roles (Rows.setting large N T U C)), N ≤ 128 → T ≤ #e.S →
  e.S = e.D ∨ large ∧ 2 * #e.D < 3 * T → e.cost ≤ initial T (Rows.row large #e.D).B #e.D
/-- The roles with these sets meet `Roles.Ok` on the rows. The message plays no part in it. -/
def Fill (large : Bool) (N T U : ℕ) (C D S R : Finset (Fin N)) : Prop := Roles.Ok (G := Rows.setting large N T U C) ⟨D, S, R, []⟩
/-- The roles can be met: two signers among three makers, two of three beside a corrupt party, 86 signers among 128 makers at
the larger budget, and 86 makers beside 42 corrupt parties at the smaller one. -/
def Meets : Prop := (∀ large, Fill large 3 2 3 ∅ univ {0, 2} {2} ∧ Fill large 3 2 2 {2} {0, 1} {0, 1} {0}) ∧
  Fill true 128 86 128 ∅ univ {i | i.val < 86} {i | i.val < 43} ∧
  Fill false 128 86 86 {i | 86 ≤ i.val} {i | i.val < 86} {i | i.val < 86} ∅
end Flurry.Wit.Full
