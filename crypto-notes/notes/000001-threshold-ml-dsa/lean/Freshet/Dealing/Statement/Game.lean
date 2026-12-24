import Freshet.Statement.Views
import Freshet.Dealing.Proof.Names
import RangeKeys.Statement.Game
import RangeKeys.Statement.Progress
/-! # Freshet: the preparation, played against a corrupt coordinator

This game puts in front of the views game of `Freshet.Statement.Views` the preparation that deals what that game
takes as ideal: the lots of each key and nonce, and the rows of the four polynomials of each view. It is the key
generation of range keys (`RangeKeys.Statement.Game` and `RangeKeys.Statement.Full`: deal, check, echo, spares, plan,
opening, vouch) with the changes P1 to P6 of the design, and the coordinator, which is the adversary, plays it.

* **Lots (P1).** A lot of an honest dealer comes from a uniform seed, which a random oracle (`G_draw`) turns into the bits of
  the sampler and the lot's opening. The seed and, for a key lot, the opening are shared at degree `f`. The first part of
  the short vector is shared *packed*: for each of its 256 coefficients and each group of `ν` of its five ring elements, the
  polynomial of degree `e = f + ν - 1` that holds these values at the slots and uniform values at `f` fixed extra points
  (`Packed.share`). A nonce lot has no shared opening: the dealer lists its opening under `G(master, a)` and shares the
  `master` at degree `f`.
* **Rows (P2, P4).** For each view of its session, each dealer draws four polynomials of degree `f` over the lock's field
  and deals their points. The base is the first `T` counted dealers, and the polynomials of a view are those whose rows at
  the base are the base dealers' (`Locks.dealt`). A party's points give its columns. A party outside the base takes as its
  row the polynomial of degree `f` that fits `2f + 1` column values, its own among them. These go under a
  stream that hides them. The specification also tags each under the link; the game lets the coordinator shift each
  value by one of its choice (`decode` adds its shifts), which gives it more. A party's keys, checks and pads read its own
  column at 0, which comes from the base dealers' points.
* **Tests (P3).** A dealer's header holds, for each party, the root of what it deals to that party and the party's mask
  points, under the link's secret salt; its digest gives the weights of the two tests through `G`. At each of `reps`
  repeats (16 in the specification) it publishes each party's score of degree `f`: a mask plus the weighted sum, in range
  keys' product form over chunks of 128, of the values of degree `f` (seeds, openings of key lots, the master and the points
  of the rows, in their coordinates over `F_q`); and at each of `repsE` repeats (10) a score of the packed shares at degree `e`. A party
  finds a dealer *good* if its root is the one it recomputes, its own scores match, and the published ones lie on
  polynomials of those degrees.
* **Echo and hold.** A corrupt dealer may show each party another header and other scores. A deal names each counted
  dealer's header digest and scores, and a party echoes it only if these are the ones it took and it found every counted
  dealer good. It holds the deal only after its own echo and those of a quorum. Only a holder sends columns, shares or locked votes.
* **Keys, table and vouch (P6).** A session serves `K` keys, each with `L` nonces. After the plan, each holder sends its
  shares of the openings of the key lots in use, which fix each key vector, and of every counted dealer's master, which
  opens the nonce lots and shows their images to the coordinator. The coordinator names the table: for each view the number
  of a nonce and a `w₁`, or nothing. A party tests the numbers (`Plan.Entries`) and not the `w₁`. It forms `tab` from its own
  held plan and keys, the table's entries and any further bytes that the coordinator names (in the specification the public
  shifts of nonces and the unread rest of entries), and then vouches for each key with `tab` and the key's terms.
  The game has one list of identity keys, so the list's digest, which the
  specification's vouch also signs, is a constant here; with several lists it must be signed, or one honest key at the
  same number on two lists lets `f` corrupt keys complete a card.
* **Views.** Notarize and finalize votes are those of the views game, each computed from the party's own rows, columns
  and shares.

**What the model leaves out or changes.**
* *Links and signatures.* Channels are ideal, as in range keys' games: an honest dealer's values reach honest parties
  unseen, and an honest echo cannot be forged. An honest dealer's coins are fresh uniform draws, where the specification
  expands them by hashes from a fresh seed and from the secrets of links. The salt of a link is a fresh draw too, and stands
  for the link's 32-byte secret. So the bounds lack these terms of `proofs/range-keys.md`: ML-KEM and its decryption failure once for
  each link of each session (`U N²` links: `2^29.3` at 25 parties and `2^20` sessions, and `2^39.4` at 128 parties with 43
  attempts at each of them; at ML-KEM-1024's rate of failure, under `2^-174`, that is about `2^-145` and `2^-135`), a one-time
  signature once for each process (`U N`), and guesses of a process's fresh seed, of a link's secret at streams and tag
  keys, and of tags. Vouches are signed under any scheme `Γ`. The signatures on notarize votes are ideal, as in the views
  game: a certificate's honest signers are read from their records. The game makes the identity keys of corrupt parties
  too and keeps their secret parts, which takes nothing from the adversary only because their vouches pass untested and no
  hash reads the list of keys. A key is taken on a card alone: the verifier's other path, by a root's certificate on the
  key, is not in the game.
* *Sessions.* A session is a number, in which each honest party runs one process, as in range keys' first game, so the
  rounds that join a session are left out. Each session has `K L` views and starts at a multiple of `L`, so sessions that
  serve a common block have first views that agree modulo `L`, which the specification does not ask. There is one list
  of parties. The number of sessions, their shape (`K`, `L`, the lots), their views and the terms of each key are fixed
  before the run, where the adversary picks them in the game of `proofs/range-keys.md`, which `proofs/freshet.md` takes. Sessions may serve the same views,
  each with its own keys, locks and records of votes, so `U` counts each attempt that might run. An honest party may thus
  vote to finalize two blocks of one view in two sessions. This gives the adversary more, and a forgery counts votes under its own
  key. So the forgery bounds give no single final block for a view that two sessions serve (`Dealing.Witness.TwoSessions`
  gets all honest votes on two blocks). The specification keeps one record for each view under one note, and lets the first
  recorded session decide. `Dealing.Statement.OneFinal` has the count behind the record, apart from the bounds. The number of
  a session stands for the specification's `sid` in all oracles, and deals and plans are compared as values. An honest
  signature on a notarize vote is read from the record of the same session.
* *Blocks.* A block is the specification's message `M` of a view (the view, the note and the rest of the proposal), and its
  digest is `G(tab ‖ M)`, as there, with no name of a session. On a chain `M` holds the digest of the header, and collisions
  of that digest lie outside all claims.
* *The matrix.* `ρ` and `A` are drawn at the start and serve all keys, with `A` uniform and apart from `ρ`. The
  specification fixes `ρ` for good and expands `A` from it, so work on the matrix ahead of time is not counted.
* *Roots.* A receiver's root here is one hash of 64 bytes over all that it is dealt and its mask points, under one salt
  for the link. It stands for the specification's parcel digest, which binds seeds, openings, row points and masks before
  the weights. A corrupt dealer may put further bytes under it (the parcel's ciphertext, since two parcels may give one
  holding), and an honest dealer puts none. The specification's tree of 48 bytes over the packed points alone, with a salt
  for each leaf, and the showing of leaves at the spares are not in this game. A corrupt dealer may put such roots, or any
  bytes, under its header digest, and an honest header has none. `Dealing.Statement.Showing` adds the leaves and their showing.
* *Complaints.* A complaint shows the receiver's secret for one link and its parcel to the coordinator. On ideal channels
  an honest dealer passes at every honest party (`HonestPasses`, and its root is true), so honest parties complain of
  corrupt dealers alone, whose parcels the adversary knows.
* *Corrupt lots.* Corrupt dealers' shares of lots are left out of honest replies, since the adversary knows what they add.
  Their row points are in. The soundness of the test at degree `e` and of the spares bears on progress alone, and no claim
  uses it. Spare lots are shown whole, with their seeds.
* *Decoding.* A party outside the base fits its senders' values exactly. The specification folds them by secret weights,
  which lets a false column pass at `q⁻²` and shift the row by any polynomial. In both forms the adversary knows the
  polynomial that it adds, and only the row shown in a vote carries it.
* *Smaller changes.* A nonce lot has a digest, and an opening of 17 values modulo `q` listed by addition, where the
  specification has no digest and 48 bytes under XOR (a guess costs `2^-384` there and `q^-17` here). Entries leave
  out the public shift of a nonce, which may enter `tab` among the further bytes. They enter `tab` under the number
  `κ K + k` of their key, so tables with an entry are never one input for two sessions. The joined bounds pay the locks' loss
  once because of this numbering. In the specification and the code entries name no
  session. There the keys in the terms keep tables apart, and so does the plan's digest, which covers the deal's digest and
  through it the session's identifier `sid`. `Dealing.Statement.Unnumbered` drops the numbering and reads the session off the
  digest of plan and keys, which is one call of an oracle here. That file lists what the bounds still lack, such as
  collisions of the specification's digests of sessions and deals, of the order of `Q²/2^512`. Each key has a vouch of its own, where the
  specification signs one over all keys. The deal may keep any key lot for a key, of which the specification's groups are
  one case, and its list of nonce lots ends with one more entry, which no vote reads. Rotations of nonce lots are the adversary's, where the specification hashes the plan's digest.
* *More for the adversary.* Blocks carry no note, and a party tests neither the recorded `tab` nor whether a view is locked.
  Tags have no salt of their own. The plan names dealers for each key, and the masters of all counted dealers are opened.
* *The adversary.* Corruption is static and nothing is erased, so the key for salts that the specification's dealer erases
  has no part here. The hashes are classical random oracles.
* *Costs.* Running time is not counted, and three things stand between counted calls and work. First, by its type a move
  carries finite data with one exception: the entries in a call of the views' label `table` are typed on all numbers of keys, and
  the reductions look such a call up by equality and search it for its least key. So costs are meant for tables that are given as finite lists, as an
  honest party's table is (`Statement.Costs`). Second, a reduction draws the whole answer of an oracle at one call, where a
  caller of the real hash may read one block: at 25 parties 14,506 values modulo `q` for `weights` with one key a session
  and 154,094 with 16 keys, and 200,704 bytes for `draw`. Third, `str`, `terms`, `view`, `shape`, `coords`, `lay`, `first` and `Γ`
  are any functions, which the reductions run (`MaySign` decides whether a string has the form of a vouch, and each solver
  runs `view` and `first` to read a named block), so costs show only where these are fast.

The game takes its types of shares, votes and calls of `G` from the setting of the views game (`Setting.views`). That setting
holds the reduction's names with a proof about them, so this file imports `Dealing.Proof.Names`. No step of the game reads
a name. -/
noncomputable section
namespace Freshet.Dealing
open Common ShortLived Classical Finset Function

/-- The parameters: those of range keys' first game (`RangeKeys.Setting`; its `U` counts sessions and `L` the views of a
key), the keys `K` of a session, the values `ν` of a sharing polynomial, the repeats of the tests at degree `f` (`reps`)
and at degree `e` (`repsE`), the lock's field
`F` over `F_q`, the type of tags, the view named by a block, the sampler, the terms of each key (which honest parties
form themselves and sign after `tab`), which views the bytes of a card's terms cover, and the coordinates of the lock's
field over `F_q` (nine of them, by an injective map, which `Setting.Valid` asks, so the field has at most `q^9` elements).
The views of the chain fall into ranges of `L`, and key `k` of session `κ` serves range `first κ + k`. Sessions may serve
the same ranges, as repeated attempts at one epoch do. The test at degree `f` reads its values in `chunks` chunks of 128 places, and `lay` names the value and coordinate that stands at each place, or
none for a zero. -/
structure Setting extends RangeKeys.Setting where
  (K ν reps repsE : ℕ) (F : Type) [fieldF : Field F] [finF : Fintype F] [decF : DecidableEq F] [algF : Algebra Fq F]
  (Tag : Type) [finTag : Fintype Tag] [neTag : Nonempty Tag] (view : Bytes → ℕ)
  (Bits : Type) [finBits : Fintype Bits] [neBits : Nonempty Bits] (shape : Fin Λ → Bits → Pair)
  (terms : Fin U → Fin K → Bytes) (covers : Bytes → ℕ → Prop) (coords : F →ₗ[Fq] (Fin 9 → Fq))
  (first : Fin U → ℕ) (chunks : ℕ)
  (lay : Fin chunks → Fin 128 → Option (((Fin Λ × Bool ⊕ Unit) ⊕ (Fin (K * L) × Fin 4)) × Fin 17))
attribute [instance] Setting.fieldF Setting.finF Setting.decF Setting.algF Setting.finTag Setting.neTag Setting.finBits
  Setting.neBits

variable (G : Setting)
/-- Party `i`, numbered from 0, sits at the point `i + 1` of `F_q`, inside the lock's field. -/
def Setting.x (i : Fin G.N) : G.F := algebraMap Fq G.F (((i : ℕ) + 1 : ℕ) : Fq)
/-- The keys of all sessions are numbered in a row: session `κ` has the keys `κ K, …, κ K + K - 1`. -/
def Setting.offset (κ : Fin G.U) : ℕ := κ.val * G.K
/-- The views game that the preparation feeds: the same parties, corrupt set, field and tags, the `U K` keys of all sessions,
the core signer in range keys' form, on the setting's own laws of lots, budget, bits and radius, with `L` slots (`ShortLived.rounded`), and blocks under the name of their session
(`Statement.Names`). This game takes the types of shares, votes and calls of `G` from it, and no name. -/
def Setting.views : Views.Setting :=
  ⟨G.N, G.f, G.U * G.K, G.ν, G.C, ShortLived.rounded G.share G.nonce G.B G.L G.b G.R, G.F, G.x, G.Tag,
    Names.place G.K G.L G.first G.view, Names.body G.K G.L G.first G.view, Names.block G.U G.K G.L,
    Names.recovers G.U G.K G.L G.first G.view⟩
abbrev Party := Fin G.N
abbrev Lot := Fin G.Λ
/-- A session, a dealer and a lot. -/
abbrev Label := Fin G.U × Party G × Lot G
/-- A row: a polynomial of degree at most `f` over the lock's field, by its coefficients. -/
abbrev Row := Fin (G.f + 1) → G.F
/-- A party's packed share of the first part of a lot: `⌈5/ν⌉` ring elements. -/
abbrev Share := Views.Share G.views
/-- The number of views in a session. -/
abbrev Setting.V : ℕ := G.K * G.L
/-- The opening of a commitment, 17 values modulo `q`, as in range keys; also the type of seeds and masters. -/
abbrev Op := RangeKeys.Op
variable {G}

/-! ## Sharing -/
/-- The value at party `l` of the polynomial of degree `f` with the value `v` at 0 and the coefficients `coef`. -/
def poly {M : Type} [AddCommGroup M] [Module Fq M] (v : M) (coef : Fin G.f → M) (l : Party G) : M :=
  v + ∑ k, ((l.val + 1 : ℕ) : Fq) ^ (k.val + 1) • coef k
/-- The extra points of packed sharing: `-(ν + 1 + k)` for `k < f`, apart from the slots and the parties. -/
def extraq (k : Fin G.f) : Fq := -(((G.ν + 1 + k : ℕ) : Fq))
/-- The points through which a packed polynomial is given: the slots and the extra points, `e + 1` in all. -/
def givenPts (G : Setting) : Finset Fq := (univ.image (Views.slotq (St := G.views))) ∪ univ.image (extraq (G := G))
/-- The Lagrange basis polynomial of a given point `p` at `z`. -/
def lagGiven (G : Setting) (p z : Fq) : Fq := ∏ p' ∈ (givenPts G).erase p, (z - p') / (p - p')
/-- **Packed sharing.** Party `l`'s share of a lot whose first part is `v`, with the values `ex` at the extra points. -/
def Packed.share (v : Vec 5 Fq) (ex : Fin G.f → Share G) (l : Party G) : Share G := fun idx =>
  ∑ u : Fin G.ν, lagGiven G (Views.slotq (St := G.views) u) (Views.ptq (St := G.views) l) *
      Views.slotVal (St := G.views) v idx.divNat u idx.modNat +
    ∑ k : Fin G.f, lagGiven G (extraq k) (Views.ptq (St := G.views) l) * ex k idx

/-! ## Decisions -/
/-- Published scores: each party's scores at each repeat of the two tests. -/
abbrev Scores (G : Setting) := Party G → (Fin G.reps → Fq) × (Fin G.repsE → Fq)
/-- The counted dealers, each one's header digest with its scores, its lot digests, its kept key lot for each key, and its
list of nonce lots: the `ny` that it keeps, and a last entry, any nonce lot, which stands at places beyond a plan's supply
and which no vote reads. -/
structure Deal (G : Setting) where
  (counted : Finset (Party G)) (hd : Party G → Dig × Scores G) (cm : Party G → Lot G → Dig) (key : Party G → Fin G.K → Lot G)
  (keeps : Party G → Fin (G.ny + 1) → Lot G)
/-- Kept nonce lot number `n` of dealer `i`, and the last entry of its list from `n = ny` on. -/
def Deal.kept (d : Deal G) (i : Party G) (n : ℕ) : Lot G := d.keeps i ⟨min n G.ny, Nat.lt_succ_of_le (min_le_right _ _)⟩
/-- A deal counts at least `T = N - f` dealers, and names for each a key lot per key and `ny` nonce lots, all distinct. The
last entry of its list is a nonce lot too. -/
def Deal.Ok (d : Deal G) : Prop := G.N - G.f ≤ #d.counted ∧ ∀ i,
  (∀ k, (d.key i k).val < G.ks) ∧ Function.Injective (d.key i) ∧ (∀ n, G.ks ≤ (d.keeps i n).val) ∧
    Set.InjOn (d.kept i) (Set.Iio G.ny)
/-- A spare lot of a counted dealer: neither a kept key lot nor a kept nonce lot. -/
def Deal.Spare (d : Deal G) (i : Party G) (a : Lot G) : Prop :=
  i ∈ d.counted ∧ (∀ k, a ≠ d.key i k) ∧ ∀ n < G.ny, a ≠ d.kept i n
/-- The base: the `T` counted dealers of lowest number. -/
def Deal.base (d : Deal G) : Finset (Party G) := d.counted.filter fun i => #(d.counted.filter (· < i)) < G.N - G.f
/-- The plan: the deal, the `r + 1` passing dealers `P`, the `D` dealers of each key, the claimed sum of the bodies of each
key's lots, and a rotation for each lot of each nonce. -/
structure Plan (G : Setting) where
  (deal : Deal G) (r : ℕ) (P : Fin (r + 1) ↪ Party G) (Kd : Fin G.K → Fin G.D ↪ Party G) (sum : Fin G.K → Vec 6 Fq)
  (rot : Fin G.V → Fin G.D → ZMod 512)
def Plan.Ok (π : Plan G) : Prop := (∀ i, π.P i ∈ π.deal.counted) ∧ ∀ k i, π.Kd k i ∈ Set.range π.P
/-- The number of nonces that the plan supplies. -/
def Plan.size (π : Plan G) : ℕ := min G.V ((π.r + 1) * G.ny / G.D)
/-- What a party tests of a table's entries, and nothing else: the nonce numbers rise over the views, each lies within the
plan's supply and among the nonces of the key whose terms cover its view (nonces `kL, …, kL + L - 1` of key `k`). A view
with no entry is voted with lists. -/
def Plan.Entries (π : Plan G) (entries : Fin G.V → Option (Fin G.V × Vec 6 (ZMod 16))) : Prop :=
  (∀ v n w, entries v = some (n, w) → n.val < π.size ∧ n.val / G.L = v.val / G.L) ∧
  ∀ v v' n n' w w', v < v' → entries v = some (n, w) → entries v' = some (n', w') → n < n'
/-- The dealer and the lot at place `i` of key `k` (`inl k`) or of nonce number `v` of the session (`inr v`). -/
def Plan.place (π : Plan G) : Fin G.K ⊕ Fin G.V → Fin G.D → Party G × Lot G
  | .inl k, i => (π.Kd k i, π.deal.key (π.Kd k i) k)
  | .inr v, i => let x := v.val * G.D + i; let j := π.P (.ofNat _ x); (j, π.deal.kept j (x / (π.r + 1)))

/-! ## Oracles -/
/-- What an honest dealer deals in a session, besides the packed shares: a seed for each lot, with its coefficients of
degree 1 to `f`; the coefficients of the shared opening of each key lot; the values at the extra points of each lot's
packed sharing; the master with its coefficients; the four rows of each view; and the masks of the two tests, by repeat. -/
structure Coins (G : Setting) where
  (seed : Lot G → Op × (Fin G.f → Op)) (opCoef : Lot G → Fin G.f → Op) (extra : Lot G → Fin G.f → Share G)
  (master : Op × (Fin G.f → Op)) (rows : Fin G.V → Fin 4 → Row G)
  (maskF : Fin G.reps → Fq × (Fin G.f → Fq))
  (maskE : Fin G.repsE → (Fin G.ν → Fq) × (Fin G.f → Fq))
/-- The weights of the two tests, for each repeat, in the product form of range keys (`RangeKeys.Progress.score`): at
degree `f`, one for each chunk of 128 values and one for each place in a chunk; at degree `e`, one for each lot and one for
each coordinate of a packed share. -/
structure Weights (G : Setting) where
  (f : Fin G.reps → (Fin G.chunks → Fq) × (Fin 128 → Fq))
  (e : Fin G.repsE → (Lot G → Fq) × (Fin (G.views.Gp * 256) → Fq))
/-- What a dealer deals to one party, as the test reads it: per lot its share of the seed and, for a key lot, of the
opening; its share of the master; its points of the rows; per lot its packed share; and further bytes, which only the root
reads. -/
structure Holding (G : Setting) where
  (seed : Lot G → Op) (op : Lot G → Op) (master : Op) (rows : Fin G.V → Fin 4 → G.F) (packed : Lot G → Share G)
  (extra : Bytes)
/-- The oracles: `H`; the views' `G`; the commitment of a lot (`G_commit`); `G_draw` at a label and a seed; the pad of a
listed opening, `G(master, a)`; the secret salt of the link from dealer `i` to party `l`; the root over what `i` deals to
`l`, salted; the digest of a dealer's header (its lot digests, bodies, listed openings with further bytes, and roots); the
weights at a header digest; the digest of a plan with its keys, which enters `tab`; and the coins of honest dealers. The
adversary calls all but the coins, and a link's salt only if one of its ends is corrupt. -/
inductive Point (G : Setting)
  | h (x : Bytes) | g (z : Views.GIn G.views) | commit (e : Label G) (op : Op) | draw (e : Label G) (σ : Op)
  | list (s : Fin G.U) (i : Party G) (master : Op) (a : Lot G)
  | salt (s : Fin G.U) (i l : Party G)
  | root (s : Fin G.U) (i l : Party G) (salt : Fin 32 → Fin 256) (h : Holding G) (m : (Fin G.reps → Fq) × (Fin G.repsE → Fq))
  | header (s : Fin G.U) (i : Party G) (digests : Lot G → Dig) (bodies : Lot G → RangeKeys.Cover G.toSetting)
      (listed : (Lot G → Op) × Bytes) (roots : Party G → Dig)
  | weights (s : Fin G.U) (i : Party G) (hd : Dig)
  | tab (s : Fin G.U) (π : Plan G) (keys : Fin G.K → Vec 6 Fq)
  | coins (s : Fin G.U) (i : Party G)
abbrev Point.Ans : Point G → Type
  | .h _ => Out | .g z => z.Ans | .commit .. => Dig × RangeKeys.Cover G.toSetting | .draw .. => G.Bits × Op | .list .. => Op
  | .salt .. => Fin 32 → Fin 256 | .root .. => Dig
  | .header .. => Dig | .weights .. => Weights G | .tab .. => Dig | .coins .. => Coins G
def Point.law : (z : Point G) → PMF z.Ans
  | .h _ => unif Out | .g z => z.law | .commit .. => unif _ | .draw .. => unif _ | .list .. => unif _
  | .salt .. => unif _ | .root .. => unif _
  | .header .. => unif _ | .tab .. => unif _ | .weights .. => do pure ⟨← unif _, ← unif _⟩
  | .coins .. => do pure ⟨← unif _, ← unif _, ← unif _, ← unif _, ← unif _, ← unif _, ← unif _⟩
abbrev O (G : Setting) := Prog (Point G) Point.Ans
def read (z : Point G) : O G z.Ans := call z

/-! ## What an honest dealer deals -/
section Dealer
variable (A : Mat) (s : Fin G.U) (i : Party G)
/-- The short vector and the opening of lot `a` of an honest dealer, from its seed by `G_draw`. -/
def lot (c : Coins G) (a : Lot G) : O G (Pair × Op) := do
  let d ← read (.draw (s, i, a) (c.seed a).1); pure (G.shape a d.1, d.2)
/-- The digest and body of a lot, as in range keys: the commitment of its opening pads what it hides. -/
def sealed (c : Coins G) (a : Lot G) : O G (Dig × RangeKeys.Cover G.toSetting) := do
  let l ← lot s i c a; let o ← read (.commit (s, i, a) l.2)
  pure (o.1, RangeKeys.content (G := G.toSetting) A a l.1 + o.2)
/-- The listed opening of a nonce lot, under `G(master, a)`; a key lot lists nothing. -/
def listed (c : Coins G) (a : Lot G) : O G Op :=
  if a.val < G.ks then pure 0 else do
    let l ← lot s i c a; let p ← read (.list s i c.master.1 a); pure (l.2 + p)
/-- A packed polynomial of degree `e` over `F_q`, by its slots and extra values, at party `l`. -/
def packedAt (m : (Fin G.ν → Fq) × (Fin G.f → Fq)) (l : Party G) : Fq :=
  ∑ u : Fin G.ν, lagGiven G (Views.slotq (St := G.views) u) (Views.ptq (St := G.views) l) * m.1 u +
    ∑ k : Fin G.f, lagGiven G (extraq k) (Views.ptq (St := G.views) l) * m.2 k
/-- Party `l`'s holding from the honest dealer: shares of the seeds, of the openings of key lots and of the master, its
points of the rows, and its packed shares. -/
def holding (c : Coins G) (l : Party G) : O G (Holding G) := do
  let ls ← each G.Λ fun a => lot s i c a
  pure ⟨fun a => poly (c.seed a).1 (c.seed a).2 l,
    fun a => if a.val < G.ks then poly (ls a).2 (c.opCoef a) l else 0,
    poly c.master.1 c.master.2 l, fun v k => Locks.evalRow (c.rows v k) (G.x l),
    fun a => Packed.share (modq (ls a).1.1) (c.extra a) l, []⟩
/-- The root of what the honest dealer deals to party `l`: a hash of it and of `l`'s mask points, under the link's salt. -/
def rootOf (h : Holding G) (l : Party G) (m : (Fin G.reps → Fq) × (Fin G.repsE → Fq)) : O G Dig := do
  let salt ← read (.salt s i l); read (.root s i l salt h m)
/-- Party `l`'s points of the honest dealer's masks, at each repeat of the two tests. -/
def Coins.maskAt (c : Coins G) (l : Party G) : (Fin G.reps → Fq) × (Fin G.repsE → Fq) :=
  (fun r => poly (c.maskF r).1 (c.maskF r).2 l, fun r => packedAt (c.maskE r) l)
end Dealer

/-! ## The tests -/
/-- The values of degree `f` in a holding, for the test over `F_q`: a lot's seed (`false`) or opening (`true`), the master,
or a point of a row in its coordinates (the first 9 of 17). -/
def Holding.degF (h : Holding G) : (Lot G × Bool ⊕ Unit) ⊕ (Fin G.V × Fin 4) → Fin 17 → Fq
  | .inl (.inl (a, false)) => h.seed a | .inl (.inl (a, true)) => h.op a | .inl (.inr ()) => h.master
  | .inr (v, k) => fun c => if hc : c.val < 9 then G.coords (h.rows v k) ⟨c.val, hc⟩ else 0
/-- The same values as the test reads them, by chunk and place. -/
def Holding.low (h : Holding G) (a : Fin G.chunks) (p : Fin 128) : Fq := ((G.lay a p).map fun x => h.degF x.1 x.2).getD 0
/-- The scores of a holding at each repeat of the two tests, with the holder's points `m` of the masks. -/
def Holding.scores (w : Weights G) (h : Holding G) (m : (Fin G.reps → Fq) × (Fin G.repsE → Fq)) :
    (Fin G.reps → Fq) × (Fin G.repsE → Fq) :=
  (fun r => RangeKeys.Progress.score (w.f r) (m.1 r) h.low,
    fun r => RangeKeys.Progress.score (w.e r) (m.2 r) fun a idx => h.packed a idx)
/-- Published scores lie on polynomials of the right degrees: `f`, and packed `e`. -/
def Scores.OnPolys (sc : Scores G) : Prop :=
  (∀ r, ∃ v coef, ∀ j, (sc j).1 r = poly v coef j) ∧ ∀ r, ∃ m, ∀ j, (sc j).2 r = packedAt m j
/-- **The test of a dealer at party `l`**: the published scores lie on polynomials of the right degrees, and at each repeat
`l`'s own scores, with its points of the masks, are the published ones at `l`. -/
def Passes (w : Weights G) (sc : Scores G) (h : Holding G) (m : (Fin G.reps → Fq) × (Fin G.repsE → Fq)) (l : Party G) :
    Prop :=
  sc.OnPolys ∧ h.scores w m = sc l

/-! ## Processes and states -/
/-- What a corrupt dealer submits, anew before each `give` if it likes: its lot digests, bodies, listed openings and roots, what it deals
to each party with each party's points of its masks, its published scores, and further bytes. Its header digest covers the
first four and the bytes, which stand for what else the specification's header holds (its roots over leaves). An honest
header has none. -/
structure Submission (G : Setting) where
  (cm : Lot G → Dig) (bodies : Lot G → RangeKeys.Cover G.toSetting) (listed : Lot G → Op) (roots : Party G → Dig)
  (held : Party G → Holding G) (masks : Party G → (Fin G.reps → Fq) × (Fin G.repsE → Fq)) (scores : Scores G)
  (extra : Bytes)
/-- The process of an honest party in one session: what it took from each dealer (header digest with scores, lot digests, its
holding, and whether the dealer passed its test), the deal it echoed, the plan it echoed, its key vectors, its table with
`tab`, the column values sent to it, its rows if it decoded them, and its votes by view of the session. -/
structure Process (G : Setting) where
  (got : Party G → Option ((Dig × Scores G) × (Lot G → Dig) × Holding G × Bool)) (deal : Option (Deal G)) (plan : Option (Plan G))
  (keys : Fin G.K → Option (Vec 6 Fq)) (table : Option (Dig × (Fin G.V → Option (Fin G.V × Vec 6 (ZMod 16)))))
  (inbox : Party G → Option (Fin G.V → Fin 4 → G.F)) (rows : Option (Fin G.V → Fin 4 → Row G))
  (v1 : Fin G.V → Option (Bytes × Dig × (Fin 32 → Fin 256))) (v3 : Fin G.V → Option Bytes)
/-- The honest dealings made, each corrupt dealer's latest submission, the processes, and each string that a party vouched for. -/
structure State (G : Setting) where
  (dealt : Fin G.U → Party G → Prop) (sub : Fin G.U → Party G → Option (Submission G))
  (proc : Fin G.U → Party G → Process G) (vouched : List (Party G × Bytes))
def Process.empty : Process G := ⟨fun _ => none, none, none, fun _ => none, none, fun _ => none, none, fun _ => none,
  fun _ => none⟩
def State.empty : State G := ⟨fun _ _ => False, fun _ _ => none, fun _ _ => .empty, []⟩
def State.put (s : State G) (κ : Fin G.U) (l : Party G) (p : Process G) : State G :=
  { s with proc := update s.proc κ (update (s.proc κ) l p) }
/-- The honest parties that meet `p` and the corrupt ones make a quorum of `N - f`. -/
def Quorum (p : Party G → Prop) : Prop := G.N - G.f ≤ #{j | j ∉ G.C ∧ p j} + #G.C
variable (s : State G) (κ : Fin G.U) (l : Party G)
/-- Party `l` holds a deal once it echoed it itself and a quorum echoed it. -/
def State.HoldsDeal (d : Deal G) : Prop := (s.proc κ l).deal = some d ∧ Quorum fun j => (s.proc κ j).deal = some d
def State.HoldsPlan (π : Plan G) : Prop :=
  (s.proc κ l).plan = some π ∧ Quorum fun j => (s.proc κ j).plan = some π
variable {s κ l}

/-! ## What a holder computes -/
/-- Party `l`'s points of base dealer `b`'s rows, as it took them. -/
def Process.pt (p : Process G) (b : Party G) (v : Fin G.V) (k : Fin 4) : G.F := ((p.got b).map fun t => t.2.2.1.rows v k).getD 0
/-- `l`'s column of polynomial `k` of view `v` at `a`: the interpolation over the base of its points. -/
def Process.column (p : Process G) (d : Deal G) (v : Fin G.V) (k : Fin 4) (a : G.F) : G.F :=
  ∑ b ∈ d.base, Locks.lag G.x d.base b a * p.pt b v k
/-- `l`'s share of lot `a` of dealer `i`, from an honest dealer; corrupt dealers' contributions are left out. -/
def Process.packed (p : Process G) (i : Party G) (a : Lot G) : Share G :=
  if i ∈ G.C then 0 else ((p.got i).map fun t => t.2.2.1.packed a).getD 0

/-! ## The steps of honest parties -/
/-- What an honest dealer sends at the deal: its header digest, lot digests, bodies, listed openings and roots, the
holdings and mask points of the corrupt parties, and its published scores. -/
structure DealOut (G : Setting) where
  (hd : Dig) (cm : Lot G → Dig) (bodies : Lot G → RangeKeys.Cover G.toSetting) (listed : Lot G → Op)
  (roots : Party G → Dig) (held : Party G → Option (Holding G))
  (masks : Party G → Option ((Fin G.reps → Fq) × (Fin G.repsE → Fq))) (scores : Scores G)
/-- The requests that the coordinator sends to the process of an honest party in a session. In `decode` the coordinator
names the senders and, for each, a value: a corrupt sender's values, or the shift that it adds to an honest sender's. -/
inductive Ask (G : Setting)
  | deal | take (i : Party G) | give (i : Party G) | echoDeal (d : Deal G) | spares | echoPlan (π : Plan G)
  | openKeys | key (k : Fin G.K) (ops : Fin G.D → Op) | openMasters
  | table (entries : Fin G.V → Option (Fin G.V × Vec 6 (ZMod 16))) (extra : Bytes)
  | vouch (k : Fin G.K)
  | columns (j : Party G) | decode (senders : Finset (Party G)) (vals : Party G → Fin G.V → Fin 4 → G.F)
  | notarize (v : Fin G.V) (M : Bytes)
  | finalize (v : Fin G.V) (M : Bytes) (φ : Row G) (listed : Finset (Party G)) (chks : Party G → Fin 32 → Fin 256)
abbrev Ask.Value : Ask G → Type
  | .deal => DealOut G | .spares => Party G → Lot G → Option (Pair × Op × Op) | .openKeys => Fin G.K → Fin G.D → Op
  | .openMasters => Party G → Op | .columns _ => Option (Fin G.V → Fin 4 → G.F) | .notarize .. => Views.Vote1 G.views
  | .finalize .. => Views.Vote3 G.views | _ => Unit

/-- The view of the chain for view `v` of session `κ`. -/
def Setting.global (G : Setting) (κ : Fin G.U) (v : Fin G.V) : ℕ := G.first κ * G.L + v.val
/-- A session's entries as the views' `G(table, …)` takes them: for key number `κ' = κ K + k` and each of its views, the
number of the nonce among the key's nonces and the `w₁`, and nothing for the keys of other sessions. This numbering names the
session, which the entries of the specification and the code do not. -/
def Setting.ents (G : Setting) (κ : Fin G.U) (entries : Fin G.V → Option (Fin G.V × Vec 6 (ZMod 16))) (κ' : ℕ) (n : Fin G.L) :
    Option (Fin G.L × Vec 6 (ZMod 16)) :=
  if h : G.offset κ ≤ κ' ∧ (κ' - G.offset κ) * G.L + n.val < G.V then
    (entries ⟨(κ' - G.offset κ) * G.L + n.val, h.2⟩).map fun e => (⟨e.1.val % G.L, Nat.mod_lt _ n.pos⟩, e.2)
  else none
/-- The key of view `v` in its session. -/
def keyOf (v : Fin G.V) : Fin G.K := ⟨v.val / G.L, by
  rcases Nat.eq_zero_or_pos G.L with h | h
  · have := v.isLt; simp [Setting.V, h] at this
  · exact (Nat.div_lt_iff_lt_mul h).2 (by simpa [Setting.V] using v.isLt)⟩
/-- The value of the first lock's polynomial at a point, from the multipliers and the values there of the first three of the view's four polynomials. -/
def mix (α : Fin 2 → G.F) (P : Fin 4 → G.F) : G.F := P 0 + α 0 * P 1 + α 1 * P 2

variable (a : Rho × Mat) (s κ l)
/-- `l`'s own row of polynomial `k` of view `v`: its dealt row if it is in the base, and otherwise the one it decoded. -/
def ownRow (d : Deal G) (v : Fin G.V) (k : Fin 4) : O G (Option (Row G)) :=
  if l ∈ d.base then (fun c : Coins G => some (c.rows v k)) <$> read (.coins κ l)
  else pure (((s.proc κ l).rows).map fun r => r v k)

/-- One step of the process of honest party `l` in session `κ`. A refusal gives `none`. -/
def act : (x : Ask G) → O G (Option x.Value × State G)
  | .deal => if s.dealt κ l then pure (none, s) else do
      let c ← read (.coins κ l)
      let o ← each G.Λ fun b => sealed a.2 κ l c b
      let ls ← each G.Λ fun b => listed κ l c b
      let h ← each G.N fun j => holding κ l c j
      let rt ← each G.N fun j => rootOf κ l (h j) j (c.maskAt j)
      let hd ← read (.header κ l (fun b => (o b).1) (fun b => (o b).2) (ls, []) rt)
      let w ← read (.weights κ l hd)
      pure (some ⟨hd, fun b => (o b).1, fun b => (o b).2, ls, rt, fun j => if j ∈ G.C then some (h j) else none,
          fun j => if j ∈ G.C then some (c.maskAt j) else none, fun j => (h j).scores w (c.maskAt j)⟩,
        { s with dealt := update s.dealt κ (update (s.dealt κ) l True) })
  | .take i => let p := s.proc κ l
      if i ∉ G.C ∧ s.dealt κ i ∧ p.got i = none then do
        let c ← read (.coins κ i)
        let o ← each G.Λ fun b => sealed a.2 κ i c b
        let ls ← each G.Λ fun b => listed κ i c b
        let h ← each G.N fun j => holding κ i c j
        let rt ← each G.N fun j => rootOf κ i (h j) j (c.maskAt j)
        let hd ← read (.header κ i (fun b => (o b).1) (fun b => (o b).2) (ls, []) rt)
        let w ← read (.weights κ i hd)
        let good := decide (Passes w (fun j => (h j).scores w (c.maskAt j)) (h l) (c.maskAt l) l)
        pure (some (), s.put κ l { p with got := update p.got i (some ((hd, fun j => (h j).scores w (c.maskAt j)), fun b => (o b).1, h l, good)) })
      else pure (none, s)
  | .give i => let p := s.proc κ l
      match s.sub κ i with
      | some sub => if i ∈ G.C ∧ p.got i = none then do
          let hd ← read (.header κ i sub.cm sub.bodies (sub.listed, sub.extra) sub.roots)
          let w ← read (.weights κ i hd)
          let rt ← rootOf κ i (sub.held l) l (sub.masks l)
          let good := decide (rt = sub.roots l ∧ Passes w sub.scores (sub.held l) (sub.masks l) l)
          pure (some (), s.put κ l { p with got := update p.got i (some ((hd, sub.scores), sub.cm, sub.held l, good)) })
        else pure (none, s)
      | none => pure (none, s)
  | .echoDeal d => let p := s.proc κ l
      pure (if p.deal = none ∧ d.Ok ∧ ∀ i ∈ d.counted, ∃ h, p.got i = some (d.hd i, d.cm i, h, true) then
        (some (), s.put κ l { p with deal := some d }) else (none, s))
  | .spares => match (s.proc κ l).deal with
      | some d => if s.HoldsDeal κ l d then do
          let v ← each G.N fun i => each G.Λ fun b =>
            if i ∉ G.C ∧ d.Spare i b then do
              let c ← read (.coins κ i); let y ← lot κ i c b; pure (some (y.1, y.2, (c.seed b).1))
            else pure none
          pure (some v, s)
        else pure (none, s)
      | none => pure (none, s)
  | .echoPlan π => let p := s.proc κ l
      pure (if p.plan = none ∧ s.HoldsDeal κ l π.deal ∧ π.Ok then (some (), s.put κ l { p with plan := some π })
        else (none, s))
  | .openKeys => let p := s.proc κ l
      match p.plan with
      | some π => if s.HoldsPlan κ l π then
          pure (some fun k i => let e := π.place (.inl k) i
            if e.1 ∈ G.C then 0 else ((p.got e.1).map fun t => t.2.2.1.op e.2).getD 0, s)
        else pure (none, s)
      | none => pure (none, s)
  | .key k ops => let p := s.proc κ l
      match p.plan with
      | some π => if s.HoldsPlan κ l π ∧ p.keys k = none then do
          let o ← each G.D fun i => read (.commit (κ, π.place (.inl k) i) (ops i))
          if ∀ i, (o i).1 = π.deal.cm (π.place (.inl k) i).1 (π.place (.inl k) i).2 then
            let t := π.sum k - ∑ i, (o i).2.1
            pure (some (), s.put κ l { p with keys := update p.keys k (some t) })
          else pure (none, s)
        else pure (none, s)
      | none => pure (none, s)
  | .vouch k => let p := s.proc κ l
      match p.keys k, p.table with
      | some t, some (tab, _) =>
        pure (some (), { s with vouched := (l, G.str (PK.of a t) (List.ofFn tab ++ G.terms κ k)) :: s.vouched })
      | _, _ => pure (none, s)
  | .openMasters => let p := s.proc κ l
      match p.plan with
      | some π => if s.HoldsPlan κ l π then
          pure (some fun i => if i ∈ π.deal.counted ∧ i ∉ G.C then ((p.got i).map fun t => t.2.2.1.master).getD 0
            else 0, s)
        else pure (none, s)
      | none => pure (none, s)
  | .table entries extra => let p := s.proc κ l
      match p.plan with
      | some π => if s.HoldsPlan κ l π ∧ (∀ k, p.keys k ≠ none) ∧ p.table = none ∧ Plan.Entries π entries then do
          let pd ← read (.tab κ π fun k => (p.keys k).getD 0)
          let tab ← read (.g (.table (List.ofFn pd ++ extra) (G.ents κ entries)))
          pure (some (), s.put κ l { p with table := some (tab, entries) })
        else pure (none, s)
      | none => pure (none, s)
  | .columns j => let p := s.proc κ l
      match p.deal with
      | some d => if s.HoldsDeal κ l d ∧ j ∉ d.base then
          let vals := fun v k => p.column d v k (G.x j)
          if j ∈ G.C then pure (some (some vals), s)
          else pure (some none, s.put κ j { s.proc κ j with inbox := update (s.proc κ j).inbox l (some vals) })
        else pure (none, s)
      | none => pure (none, s)
  | .decode senders vals => let p := s.proc κ l
      match p.deal with
      | some d =>
        let val := fun j => if j = l then fun v k => p.column d v k (G.x l)
          else if j ∈ G.C then vals j else (p.inbox j).getD 0 + vals j
        let fit := insert l senders
        if s.HoldsDeal κ l d ∧ l ∉ d.base ∧ p.rows = none ∧ 2 * G.f + 1 ≤ #fit ∧
            (∀ j ∈ senders, j ∉ G.C → j ≠ l → (p.inbox j).isSome) ∧
            ∃ rows : Fin G.V → Fin 4 → Row G, ∀ j ∈ fit, ∀ v k, Locks.evalRow (rows v k) (G.x j) = val j v k then
          pure (some (), s.put κ l { p with rows := some (Classical.epsilon fun rows : Fin G.V → Fin 4 → Row G =>
            ∀ j ∈ fit, ∀ v k, Locks.evalRow (rows v k) (G.x j) = val j v k) })
        else pure (none, s)
      | none => pure (none, s)
  | .notarize v M => let p := s.proc κ l
      match p.deal, p.table with
      | some d, some (tab, entries) => if s.HoldsDeal κ l d ∧ (entries v).isSome ∧ G.view M = G.global κ v ∧ p.v1 v = none then do
          let rows ← each 4 fun k => ownRow s κ l d v k
          match (each 4 fun k => rows k : Option (Fin 4 → Row G)) with
          | some r => do
            let dig ← read (.g (.digest (List.ofFn tab ++ M)))
            let α ← read (.g (.mult dig))
            let tags ← each G.N fun j =>
              read (.g (.tag dig false l j (mix α fun k => p.column d v k (G.x j))))
            let chk ← read (.g (.check dig l (mix α fun k => p.column d v k 0)))
            pure (some ⟨fun y => mix α fun k => Locks.evalRow (r k) y, tags, chk⟩,
              s.put κ l { p with v1 := update p.v1 v (some (M, dig, chk)) })
          | none => pure (none, s)
        else pure (none, s)
      | _, _ => pure (none, s)
  | .finalize v M φ listed chks => let p := s.proc κ l
      match p.deal, p.table, p.plan, p.keys (keyOf v) with
      | some d, some (tab, entries), some π, some t =>
        match entries v with
        | none => pure (none, s)
        | some (n, w1) =>
        if s.HoldsDeal κ l d ∧ G.view M = G.global κ v ∧ p.v3 v = none then do
          let dig ← read (.g (.digest (List.ofFn tab ++ M)))
          let ok ← each G.N fun j => do
            let h ← read (.g (.check dig j (Locks.evalRow φ (G.x j)))); pure (decide (chks j = h))
          if listed.card = G.N - G.f ∧ (∀ j ∈ listed, ok j = true) ∧
              ∀ j ∈ listed, j ∉ G.C → (s.proc κ j).v1 v = some (M, dig, chks j) then do
            let row ← ownRow s κ l d v 3
            match row with
            | some r => do
              let salt ← read (.g (.salt dig φ))
              let mu ← digest (fun x => read (.h x)) (PK.of a t) (Core.formatted salt M)
              let (_, c) ← challengeOf (fun x => read (.h x)) mu w1
              let tags ← each G.N fun j => read (.g (.tag dig true l j (p.column d v 3 (G.x j))))
              let check ← read (.g (.key dig l (p.column d v 3 0)))
              let pad ← read (.g (.pad dig l (p.column d v 3 0)))
              let share := ∑ i, rot (π.rot n i) (p.packed (π.place (.inr n) i).1 (π.place (.inr n) i).2) +
                scale c (∑ i, p.packed (π.place (.inl (keyOf v)) i).1 (π.place (.inl (keyOf v)) i).2)
              pure (some ⟨fun y => Locks.evalRow r y, tags, check, share + pad⟩,
                s.put κ l { p with v3 := update p.v3 v (some M) })
            | none => pure (none, s)
          else pure (none, s)
        else pure (none, s)
      | _, _, _, _ => pure (none, s)

/-! ## The game -/
/-- The adversary calls an oracle (all but the dealers' coins and the salts of links between honest parties), submits a corrupt dealer's dealing in a session,
sends a request to an honest process, or has an honest identity key sign. -/
inductive Move (G : Setting)
  | call (z : Point G) | submit (κ : Fin G.U) (i : Party G) (sub : Submission G) | ask (κ : Fin G.U) (l : Party G) (x : Ask G)
  | sign (i : Party G) (m : Bytes)
abbrev Move.Reply : Move G → Type
  | .call z => Option z.Ans | .submit .. => Bool | .ask _ _ x => Option x.Value | .sign .. => Option G.Γ.Sig
/-- The adversary's calls of `H` and of the protocol's hashes, which the bounds count. -/
def Move.isHash : Move G → Bool | .call (.coins ..) => false | .call _ => true | _ => false
/-- An identity key signs a string that its party vouched for, and any string that has not the form of a vouch. -/
def State.MaySign (s : State G) (i : Party G) (m : Bytes) : Prop :=
  i ∉ G.C ∧ ((i, m) ∈ s.vouched ∨ ∀ pk terms, m ≠ G.str pk terms)
/-- The game's calls: its oracles, and signatures under identity keys. -/
abbrev Below (G : Setting) : Point G ⊕ Party G × Bytes → Type := Two Point.Ans fun _ => Option G.Γ.Sig
variable {s κ l}
def host (a : Rho × Mat) : (x : Move G) → State G → Prog _ (Below G) (x.Reply × State G)
  | .call z, s => match z with
    | .coins .. => pure (none, s)
    | .salt κ i l => if i ∈ G.C ∨ l ∈ G.C then (fun y => (some y, s)) <$> call (Sum.inl (Point.salt κ i l)) else pure (none, s)
    | z => (fun y => (some y, s)) <$> call (Sum.inl z)
  | .submit κ i sub, s =>
    let sub' := update s.sub κ (update (s.sub κ) i (some sub))
    pure (if i ∈ G.C then (true, { s with sub := sub' }) else (false, s))
  | .ask κ l x, s => if l ∈ G.C then pure (none, s) else (act s κ l a x).via fun y => call (Sum.inl y)
  | .sign i m, s => if s.MaySign i m then (·, s) <$> call (Sum.inr (i, m)) else pure (none, s)
/-- A finalization with its card: a key, its terms and vouches of `D` distinct parties, a block, a salt and a signature. -/
structure Forgery (G : Setting) where
  (pk : PK) (terms : Bytes) (who : Fin G.D ↪ Party G) (vouches : Fin G.D → G.Γ.Sig) (M : Bytes) (salt : Core.Salt)
  (sig : Sig)
abbrev Keys (G : Setting) := Party G → G.Γ.PK
/-- The adversary starts from the seed, the matrix and the identity keys. -/
abbrev Adversary (G : Setting) := (Rho × Mat) × Keys G → Prog (Move G) Move.Reply (Forgery G)
/-- The verifier's tests: the card's honest vouches, the view of the block in the terms, and the stock verifier on
`salt ‖ M`. Vouches of corrupt parties pass untested. A key with the game's `ρ` must carry the game's matrix, and under another `ρ` the adversary names the matrix. -/
def passes (a : Rho × Mat) (pub : Keys G) (F : Forgery G) : O G Prop := do
  let card ← each G.D fun i => (G.Γ.verify (pub (F.who i)) (G.str F.pk F.terms) (F.vouches i)).via fun x => read (.h x)
  let ok ← accepts (fun x => read (.h x)) 55 F.pk (Core.formatted F.salt F.M) F.sig
  pure ((∀ i, F.who i ∉ G.C → card i) ∧ G.covers F.terms (G.view F.M) ∧ (F.pk.rho = a.1 → F.pk.A = a.2) ∧ ok)
/-- The honest parties that sent a finalize vote on `M`, under a key with this encoding, in the view of `M`. -/
def State.finalizers (s : State G) (a : Rho × Mat) (pk : PK) (M : Bytes) : Finset (Party G) :=
  univ.filter fun l => l ∉ G.C ∧ ∃ κ v t, G.global κ v = G.view M ∧ (s.proc κ l).keys (keyOf v) = some t ∧
    (PK.of a t).encode = pk.encode ∧ (s.proc κ l).v3 v = some M
/-- The end of a run: the matrix, the identity keys, the output, the verdict and the last state. -/
structure Ending (G : Setting) where (a : Rho × Mat) (pub : Keys G) (F : Forgery G) (ok : Prop) (s : State G)
/-- **A forgery**: a finalization that passes, on a block on which fewer than `N - 2f` honest parties sent a finalize vote
under its key. -/
def Ending.Forged (e : Ending G) : Prop := e.ok ∧ #(e.s.finalizers e.a e.F.pk e.F.M) < G.N - 2 * G.f
/-- The challenger's calls in the protocol, with the secret identity keys `sk`. -/
def below (sk : Party G → G.Γ.SK) : (x : Point G ⊕ Party G × Bytes) → O G (Below G x)
  | .inl y => read y | .inr y => (G.Γ.sign (sk y.1) y.2).via fun x => read (.h x)
def play (a : Rho × Mat) (𝒜 : Adversary G) : O G (Ending G) := do
  let k ← each G.N fun _ => G.Γ.keygen.via fun x => read (.h x); let pub := fun i => (k i).1
  let r ← ((𝒜 (a, pub)).serve (host a) .empty).via (below fun i => (k i).2)
  pure ⟨a, pub, r.1, ← passes a pub r.1, r.2⟩
/-- **The game**, in the random oracle model. -/
def game (𝒜 : Adversary G) : O G (Ending G) := do play (← sample (unif (Rho × Mat))) 𝒜
/-- The probability of an event at the end of the game. -/
def chance (𝒜 : Adversary G) (E : Ending G → Prop) : ℝ :=
  (lazy Point.law (E <$> game 𝒜) (fun _ => none) True).toReal

end Freshet.Dealing
