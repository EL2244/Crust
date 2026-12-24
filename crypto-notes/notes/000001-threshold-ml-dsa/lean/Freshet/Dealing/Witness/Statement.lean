import Freshet.Dealing.Statement.Showing
import Freshet.Witness.RowsRaw
import RangeKeys.Statement.Sampler
/-! # Freshet, the preparation: witnesses and controls

The premises of the claims on the preparation (`Freshet.Dealing.Statement.Claims`), and those that the joined claims
(`Statement.Joined`, `Statement.Showing`) put on the parameters, can be met.

* **The design meets the premises** (`DesignFit`, `JoinedFit`). The setting `design` has 25 parties, the first 8 of them corrupt, on the
  design's row for `f ≤ 8` (`Freshet.Rows`): packed sharing of all five ring elements (`ν = 5`), 16 repeats of the
  test at degree `f` and 10 at degree `e`, the lock's field of `q^9` elements, the specification's sampler on blocks of 16
  bytes (`RangeKeys.Sampler`) and the specification's numbers of lots. A well-formed plan exists, and a plan supplies a
  nonce for every view exactly when all 25 dealers pass. It also meets the premises of the joined claims, with sessions that
  serve the same views too (`SharedViews`, which `Witness.TwoSessions` plays as a run). The comment on `design` names where it differs from the specification.
  `Witness.Committee` has the same setting for each size from 4 to 128 parties, and the joined bound in figures.
* **Each kind of request can be answered** (`HonestRun`). In the setting `tiny` of four parties, party 0 corrupt, for any values of the
  oracles and any matrix, some moves lead the parties from the empty state to finalize votes on a block: every move is
  answered and each kind of request occurs. The moves are chosen after the values of the oracles, so they are not the
  program of a coordinator, and the run forms no finalization. Party 0 is counted in the deal, so party 3 lies outside the
  base and decodes its rows. `tiny` does not meet the premises of the one-signer bound (`Witness.Wins`). `Witness.Coordinator`
  has a coordinator as a program, which leads to finalize votes in each valid setting, the design among them.
* **Controls.** One nonce for two views is refused, and a rising table passes (`RefusesRepeat`, `RisingPasses`). A place of
  a nonce beyond the supply can repeat a place of a nonce within it, so `Layout` needs its bound (`BeyondSupply`). Values at
  honest parties off one polynomial of degree `f` fit two polynomials on `f + 1` of them each, so agreement on rows needs
  the test at degree `f` (`TwoFits`). A party can be shown scores of its own that pass the tests on any holding, so the deal
  must name the scores (`OwnScores`). False rows under a held deal occur in the game with positive chance, by
  guessing digests, so `RowsConsistent` bounds an event that can happen (`FalseRowsOccur`).
* **The game can be won.** `Witness.Wins` wins it by a forged card, `Witness.Coordinator` by an honest vouch for a known key,
  and `Witness.SplitKey` reaches two keys by two openings of one digest. -/
noncomputable section
namespace Freshet.Dealing.Witness
open Common ShortLived Classical Finset Function

/-! ## The design's setting -/
/-- The lock's field: the extension of degree 9 of the field with `q` elements. -/
abbrev Field9 := GaloisField Common.q 9
noncomputable instance field9Fintype : Fintype Field9 := Fintype.ofFinite _
/-- A basis of the lock's field over `F_q`. -/
def field9Basis := Module.finBasisOfFinrankEq (ZMod Common.q) Field9 (GaloisField.finrank Common.q (by norm_num))
/-- The coordinates of an element of the lock's field in that basis. -/
def field9Coords : Field9 →ₗ[Fq] (Fin 9 → Fq) := field9Basis.equivFun.toLinearMap
/-- The design's row for `f ≤ 8`: 1024 views a key, nonces rounded to 13 bits, and the budget 78,713. -/
def row8 : Rows.Row := ⟨1024, [1, 7], [1, 3], [1, 7, 49, 346, 519], [1, 7, 49, 160], 13, 78713⟩
/-- The bytes of a number, lowest first. -/
def bytesOf (n : ℕ) : Bytes := (Nat.digits 256 n).map fun d => ⟨d % 256, Nat.mod_lt _ (by norm_num)⟩
/-- The number that bytes give, lowest first. -/
def numOf (x : Bytes) : ℕ := Nat.ofDigits 256 (x.map Fin.val)
/-- The key lots of a dealer, as in the specification: a group of `1 + 15` for each key, of which it keeps one. -/
def keyLots (K : ℕ) : ℕ := K * (1 + 15)
/-- The nonce lots that a dealer keeps, as in the specification: `⌈views (f + 1)/N⌉` for `K L` views, `f + 1 = 9` and
`N = 25`. -/
def keptLots (K : ℕ) : ℕ := (K * row8.L * 9 + 24) / 25
/-- The chunks of 128 values that the test at degree `f` reads, for `Λ` lots, `ks` key lots and `V` views. -/
def chunksOf (Λ ks V : ℕ) : ℕ := (17 * Λ + 17 * ks + 17 + 36 * V + 127) / 128
/-- The specification's order of these values: the seed of each lot, the opening of each key lot, the master, and for each
view the points of its four rows, nine coordinates each. Zeros fill the last chunk. -/
def layOf (Λ ks V : ℕ) (a : Fin (chunksOf Λ ks V)) (p : Fin 128) :
    Option (((Fin Λ × Bool ⊕ Unit) ⊕ (Fin V × Fin 4)) × Fin 17) :=
  let n := 128 * a.val + p.val
  if h : n < 17 * Λ then some (.inl (.inl (⟨n / 17, by omega⟩, false)), ⟨n % 17, by omega⟩)
  else if n < 17 * Λ + 17 * ks then
    if h : n / 17 - Λ < Λ then some (.inl (.inl (⟨n / 17 - Λ, h⟩, true)), ⟨n % 17, by omega⟩) else none
  else if n < 17 * Λ + 17 * ks + 17 then some (.inl (.inr ()), ⟨n % 17, by omega⟩)
  else
    let m := n - (17 * Λ + 17 * ks + 17)
    if h : m / 36 < V then some (.inr (⟨m / 36, h⟩, ⟨m % 36 / 9, by omega⟩), ⟨m % 9, by omega⟩) else none
/-- **The design's setting.** 25 parties, the first 8 corrupt; `U` sessions of `K` keys, session `s` from range `first s` on,
in ranges of `L` views; per dealer the key lots, the kept nonce lots and 48 spare nonce lots; ML-DSA-65 on ideal
draws, with at most 1,000 passes of the signer's loop, for identity keys; tags of 10 bytes; and a block that names its view
by its first 8 bytes, highest first.

Besides what the game leaves out or changes, it differs from the specification in these points. A session starts at a
multiple of `L`, where the chain's first view is 1 (`committee` has this form too), and `K` has no upper bound, where a session has up to 16 keys. The
lock's field comes with the coordinates of some basis over `F_q`, where the specification fixes `F_q[U]/(U^9 - 10)` with
the powers of `U`. A vouch signs a fixed prefix `pre`, the key, the table's digest and the key's terms. The terms of key
`k` of session `s` are the bytes of the number `first s + k` of its range alone, where the specification's terms hold a
note, the first view, the number of views, `L` and the keys. They cover view `v` if that number is `v / L`. -/
def design (U K : ℕ) (pre : Bytes) (first : Fin U → ℕ) : Setting where
  N := 25
  U := U
  L := row8.L
  B := row8.B
  Λ := keyLots K + keptLots K + 48
  ks := keyLots K
  ny := keptLots K
  b := row8.b
  R := 0
  C := univ.filter fun i : Fin 25 => i.val < 8
  share := Draw.pair row8.s1 row8.s2
  nonce := Draw.pair row8.y1 row8.y2
  Γ := World.rom.mldsa false Stock.key 1000 55
  str := fun pk terms => pre ++ pk.encode ++ terms
  K := K
  ν := 5
  reps := 16
  repsE := 10
  F := Field9
  Tag := Fin 10 → Fin 256
  view := fun M => numOf (M.take 8).reverse
  Bits := RangeKeys.Sampler.Blocks
  shape := fun a => if a.val < keyLots K then RangeKeys.Sampler.shapeOf row8.s1 row8.s2
    else RangeKeys.Sampler.shapeOf row8.y1 row8.y2
  terms := fun s k => bytesOf (first s + k.val)
  covers := fun x v => v / row8.L = numOf (x.drop 64)
  coords := field9Coords
  first := first
  chunks := chunksOf (keyLots K + keptLots K + 48) (keyLots K) (K * row8.L)
  lay := layOf _ _ _

/-- **The design meets the premise of the seven claims on the preparation**, for any number of sessions, at least one key a
session, any prefix, and any first ranges of the sessions, equal ones among them. The setting is valid
(`Setting.Valid`, which asks for a sampler with the lots' distributions). A well-formed plan on a well-formed deal exists, in which all 25 dealers pass and
each keeps a lot of group `k` for key `k`. A plan supplies a nonce for each view exactly when all 25 dealers pass. An
adversary with a bound on its calls exists. Four more facts concern the views game and the vouches: the views game's
sizes hold, its signer is the row's (whose premises `Freshet.Rows.RowsFit` meets), the string of a vouch names its
key and terms, and terms cover only the views of their key's range. The seven claims use none of these. The joined claims
need them (`JoinedFit`). -/
def DesignFit : Prop := ∀ (U K : ℕ) (pre : Bytes) (first : Fin U → ℕ), 1 ≤ K →
  let G := design U K pre first
  G.Valid ∧
  (∃ π : Plan G, π.Ok ∧ π.deal.Ok ∧ π.r + 1 = 25 ∧ ∀ i k, (π.deal.key i k).val / (1 + 15) = k.val) ∧
  (∀ π : Plan G, π.size = G.V ↔ π.r + 1 = 25) ∧
  (∃ (𝒜 : Adversary G) (Q : ℕ), ∀ i, (𝒜 i).Calls Move.isDealing Q) ∧
  G.views.Valid ∧ G.views.S = row8.signer ∧
  (∀ pk terms pk' terms', G.str pk terms = G.str pk' terms' → pk.encode = pk'.encode ∧ terms = terms') ∧
  ∀ (s : Fin G.U) (k : Fin G.K) (tab : Dig) (v : ℕ), G.covers (List.ofFn tab ++ G.terms s k) v →
    v / G.L = G.first s + k.val
/-- **The design meets the premises of the joined claims** (`Simulates`, `Counts`, `Showing.Reduces` and the four forgery bounds),
for any number of sessions, at least one key a session, any prefix and any first ranges (as `first s = s K` for one attempt
at each range of views, or equal first ranges for repeated attempts). The setting fits (`Setting.Fit`). The identity scheme makes a key, and
signs, with at most 2,002 calls of `H`. The views game's signer meets the premises of the one-signer bound at the row's
widths, with a sampler's excess of `2^-77` and a mass of `16/2^1000`. A nonce's image is at most `1 + imageE` times as likely
as a uniform vector in its public form, for all matrices but a share `2^-200`, and so is the image of an exact nonce at
`1 + rawE`. An offset exists, and each of the two games
has an adversary with bounds on its calls and its other moves. -/
def JoinedFit : Prop := ∀ (U K : ℕ) (pre : Bytes) (first : Fin U → ℕ), 1 ≤ K →
  let G := design U K pre first
  G.Fit ∧ G.SchemeCalls 2002 ∧ G.views.S.Fit row8.widths (1 / 2 ^ 77) (16 / 2 ^ 1000) ∧
  0 ≤ Rows.imageE ∧ Core.ImageNear G.views.S Rows.imageE (1 / 2 ^ 200) ∧
  (0 ≤ Rows.rawE ∧ Core.Late.RawNear row8.widths Rows.rawE (1 / 2 ^ 200)) ∧ Nonempty G.views.S.Off ∧
  (∃ (𝒜 : Adversary G) (qh qm : ℕ), (∀ i, (𝒜 i).Calls Move.isHash qh) ∧ ∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) qm) ∧
  ∃ (𝒜 : Showing.Adversary G) (qh qm : ℕ), (∀ i, (𝒜 i).Calls Showing.Move.isHash qh) ∧
    ∀ i, (𝒜 i).Calls (fun x => !Showing.Move.isHash x) qm
/-- **Two sessions may serve the same views.** At the design with two sessions from range 0, the setting fits, and one block
lies in view 0 of both sessions. The views game reads this block under the two names as blocks of two different views, each
under a key of its own session and with the block as its body. -/
def SharedViews : Prop :=
  let G := design 2 1 [] fun _ => 0
  G.Fit ∧ ∃ (M : Bytes) (v : Fin G.V), (∀ κ, G.view M = G.global κ v) ∧
    G.views.view (Names.named 0 M) ≠ G.views.view (Names.named 1 M) ∧
    ∀ κ : Fin G.U, G.views.view (Names.named κ M) / G.L = G.offset κ ∧ G.views.body (Names.named κ M) = M

/-! ## A small setting, and runs under fixed values -/
/-- Four parties, party 0 corrupt; one session of one key with two views; two lots a dealer (a key lot and a nonce lot,
so no spare); one repeat of each test; one value a sharing polynomial (the specification has two at four parties); the
field `F_q` for the locks; a sampler that gives 0, and the budget 0. -/
def tiny : Setting where
  N := 4
  U := 1
  L := 2
  B := 0
  Λ := 2
  ks := 1
  ny := 1
  b := 1
  R := 0
  C := {0}
  share := PMF.pure 0
  nonce := PMF.pure 0
  Γ := World.rom.mldsa false Stock.key 1000 55
  str := fun pk terms => pk.encode ++ terms
  K := 1
  ν := 1
  reps := 1
  repsE := 1
  F := Fq
  Tag := Unit
  view := List.length
  Bits := Unit
  shape := fun _ _ => 0
  terms := fun _ _ => []
  covers := fun _ v => v < 2
  coords := LinearMap.pi fun _ => LinearMap.id
  first := fun _ => 0
  chunks := chunksOf 2 1 (1 * 2)
  lay := layOf _ _ _
instance : NeZero tiny.U := ⟨Nat.one_ne_zero⟩
instance : NeZero tiny.N := ⟨by decide⟩
instance : NeZero tiny.Λ := ⟨by decide⟩
instance : NeZero tiny.K := ⟨Nat.one_ne_zero⟩
instance : NeZero tiny.V := ⟨by decide⟩

variable {G : Setting}
/-- Fixed values for the game's oracles and the honest dealers' coins. -/
abbrev Oracles (G : Setting) := (z : Point G) → z.Ans
/-- The host's calls under fixed values; identity keys sign nothing, and the run asks them nothing. -/
def answers (g : Oracles G) : (x : Point G ⊕ Party G × Bytes) → Below G x
  | .inl z => g z
  | .inr _ => none
/-- A move is answered: a request to an honest party gets a value, and a submission is taken. -/
def Answered : (x : Move G) → x.Reply → Prop
  | .ask .., r => r.isSome = true
  | .submit .., b => b = true
  | _, _ => True
/-- The adversary's moves, each answered by the host in turn under the values `g`. -/
inductive Runs (g : Oracles G) (a : Rho × Mat) : List (Move G) → State G → State G → Prop
  | nil (s : State G) : Runs g a [] s s
  | cons {x : Move G} {rest : List (Move G)} {s s' s'' : State G} (r : x.Reply) :
      fixed (answers g) (host a x s) = .pure (r, s') → Answered x r → Runs g a rest s' s'' → Runs g a (x :: rest) s s''
/-- The kinds of requests to an honest process. -/
inductive Kind
  | deal | take | give | echoDeal | spares | echoPlan | openKeys | key | openMasters | table | vouch | columns | decode
  | notarize | finalize
/-- The kind of a move, if it is a request to a process. -/
def kindOf : Move G → Option Kind
  | .ask _ _ x => some (match x with
    | .deal => .deal | .take _ => .take | .give _ => .give | .echoDeal _ => .echoDeal | .spares => .spares
    | .echoPlan _ => .echoPlan | .openKeys => .openKeys | .key .. => .key | .openMasters => .openMasters
    | .table .. => .table | .vouch _ => .vouch | .columns _ => .columns | .decode .. => .decode
    | .notarize .. => .notarize | .finalize .. => .finalize)
  | _ => none

/-- **Each kind of request can be answered, up to finalize votes.** The setting `tiny` is valid, and for any values of the oracles and any
matrix some moves lead its four parties from the empty state to finalize votes: every move is answered, each kind of
request occurs, every honest party forms one key `t` and sends a finalize vote on the empty block of view 0, and at least
`N - 2f` honest parties count as voters for it under `t` (`State.finalizers`). The moves are chosen after the values of the
oracles and may depend on the honest dealers' coins. The run forms no finalization: no share is assembled, no signature or
card is made, and identity keys sign nothing. The request for spares shows nothing, since `tiny` has no spare lot. -/
def HonestRun : Prop := tiny.Valid ∧
  ∀ (g : Oracles tiny) (a : Rho × Mat), ∃ (moves : List (Move tiny)) (s : State tiny) (t : Vec 6 Fq),
  Runs g a moves .empty s ∧ (∀ k : Kind, ∃ x ∈ moves, kindOf x = some k) ∧
  (∀ l ∉ tiny.C, (s.proc 0 l).keys 0 = some t ∧ (s.proc 0 l).v3 0 = some []) ∧
  tiny.N - 2 * tiny.f ≤ #(s.finalizers a (PK.of a t) [])

/-! ## Controls -/
/-- **One nonce for two views is refused** by the test of the table, in any setting. -/
def RefusesRepeat : Prop := ∀ (G : Setting) (π : Plan G) (entries : Fin G.V → Option (Fin G.V × Vec 6 (ZMod 16)))
  (v v' n : Fin G.V) (w w' : Vec 6 (ZMod 16)), v ≠ v' → entries v = some (n, w) → entries v' = some (n, w') →
  ¬ π.Entries entries
/-- **A rising table passes.** At the design, with all 25 dealers passing, view `v` may take nonce `v`. With any number of
passing dealers, view `v` may take nonce `v` if that nonce lies within the supply, and no nonce otherwise. -/
def RisingPasses : Prop := ∀ (U K : ℕ) (pre : Bytes) (first : Fin U → ℕ)
  (π : Plan (design U K pre first)), 1 ≤ K →
  (π.r + 1 = 25 → π.Entries fun v => some (v, 0)) ∧ π.Entries fun v => if v.val < π.size then some (v, 0) else none
/-- **A place of a nonce beyond the supply can repeat a place of a nonce within it.** In the valid setting `tiny`, a
well-formed plan supplies one nonce, and a place of nonce 1 is a place of nonce 0. So `Layout` needs its premise
`Plan.Uses`. -/
def BeyondSupply : Prop := tiny.Valid ∧ ∃ π : Plan tiny, π.Ok ∧ π.deal.Ok ∧ π.size = 1 ∧
  ∃ i i' : Fin tiny.D, π.place (.inr 1) i' = π.place (.inr 0) i
/-- **Values off one row fit two.** In any valid setting, values at the parties of `H` that lie on no row of degree `f` fit two
different rows on two sets of `f + 1` of these parties; and values off one row exist on any `f + 2` parties, as on the
three honest parties of `tiny`. -/
def TwoFits : Prop := (∀ (G : Setting), G.Valid → ∀ (H : Finset (Party G)) (y : Party G → G.F), (¬ ∃ p : Row G, ∀ j ∈ H, y j = Locks.evalRow p (G.x j)) →
    ∃ S S' : Finset (Party G), S ⊆ H ∧ S' ⊆ H ∧ #S = G.f + 1 ∧ #S' = G.f + 1 ∧ ∃ p p' : Row G, p ≠ p' ∧
      (∀ j ∈ S, y j = Locks.evalRow p (G.x j)) ∧ ∀ j ∈ S', y j = Locks.evalRow p' (G.x j)) ∧
  (∀ (G : Setting), G.Valid → ∀ H : Finset (Party G), G.f + 2 ≤ #H → ∃ y : Party G → G.F, ¬ ∃ p : Row G, ∀ j ∈ H, y j = Locks.evalRow p (G.x j)) ∧
  ∃ y : Party tiny → tiny.F, ¬ ∃ p : Row tiny, ∀ j ∈ ({1, 2, 3} : Finset (Party tiny)), y j = Locks.evalRow p (tiny.x j)
/-- **Scores of one's own pass on any rows.** In any valid setting, for all weights, holdings and mask points, each party
can be shown scores of its own with which its holding passes both tests. So the test binds rows only because the echoers
of a deal took the same scores, which the deal names. -/
def OwnScores : Prop := ∀ (G : Setting), G.Valid → ∀ (w : Weights G) (held : Party G → Holding G)
  (masks : Party G → (Fin G.reps → Fq) × (Fin G.repsE → Fq)),
  ∃ sc : Party G → Scores G, ∀ l, Passes w (sc l) (held l) (masks l) l
/-- **False rows occur.** The setting `tiny` is valid. Under any values of the oracles that give zero weights at the headers
of the corrupt party 0, answered moves lead from the empty state to false rows under a held deal (`Ending.FalseRows`). And
in the game itself, an adversary with `Q = 3` counted moves reaches false rows with positive chance. So `RowsConsistent`
bounds an event that can happen. The chance comes from guessing digests: the three counted moves are requests `give`, so
the adversary calls no root. Three guessed roots of 64 bytes give at most `2^-1536`, by a count by hand, below the term `9 Q²/2^512`, so this control does not test
the term in `(2/q)^reps`. -/
def FalseRowsOccur : Prop := tiny.Valid ∧
  (∀ (g : Oracles tiny) (a : Rho × Mat), (∀ hd, g (.weights 0 0 hd) = ⟨0, 0⟩) →
    ∃ (moves : List (Move tiny)) (s : State tiny), Runs g a moves .empty s ∧
      ∀ pub F ok, Ending.FalseRows ⟨a, pub, F, ok, s⟩) ∧
  ∃ 𝒜 : Adversary tiny, (∀ i, (𝒜 i).Calls Move.isDealing 3) ∧ 0 < chance 𝒜 Ending.FalseRows

end Freshet.Dealing.Witness
