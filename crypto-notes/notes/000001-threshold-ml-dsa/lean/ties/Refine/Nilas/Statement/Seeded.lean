import Refine.Nilas.Statement.GameU
import Nilas.Statement.QuantumU
import Common.Hops.Statement.Growing
/-!
# The game on the code, with the streams of draws

In `Statement/Game.lean` each draw reads fresh bytes. Here the two streams of draws are random functions of their whole input,
the crate reads them as it is written, and the adversary may call them too. Offer reads the share stream at
`seed ‖ lasting ‖ h ‖ i`, for the hash `h` of the list and the place `i`. Commit reads the nonce stream at `seed ‖ hedge ‖ kid ‖ made`,
where the hedge is a part of the share's draw.

Section 7 of specs/nilas.md asks that seeds are uniform or that `lasting` stays secret. So one of the two inputs of an Offer is
uniform and hidden until the party is corrupted, and the adversary names the other. If `seedNamed` holds, it names the seed, and the
application passes no seed twice for one place and one hash of a list. Otherwise it names `lasting` at each Offer, and the seed is
new. In both forms it names the seed of each Commit. All other moves, the corruption and the win are those of `Statement/Game.lean`.

The claims bound a win here by a win in the game on fresh bytes, at the reduction `toCode`.

**Outside.** One form holds for all parties. The seeds of identity keys and the coins of their signatures stay uniform and
hidden. A named value depends only on what the adversary has seen, so a source that repeats a hidden seed is not played. A lasting
secret serves only lists of this threshold and parameter set. The game holds one domain, and the share's input holds none: if one
seed, lasting secret and list serve two domains, the two replies differ by `(A - A') s₁` and so show `s₁`. The log of seeds must
span all domains, and the crate keeps no such log. No single run is read, though a read would show `lasting`. No run returns to an earlier state, where a named
seed would repeat a nonce. Hidden values are uniform on 64 bytes: from a source with 256 bits of state, the same count gives
`2 q (n + U) / 2^256`, about `2^-87` at `q = 2^128` and `U = 2^40`. For quantum calls the gap of the roots in `Within` would then be `2^-42` at
`(q, d) = (2^64, 2^64)`, `2^-10` at `(2^128, 2^64)`, and above 1 at `(2^128, 2^128)`.
-/
noncomputable section
namespace Refine.Nilas.Seeded
open Aeneas Aeneas.Std Result Common Rust nilas Classical Function MeasureTheory
open Refine.Nilas.Code

/-- An input of the share stream, or of the nonce stream if the flag is set. -/
abbrev Spot := Bool × Bytes
/-- The same oracles, with the two streams of draws read from `d`. -/
def streams (O : Oracles) (d : Spot → Fresh) : Oracles :=
  { O with g := fun l x => if l = label "nilas/draw-share" then fun i => (List.ofFn (d (false, x))).getD i 0
      else if l = label "nilas/draw-nonce" then fun i => (List.ofFn (d (true, x))).getD i 0 else O.g l x }
/-- The crate's outside calls also run on such streams. -/
def Streams {Y : Setting} (C : Outside Y) : Prop := ∀ g a d, Runs (C.X (streams (C.O g a) d)) (streams (C.O g a) d)
/-- The tables of this game: the streams, and the hidden inputs by number. -/
abbrev Cell := Spot ⊕ ℕ
abbrev Cell.Ans : Cell → Type := Two (fun _ => Fresh) fun _ => Dig
def Cell.law : (c : Cell) → PMF c.Ans | .inl _ => unif Fresh | .inr _ => unif Dig
/-- An input without its hidden part, and the input with the hidden part `n` put in at place `o`. -/
def rest (named h : Dig) (tail : Bytes) : Bytes := List.ofFn named ++ List.ofFn h ++ tail
def put (o : ℕ) (n : Dig) (r : Bytes) : Bytes := r.take o ++ List.ofFn n ++ r.drop o

/-! ## The game -/
variable (Y : Setting) in
inductive Move | code (x : Code.Move Y) | offer (p : ℕ) (list : Slice U8) (i : U8) (named : Dig) | commit (ℓ : ℕ) (seed : Dig)
  | stream (s : Spot)
variable {Y : Setting}
abbrev Move.Reply : Move Y → Type | .code x => x.Reply | .stream _ => Fresh | _ => Said
/-- The state of the game on fresh bytes, and what each party has offered on. -/
structure State where (code : Code.State) (offered : List (ℕ × Bytes))
def shareOf : Stage → Option party.Share | .opened x => some x.share | .signer x => some x.share | _ => none

variable (seedNamed : Bool) (X : Oracles → nilas.Ext) (O : Oracles) (u : (c : Cell) → c.Ans)
/-- The calls that draw run on the streams. The bytes `D` are noted for a corruption to show, and the crate is not given them. The
seed of run number `ℓ` is the hidden input `ℓ`, unless the adversary names it. -/
def host : (x : Move Y) → State → Nilas.Code Bytes Y.row.b (x.Reply × State)
  | .stream z, s => pure (u (.inl z), s)
  | .code (.offer ..), s => pure (none, s)
  | .code (.commit _), s => pure (none, s)
  | .code x, s => (fun r => (r.1, ⟨r.2, s.offered⟩)) <$> Code.host X O x s.code
  | .offer p x i named, s => pure (match s.code.parties[p]? with
    | some ⟨_, lasting, some id⟩ =>
      let r := rest named (ans O Y.set Y.row.b (.list (listOf (bytes x.val)).1)) (Nilas.le 1 i.val)
      if p ∉ s.code.corrupt ∧ Listed Y (bytes x.val) i.val (bytes id.public.val) ∧ (seedNamed → (p, r) ∉ s.offered) then
        let seed : Dig := if seedNamed then named else u (.inr s.code.next)
        let D : Fresh := u (.inl (false, if seedNamed then put 64 lasting r else put 0 seed r))
        match @offer (X (streams O fun z => u (.inl z))) O.domain (seed, D) (if seedNamed then lasting else named) p id x i with
        | some (y, some v) =>
          (y, ⟨{ s.code with runs := update s.code.runs s.code.next (some v), next := s.code.next + 1 }, (p, r) :: s.offered⟩)
        | some (y, none) => (y, s)
        | none => (none, ⟨{ s.code with broke := true }, s.offered⟩)
      else (none, ⟨{ s.code with broke := s.code.broke || (value (@list.Group.new (X O) x (arr 32#usize O.domain))).isNone },
        s.offered⟩)
    | _ => (none, s))
  | .commit ℓ seed, s =>
    let D : Fresh := ((s.code.runs ℓ).bind (shareOf ·.stage)).elim 0 fun x => u (.inl (true,
      put 64 (fixed 64 x.secret.hedge.val) (rest seed (fixed 64 x.kid.val) (Nilas.le 4 x.made.val))))
    let y := onRun ℓ s.code (@commit (X (streams O fun z => u (.inl z))) (seed, D))
    pure (y.1, ⟨y.2, s.offered⟩)
variable (Y) in
abbrev Adversary := (Rho × Mat) × List Bytes → Prog (Move Y) Move.Reply Output
/-- The lasting secret of party `p` is the hidden input `p`, unless the adversary names it at each Offer. -/
def game (C : Outside Y) (g : Y.Table) (n : ℕ) (A : Adversary Y) : Nilas.Code Bytes Y.row.b Prop := do
  let a ← sample (unif (Rho × Mat))
  let seeds ← each n fun _ => sample (unif Coins)
  match (List.ofFn fun p => (seeds p, if seedNamed then u (.inr p.val) else 0)).mapM (@enrol (C.X (C.O g a)) Y.ids) with
  | none => pure True
  | some ps => do
    let r ← (A (a, ps.map Party.key)).serve (host seedNamed C.X (C.O g a) u) ⟨⟨ps, [], fun _ => none, 0, [], false, []⟩, []⟩
    pure (@wins Y (C.X (C.O g a)) r.1 r.2.code)
/-- The chance of a win, over all tables drawn whole. -/
def chance (C : Outside Y) (n : ℕ) (A : Adversary Y) : ENNReal :=
  letI : ∀ z : Nilas.Point Bytes Y.row.b, MeasurableSpace z.Ans := fun _ => ⊤
  letI : ∀ c : Cell, MeasurableSpace c.Ans := fun _ => ⊤
  ∫⁻ g, ∫⁻ u, Common.fixed g (game seedNamed u C g n A) True ∂Measure.infinitePi (fun c => (Cell.law c).toMeasure)
    ∂Measure.infinitePi fun z => (Nilas.Point.law z).toMeasure

/-! ## The reduction to the game on fresh bytes -/
/-- The bytes `D` with the hedge `n` in place of their own. -/
def patch (D : Fresh) (n : Dig) : Fresh := fun j => if h : 48 ≤ j.val ∧ j.val < 112 then n ⟨j.val - 48, by omega⟩ else D j
/-- The place of the hidden part in an input. -/
def place (nonce : Bool) : ℕ := if nonce || seedNamed then 64 else 0
/-- A private table of the reduction: one for all inputs, and one for each hidden value that was shown, by its stream and number. -/
abbrev Own := Spot ⊕ Bool × ℕ × Bytes
/-- What the reduction notes of a run: the party, the rest of the share's input, the key id and the seeds of its nonces. -/
structure Line where (p : ℕ) (rest : Bytes) (kid : Dig) (seeds : List Dig)
/-- The runs, the hidden values that were shown, and the inputs that were set. -/
structure Book where (lines : List Line) (shown : Bool → List (ℕ × Dig)) (set : List ((Bool × ℕ × Bytes) × Fresh))
variable (Y) in
abbrev Back := Prog (Code.Move Y ⊕ Own) (Two Code.Move.Reply fun _ => Fresh)
def below (x : Code.Move Y) : Back Y x.Reply := call (R := Two Code.Move.Reply fun _ : Own => Fresh) (.inl x)
def own (c : Own) : Back Y Fresh := call (R := Two Code.Move.Reply fun _ : Own => Fresh) (.inr c)
/-- A hidden value is drawn when it is first shown. -/
def named {Q : Type} {R : Q → Type} (k : ℕ) (l : List (ℕ × Dig)) : Prog Q R (Dig × List (ℕ × Dig)) := match l.find? (·.1 = k) with
  | some e => pure (e.2, l)
  | none => (fun n => (n, l ++ [(k, n)])) <$> sample (unif Dig)
def Book.show (B : Book) (b : Bool) (k : ℕ) : Back Y (Dig × Book) :=
  (fun r => (r.1, { B with shown := update B.shown b r.2 })) <$> named k (B.shown b)
/-- The number of the hidden input of run `ℓ`. -/
def handle (p ℓ : ℕ) : ℕ := if seedNamed then p else ℓ
/-- The draws of a run as this game shows them, for the hidden input `n` and the hedge. -/
def Line.drawn (L : Line) (n hedge : Dig) (v : Drawn × (ℕ → Option Drawn)) : Drawn × (ℕ → Option Drawn) :=
  ((if seedNamed then fix 64 L.rest else n, patch v.1.2 hedge), fun j => (v.2 j).map fun d => (L.seeds.getD j 0, d.2))
/-- The inputs at which run `ℓ` drew, with their values. -/
def Line.cells (L : Line) (ℓ : ℕ) (v : Drawn × (ℕ → Option Drawn)) : List ((Bool × ℕ × Bytes) × Fresh) :=
  ((false, handle seedNamed L.p ℓ, L.rest), v.1.2) ::
    (List.range L.seeds.length).filterMap fun j => (v.2 j).map fun d => ((true, ℓ, Seeded.rest d.1 L.kid (Nilas.le 4 j)), d.2)
/-- The runs of a corrupted party, one after the other. The inputs of a run are set when it is first shown. -/
def showRuns : List ((Line × ℕ) × Drawn × (ℕ → Option Drawn)) → Book → Back Y (List (Drawn × (ℕ → Option Drawn)) × Book)
  | [], B => pure ([], B)
  | x :: l, B => do
    let n ← B.show false (handle seedNamed x.1.1.p x.1.2)
    let hedge ← n.2.show true x.1.2
    let v := x.1.1.drawn seedNamed n.1 hedge.1 x.2
    let new := if ∃ e ∈ B.shown true, e.1 = x.1.2 then [] else x.1.1.cells seedNamed x.1.2 v
    let r ← showRuns l { hedge.2 with set := new ++ hedge.2.set }
    pure (v :: r.1, r.2)
def Book.note (B : Book) (ℓ : ℕ) (f : Line → Line) : Book := { B with lines := B.lines.modify ℓ f }
def passed : Said → Bool | some (.Ok _) => true | _ => false
/-- What a call of a stream reads of the book: the shown values and the inputs that were set. -/
abbrev Data := (Bool → List (ℕ × Dig)) × List ((Bool × ℕ × Bytes) × Fresh)
/-- A call of a stream whose hidden part was shown reads the value that was set, or else the table of that part. Each other call
reads the table of all inputs. -/
def fromBook {Q : Type} {R : Q → Type} (cell : Own → Prog Q R Fresh) (t : Data) (z : Spot) : Prog Q R Fresh := let o := place seedNamed z.1
  match (t.1 z.1).find? fun e => o + 64 ≤ z.2.length ∧ e.2 = fix 64 (z.2.drop o) with
  | some e => let c := (z.1, e.1, z.2.take o ++ z.2.drop (o + 64))
    (t.2.find? (·.1 = c)).elim (cell (.inr c)) fun y => pure y.2
  | none => cell (.inl z)
def relay : (x : Move Y) → Book → Back Y (x.Reply × Book)
  | .stream z, B => (·, B) <$> fromBook seedNamed own (B.shown, B.set) z
  | .code (.offer ..), B => pure (none, B)
  | .code (.commit _), B => pure (none, B)
  | .offer p x i named, B => do
    let r := rest named (← below (.point (.list (listOf (bytes x.val)).1))) (Nilas.le 1 i.val)
    if seedNamed ∧ (p, r) ∈ B.lines.map fun L => (L.p, L.rest) then pure (none, B) else
      (fun y => (y, if passed y then { B with lines := B.lines ++ [⟨p, r, 0, []⟩] } else B)) <$> below (.offer p x i)
  | .commit ℓ seed, B =>
    (fun y => (y, if passed y then B.note ℓ fun L => { L with seeds := L.seeds ++ [seed] } else B)) <$> below (.commit ℓ)
  | .code (.open ℓ request τ), B => do
    let y ← below (.open ℓ request τ)
    match B.lines[ℓ]?, (termsOf (bytes request.val)).bind fun e => openOf Y.T ((bytes request.val).drop e.2) with
    | some L, some (S, ds, salt, _) =>
      let key := below (.point (.key (fix 64 (L.rest.drop 64)) S ds salt (terms τ)))
      if passed y then key >>= fun kid => pure (y, B.note ℓ fun L => { L with kid := kid }) else pure (y, B)
    | _, _ => pure (y, B)
  | .code (.corrupt p), B => do
    match ← below (.corrupt p) with
    | none => pure (none, B)
    | some v =>
      let n ← if seedNamed then B.show false p else pure (0, B)
      let r ← showRuns seedNamed ((B.lines.zipIdx.filter (·.1.p = p)).zip v.2.2) n.2
      pure (some ({ v.1 with lasting := n.1 }, v.2.1, r.1), r.2)
  | .code x, B => (·, B) <$> below x
/-- The reduction runs the adversary once. It answers the streams from private tables, draws the hidden values of a party at its
corruption, and sets the inputs of that party's draws to the bytes that the game below shows. -/
def back : Layer ((Rho × Mat) × List Bytes) (Move.Reply (Y := Y)) Output ((Rho × Mat) × List Bytes) (Code.Move.Reply (Y := Y)) Output :=
  ⟨Book, Own, fun _ => Fresh, fun _ => unif Fresh, fun i => pure (i, ⟨[], fun _ => [], []⟩), relay seedNamed, fun o _ => pure o⟩
def toCode (A : Adversary Y) : Code.Adversary Y := (back seedNamed).run A

/-! ## The claims -/
def Move.isOracle : Move Y → Bool | .code x => x.isOracle | .stream _ => true | _ => false
def Move.isOffer : Move Y → Bool | .offer .. => true | _ => false
def Moves (A : Adversary Y) (qS U w : ℕ) : Prop := ∀ i,
  (A i).Calls (fun x => !x.isOracle) qS ∧ (A i).Calls Move.isOffer U ∧ Leaves (fun o => o.sigs.length ≤ w) (A i)
/-- **One hidden input is enough.** For `q` calls of all oracles, the streams among them, a win here costs a win in the game on fresh
bytes, a guess of a hidden input or hedge, or two equal ones. The term `n / 2^256` pays for an identity key whose seed is `ρ`, as in
`Code.Carried`, so it stands twice in the composed bound. The reduction adds at most one oracle call for each other move. -/
def Carried : Prop := ∀ (Y : Setting) (C : Calls Y) (seedNamed : Bool) (n q qS U w : ℕ) (A : Adversary Y), Y.Ok →
  Streams C.toOutside → Moves A qS U w → (∀ i, (A i).Calls Move.isOracle q) →
  chance seedNamed C.toOutside n A ≤ Code.chance C.toOutside n (toCode seedNamed A) + n / 2 ^ 256 + (2 * q + n + U) * (n + U) / 2 ^ 512 ∧
  Code.Counted (toCode seedNamed A) (q + qS) qS U w
/-- **The same under the rules on oracles**, which quantum adversaries meet. The two steps hide `n + U` values each. -/
def CarriedRules : Prop := ∀ (Y : Setting) (C : Calls Y) (seedNamed : Bool) (n qS U w : ℕ) (A : Adversary Y) (v : Rules), Y.Ok →
  Streams C.toOutside → Moves A qS U w → v.Bounds Move.isOracle A → let μ : ℝ := (n + U) / 2 ^ 512
  0 ≤ v.hideX 1 0 μ → 0 ≤ v.hideE 1 0 μ →
  Near ((chance seedNamed C.toOutside n A).toReal - n / 2 ^ 256) (Code.chance C.toOutside n (toCode seedNamed A)).toReal
    (2 * v.hideX 1 0 μ) (2 * v.hideE 1 0 μ + (n + U) ^ 2 / 2 ^ 512) ∧
  Code.Moves (toCode seedNamed A) qS U w ∧ (v.under (max · 1) (qS + 2)).Bounds Code.Move.isOracle (toCode seedNamed A)
/-- **What the hidden input protects.** The secret part `s₁` of the share, its opening and its hedge follow from the stream's value at
the input of the Offer. So whoever knows both inputs reads them by one call, and an input that repeats gives them again.
`Witness/SeedControl.lean` turns this into a win. -/
def StreamGivesShare : Prop := ∀ (Y : Setting) (C : Calls Y) g a (d : Spot → Fresh) (seed lasting : Dig) p id x (i : U8), Y.Ok →
  Streams C.toOutside → Listed Y (bytes x.val) i.val (bytes id.public.val) → let O := C.O g a
  let D := d (false, put 64 lasting (rest seed (ans O Y.set Y.row.b (.list (listOf (bytes x.val)).1)) (Nilas.le 1 i.val)))
  ∃ y r o, @offer (C.X (streams O d)) O.domain (seed, D) lasting p id x i = some (y, some r) ∧ r.stage = .offer o ∧
    intVec 5 o.secret.s1.val = (Y.shareFrom D).1.1 ∧ fixed 48 o.opening.val = (Y.shareFrom D).2 ∧
    patch D (fixed 64 o.secret.hedge.val) = D
/-- **With numbers.** At the rows of specs/nilas.md, for at most `2^128` calls of all oracles by the reduction and `2^40`
Offers, a win costs at most the bound of `Code.SecureAtRows` at the reduction, plus the terms of the streams. -/
def SeededAtRows : Prop := ∀ (Y : Setting) (C : Calls Y) (seedNamed : Bool) (n q qS U w qI : ℕ) (A : Adversary Y), Y.Ok →
  Nilas.Bounded Y.I qI → Streams C.toOutside → Moves A qS U w → (∀ i, (A i).Calls Move.isOracle q) →
  Nilas.calls Y.P n (q + qS) qS w qI ≤ 2 ^ 128 → U ≤ 2 ^ 40 → let B := toModel C.mat (toCode seedNamed A)
  chance seedNamed C.toOutside n A ≤ ENNReal.ofReal (Nilas.outside Y.P Y.I n w B + 1.004 * stockTerms n U B + 1 / 2 ^ 203) +
    2 * n / 2 ^ 256 + (2 * q + n + U) * (n + U) / 2 ^ 512
/-- **Under the rules, with the model's bound**, which holds for quantum adversaries: the reduction meets the rules at the
profile of `CarriedRules`, and `Code.SecureRules` gives its side. `Solvers` makes its terms advantages of quantum programs. -/
def SeededRules : Prop := ∀ (Y : Setting) (C : Calls Y) (seedNamed : Bool) (n qS U w qI : ℕ) (A : Adversary Y) (v : Rules), Y.Ok →
  Nilas.Bounded Y.I qI → Streams C.toOutside → Moves A qS U w → v.Bounds Move.isOracle A → let μ : ℝ := (n + U) / 2 ^ 512
  0 ≤ v.hideX 1 0 μ → 0 ≤ v.hideE 1 0 μ →
  Near ((chance seedNamed C.toOutside n A).toReal - n / 2 ^ 256) (ENNReal.ofReal (Nilas.rulesSide Y.P Y.I Y.row.widths (1 / 2 ^ 77)
    (16 / 2 ^ 1000) n qS U w qI (toModel C.mat (toCode seedNamed A)) (v.under (max · 1) (qS + 2))) + n / 2 ^ 256).toReal
    (2 * v.hideX 1 0 μ) (2 * v.hideE 1 0 μ + (n + U) ^ 2 / 2 ^ 512)
abbrev Attacker (Y : Setting) := Quantum.Attacker ((Rho × Mat) × List Bytes) (Move Y) Move.Reply Output
/-- The root of the chance here, less `n / 2^256`, is near the root of `b`, for `q` quantum calls in `d` layers and `h` classical calls. At
`n = 2^10` and `U = 2^40` the gap of the roots is `2^-170`, `2^-138` and `2^-106` at `(q, d) = (2^64, 2^64)`, `(2^128, 2^64)` and `(2^128, 2^128)`. -/
def Within (C : Outside Y) (n U q d h : ℕ) (A : Attacker Y) (b : ℝ) : Prop := let μ : ℝ := (n + U) / 2 ^ 512
  Near ((chance seedNamed C n A.shadow).toReal - n / 2 ^ 256) (ENNReal.ofReal b + n / 2 ^ 256).toReal (4 * √(d * q * μ))
    (2 * (h * μ) + (n + U) ^ 2 / 2 ^ 512)
/-- **With numbers, against a quantum adversary.** `N` bounds the adversary's calls and those that the game and the layers make in one
run. It does not bound the looser count of classical calls that `Solvers` certifies. -/
def SeededAtRowsQuantum : Prop := ∀ (Y : Setting) (C : Calls Y) (seedNamed : Bool) (n qS U w qI q d h N : ℕ) (A : Attacker Y), Y.Ok →
  Nilas.Bounded Y.I qI → Streams C.toOutside → A.Caps Move.isOracle 1 q d h → Moves A.shadow qS U w →
  q + h + (Nilas.own Y.P n qS w qI + (qS + 2)) ≤ N → d ≤ q → U ≤ N → N ≤ 2 ^ 256 →
  let B := toModel C.mat (toCode seedNamed A.shadow)
  Within seedNamed C.toOutside n U q d h A
    (Nilas.outside Y.P Y.I n w B + 1.006 * stockTerms n U B + N ^ 3 / 2 ^ 506 + U * (d + 1) * N / 2 ^ 359)
/-- The adversary with the last step of `Code.few`, which is classical and makes no call. -/
def few (R : ℕ) (A : Adversary Y) : Adversary Y := fun i => Output.drop R <$> A i
def fewQ (R : ℕ) (A : Attacker Y) : Attacker Y := ⟨A.S, A.start, fun i => ending (Output.drop R) (A.tree i)⟩
/-- **With FIPS 204 as the identity scheme**, by the model's forms of Theorem A of proofs/nilas.md (`Code.SecureStock`) and of Theorem B there at each `R` from 1 on
(`Code.SecureStockU`, whose assumptions and figures stand there). In the quantum part `C` bounds the classical calls of one run, and `N`
these with the quantum ones. `Solvers` certifies a looser count. At `T = 3`, `n = 2^10`, `U = 2^40`, `qI = 36008` and `q = h = qS = 2^64` the
premises hold at `2^80`, while that count passes `2^91` for Theorem A and `2^118` for Theorem B (`2^108` at `qS = 2^54`). The last two are four
times the figures of `Code.SecureStockU`. -/
def SeededStock : Prop := ∀ (Y : Setting) (G : Stream) (Λ : Layout) (S : Stock Y G Λ) (seedNamed : Bool) (n R qS U w qI : ℕ), Y.Ok →
  Y.K.Standard G Λ (Mldsa.par Y.ids) → Nilas.Bounded Y.I qI → Streams S.toOutside → U ≤ 2 ^ 40 → 1 ≤ R →
  let B (A : Adversary Y) := S.model (toCode seedNamed A)
  (∀ (A : Adversary Y) q, Moves A qS U w → (∀ i, (A i).Calls Move.isOracle q) → Nilas.calls Y.P n (q + qS) qS w qI ≤ 2 ^ 128 →
    let e : ENNReal := 2 * n / 2 ^ 256 + (2 * q + n + U) * (n + U) / 2 ^ 512
    chance seedNamed S.toOutside n A ≤ ENNReal.ofReal (mainTerms Λ G n U w 1.004 (B A) + 1 / 2 ^ 203) + e ∧
    chance seedNamed S.toOutside n A ≤ ENNReal.ofReal (mainTermsU Λ G n R U w (1 + 1 / 2 ^ 23) (B (few R A)) + 1 / 2 ^ 203 +
      R * n / 2 ^ 149 + n / 2 ^ 240) + e) ∧
  ∀ (A : Attacker Y) (q d h C N : ℕ), A.Caps Move.isOracle 1 q d h → Moves A.shadow qS U w →
    h + Nilas.own Y.P n qS w qI + 2 * (qS + 2) + 30000 * (U + 1) ≤ C → q + C ≤ N → d ≤ q → N ≤ 2 ^ 256 →
    Within seedNamed S.toOutside n U q d h A
      (mainTerms Λ G n U w 1.006 (B A.shadow) + N ^ 3 / 2 ^ 506 + U * (d + 1) * N / 2 ^ 359) ∧
    Within seedNamed S.toOutside n U q d h A (mainTermsU Λ G n R U w 1.002 (B (fewQ R A).shadow) + N ^ 3 / 2 ^ 505 +
      U * (d + 1) * N / 2 ^ 359 + R * n / 2 ^ 149 + n * ((d + C) * N ^ 2) / 2 ^ 496)
/-- **The forgers of identity keys**, as in `Code.SecureStock`. Each asks for at most `qS` signatures, and at ML-DSA-65 each is bounded in
turn by one on ideal draws. These terms are paid once for each key. The claim also serves the model's form of Theorem B of proofs/nilas.md, at `few R A` or `fewQ R A`. -/
def SeededForgers : Prop := ∀ (Y : Setting) (G : Stream) (Λ : Layout) (S : Stock Y G Λ) (seedNamed : Bool) (n qS U w qI p : ℕ), Y.Ok →
  Y.K.Standard G Λ (Mldsa.par Y.ids) → Nilas.Bounded Y.I qI → Streams S.toOutside →
  let F (A : Adversary Y) := forger Λ n p (S.model (toCode seedNamed A))
  (∀ A : Adversary Y, Moves A qS U w → Sends Sum.isLeft (F A) qS ∧
    Sends Sum.isLeft (Fips204.toIdeal false 1000 G Mldsa.used fun pk => F A pk.1) qS ∧
    ∀ q, (∀ i, (A i).Calls Move.isOracle q) → let N := Nilas.calls Y.P n (q + qS) qS w qI
      N ≤ 2 ^ 128 → U ≤ 2 ^ 40 → (∀ pk, (F A pk).Calls (·.isLeft) N) ∧ (Y.ids = .MlDsa65 → qS ≤ 2 ^ 64 →
        againstStandard G (Mldsa.par Y.ids) (F A) ≤ againstIdeal G (F A) + Fips204.matrixFails G Mldsa.used + 1 / 2 ^ 126)) ∧
  ∀ (A : Attacker Y) (q d h : ℕ), A.Caps Move.isOracle 1 q d h → Moves A.shadow qS U w → Y.ids = .MlDsa65 →
    √(againstStandard G (Mldsa.par Y.ids) (F A.shadow)) ≤ √(againstIdeal G (F A.shadow) +
      Fips204.inner G Mldsa.used q d (h + (qS + 2) + Nilas.own Y.P n qS w qI) qS) + Fips204.outer q d qS

/-! ## The reductions as quantum programs -/
/-- **The shadows are those of quantum adversaries.** The host answers an oracle call by at most that call and keeps its state, so the
chance of a shadow is the quantum chance. Dropping forgeries keeps moves and counts. The cuts of `Solvers` change nothing. -/
def Shadows : Prop := ∀ (Y : Setting) (seedNamed : Bool),
  (∀ X O u, Law.Pointwise Move.isOracle (fun _ => true) 1 (host (Y := Y) seedNamed X O u)) ∧
  (∀ R (A : Attacker Y), (fewQ R A).shadow = few R A.shadow ∧
    ∀ q d h, A.Caps Move.isOracle 1 q d h → (fewQ R A).Caps Move.isOracle 1 q d h) ∧
  ∀ (A : Adversary Y) qS U w, Moves A qS U w → (∀ R, Moves (few R A) qS U w) ∧
    (∀ R q, (∀ i, (A i).Calls Move.isOracle q) → ∀ i, (few R A i).Calls Move.isOracle q) ∧
    ∀ mat n qI, Nilas.Bounded Y.I qI → let B := toModel mat (toCode seedNamed A)
      Nilas.cut w B = B ∧ (∀ u, ShortLived.cut w (Nilas.toCore Y.P Y.I n U u B) = Nilas.toCore Y.P Y.I n U u B) ∧
        ∀ g, ShortLived.Many.cut w (Nilas.U.toCoreU Y.P Y.I U n (some g) 0 B).out = (Nilas.U.toCoreU Y.P Y.I U n (some g) 0 B).out
/-- How the reduction answers a call of an oracle: by `fromBook` on its book, or by that one call below. -/
def oracleAnswer (t : Data) : (x : Move Y) → Back Y x.Reply
  | .stream z => fromBook seedNamed own t z
  | .code x => below x
  | .offer .. => pure none
  | .commit .. => pure none
/-- After `N` moves the book holds at most `N` set inputs and `2 N` shown values. -/
def Slim (N : ℕ) (t : Data) : Prop := t.2.length ≤ N ∧ (t.1 false).length + (t.1 true).length ≤ 2 * N
/-- **The reduction keeps a quantum adversary quantum**, in the sense of `Hop.Growing`. It answers each call of an oracle by at most one
call, and makes at most one call of its own for each other move. Its price is not counted: a private random function with answers of
270,448 bytes, and the book in quantum-accessible memory, one such answer for each draw that a corruption showed (`2^70.2` bytes if
all `2^40` runs show 4,641 draws). The lists stand for indexed tables. -/
def BackReduces : Prop := ∀ (Y : Setting) (seedNamed : Bool), Hop.Growing (back (Y := Y) seedNamed) Move.isOracle Code.Move.isOracle
  (toCode seedNamed) (fun B => (B.shown, B.set)) Slim (oracleAnswer seedNamed) [Fresh] 1 (· + 2) 1
/-- The reduction `F` of the model, run on `toModel mat (toCode seedNamed A)`, answers a call of a stream by `fromBook` on the book, and each
other call by the routine of `F`, with `k` calls. A slot of the usual model costs `2 k` calls, and a move is charged four moves of `F`, of
`m` calls each, which is a loose count. -/
def Solves (mat : Rho × Mat → Rho → Mat) {I' Q' α' T Z : Type} {R' : Q' → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
    (o' : Q' → Bool) (F : Nilas.Adversary Y.P Y.I → I' → Prog Q' R' α') (fits : T → Prop)
    (route : T → (x : Nilas.Point Bytes Y.P.b) → Prog (Q' ⊕ Z) (Two R' V) x.Ans) (k m : ℕ) : Prop :=
  let W := Two (fun _ : Own => Fresh) (Two Nothing V)
  ∃ (σ : Type) (first host last : _) (data : σ → Data × Unit × T) (ans : _),
    (∀ x s, host (.code (.point x)) s = (·, s) <$> right (right (route (data s).2.2 x))) ∧
    (∀ z s, host (.stream z) s = (·, s) <$> fromBook seedNamed (fun c => call (R := Two R' W) (.inr (.inl c))) (data s).1 z) ∧
    Hop.Growing (⟨σ, Own ⊕ Empty ⊕ Z, W, laws (fun _ => unif Fresh) (laws (V₀ := Nothing) (fun _ => .pure ()) ν), first, host,
        last⟩ : Layer ((Rho × Mat) × List Bytes) (Move.Reply (Y := Y)) Output I' R' α') Move.isOracle o'
      (fun A => F (toModel mat (toCode seedNamed A))) data (fun N t => Slim N t.1 ∧ fits t.2.2) ans (Fresh :: Nilas.kinds Y.P) k
      (fun N => (k + 4 * m) * (N + 2)) (2 * k)
open Fips204 in
/-- **The whole chain is quantum.** The six reductions of the model's forms of Theorems A and B of proofs/nilas.md and both forgers of `Code.ForgersSolve`, run on both steps,
are quantum programs around a quantum adversary of this game, with the routines and tables that `Nilas.Solvers`,
`Nilas.U.Solvers` and `Code.ForgersSolve` name. The cuts change nothing (`Shadows`). -/
def Solvers : Prop := ∀ (Y : Setting) (seedNamed : Bool) (mat : Rho × Mat → Rho → Mat) (W : ShortLived.Widths) (σ0 : ℝ × ℝ)
  (n U w qI : ℕ), Nilas.Bounded Y.I qI → let m := Nilas.perMove Y.P n qI
  (∀ p, Solves seedNamed mat Nilas.Point.law Sum.isLeft (Nilas.toEuf Y.P Y.I n p) (fun _ : Unit => True)
    (fun _ x => Nilas.byOracle Y.P Y.I p [] (.inl x)) 1 m) ∧
  Solves seedNamed mat Nilas.Point.law (fun _ : Bytes => true) (fun B => Nilas.toMsis Y.P Y.I n (Nilas.cut w B)) (fun _ : Unit => True)
    (fun _ x => Nilas.plainly Y.P Y.I [] (.inl x)) 1 (m + 3 * w) ∧
  (∀ u, Solves seedNamed mat (laws Nilas.Priv.law fun e => e.elim) (fun _ : Bytes => true)
      (fun B (i : (Rho × Mat) × Vec 6 Fq) => ShortLived.toKey W (ShortLived.cut w (Nilas.toCore Y.P Y.I n U u B)) i.1 i.2)
      (_root_.Nilas.Small Y.P U) (Nilas.fromTables Y.P Y.I) 2 (m + 2 * (Y.P.cap + 7 * w + 2)) ∧
    Solves seedNamed mat (laws Nilas.Priv.law fun e => e.elim) (fun _ : Bytes => true)
      (fun B (i : (Rho × Mat) × Vec 6 Fq) => ShortLived.toSis W (ShortLived.cut w (Nilas.toCore Y.P Y.I n U u B)) i.1 i.2)
      (_root_.Nilas.Small Y.P U) (Nilas.fromTables Y.P Y.I) 2 (m + 2 * (Y.P.cap + 3 * w + 2))) ∧
  (∀ u, Solves seedNamed mat (laws (Nilas.U.Local.law Y.P Y.I) fun e => e.elim) (fun _ : Bytes => true)
    (fun B (i : (Rho × Mat) × Vec 6 Fq) =>
      ShortLived.Many.toKeyT W σ0 U u (Nilas.U.toCoreU Y.P Y.I U n none u (Nilas.cut w B)) i.1 i.2)
    (Nilas.U.SmallU Y.P U) (Nilas.U.fromBox Y.P Y.I) 2 (Nilas.U.perMoveU Y.P n U w qI)) ∧
  (∀ g, Solves seedNamed mat (laws (Nilas.U.Local.law Y.P Y.I) fun e => e.elim) (fun _ : Bytes => true)
    (fun B (i : (Rho × Mat) × Vec 6 Fq) => ShortLived.Many.toSisMany W U
      (ShortLived.Many.cut w (Nilas.U.toCoreU Y.P Y.I U n (some g) 0 (Nilas.cut w B)).out) i.1 i.2)
    (Nilas.U.SmallU Y.P U) (Nilas.U.fromBox Y.P Y.I) 2 (Nilas.U.perMoveU Y.P n U w qI)) ∧
  ∀ Λ G p, Solves seedNamed mat Nilas.Point.law Sum.isLeft (forger (Y := Y) Λ n p) (fun _ : Unit => True)
      (fun _ => byBlock Λ (R := RealReplies) fun x => call (R := Two RealReplies _) (.inl (.inl x))) 1 m ∧
    Solves seedNamed mat Nilas.Point.law Sum.isLeft (fun B => toIdeal false 1000 G Mldsa.used fun pk => forger (Y := Y) Λ n p B pk.1)
      (fun _ : Unit => True) (fun _ => byBlock Λ (R := IdealReplies) fun x =>
        (fun (o : Out) (t : Tail) => (Fin.append o t : Long)) <$> call (R := Two IdealReplies _) (.inl (.inl (.inl x))) <*>
          call (R := Two IdealReplies _) (.inl (.inl (.inr x)))) 2 (2 * m)
end Refine.Nilas.Seeded
