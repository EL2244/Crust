import MoulinUnaided.Statement.Tosses
import Glaze.Game.Quantum.Statement.Sessions
import Common.Hops.Statement.Boxes

/-! # The engine's tosses, against calls of `G` in superposition

The steps, the calls and the real host are those of `MoulinUnaided/Statement/Tosses`. The ideal host there fills a table at calls of `G` and reads the pieces of cheaters off it. The
ideal host here answers each call of `G` from written values and private oracles, with no draw and no change of state, so the call may come in superposition.

A commitment at `(s, j, r)` is the written one if a late holder has opened `r`. Else its fingerprint is `f (s, j, r)` and its pad is `g (s, j, fingerprint)`. So the pad behind a
listed commitment is read from its fingerprint by one call of `g`, with no table. When the last late holder opens, the value and the matrices are drawn afresh and written at
the total, and each later reader on this view gets them, as in the classical host. A total keeps the first matrices that are written at it.

`points` holds `f` and `g` point by point, and a call for a commitment makes two calls in sequence. `bundles` holds both functions of one holder and step in one cell. It makes one
call, whose answer is as large as the two functions, so it serves bounds and says nothing on cost. The two give one distribution (`Bundled`). `Statement/AllOracles` joins this file to the
engine and to forgery, and `Statement/TossLimits` adds counts for steps, quantum callers, the void region and further figures.

**Terms**, for `n` steps and `t = 2 (N + 1) (n + 2)` calls by honest parties: three hidden sets (secrets of commitments, totals under tosses, totals as seeds), a second opening of an
honest fingerprint, the step to pads by fingerprints, and two equal totals. The bound goes from the real host to the ideal one.
* At the caps of `TossSizes` the step to pads leads the plain term, with `π² (2 q + h + t)³/(3 · 2⁵¹²)`. With few queries and many classical calls the second opening leads. The term for pads
  does not fall with the depth: its root is `2^-61.6` at the caps, where a rule for small range with depth would give about `2^-91.6`, by estimate.
* The term for seeds counts all steps and leads the root, with `2⁻¹²²` against `2⁻¹⁵⁹`. At `d = q = 2¹²⁸` the root term is about `2⁻⁹⁰`.
* The bound is void from `2 q + h = 2¹⁷¹` on, at each depth. So the classical cap of `2¹⁸⁰` calls of `G` stands only for a classical caller, at `Gains.counted`.

**Limits.** Late holders are fixed, so corruption is static. Steps are classical, names of sessions enter `G` whole, and `G` is apart from all other oracles. Once the caller holds the rest of a game, `q`
and `h` count its calls of all oracles. In Glaze the first honest party starts no session that deals, so by reading no seeded step is settled, and neither its own expansion of the matrices under a hash of the public key nor the toss of its pools is treated here.

**Costs.** Calls are counted, and work is not. A point for a toss returns a whole toss, of about `2³³` entries in the engine, and a point for a seed returns 128 matrices. Written values are read at no count. They
come to some `2⁹⁶` bytes in `2⁶⁴` runs, and one scan for each of `2⁹⁶` slots moves about `2¹⁹²` bytes, so a solver needs cheap memory that is read in superposition. The private oracles have
infinite domains, and a quantum PRF for them is not priced. -/
noncomputable section
namespace Glaze.Game.Quantum.Tossing
open Common Common.Hop Classical Function Finset
open MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Tosses
variable {P : Plan} {Z : Type} {V : Z → Type}

/-! ## The host, as code on oracles -/
/-- Where the host reads what is not written: a commitment, the pad for a fingerprint, a toss and the matrices of a seed. -/
structure Source (P : Plan) {Z : Type} (V : Z → Type) where
  (com : P.S × P.Id → P.Rnd → Prog Z V (P.Fp × P.W)) (pad : P.S × P.Id → P.Fp → Prog Z V P.W)
  (toss : P.S → P.M → Prog Z V P.V) (crs : P.M → Prog Z V P.U)
variable (σ : Source P V)
/-- The answer of `G`. The tables of the state hold the written values alone. -/
def answer (z : State P) : (x : Hash P) → Prog Z V x.Ans
  | .commit s j r => (z.com (s, j, r)).elim (σ.com (s, j) r) pure
  | .toss s m => (z.toss (s, m)).elim (σ.toss s m) pure
  | .crs m => (z.crs m).elim (σ.crs m) pure
/-- The real commitment to a uniform piece. -/
def vow (s : P.S) (j : P.Id) (z : State P) : Prog Z V ((P.Fp × P.W) × State P) := do
  let x ← sample (Common.unif P.M); let r ← sample (Common.unif P.Rnd); let y ← answer σ z (.commit s j r)
  let c := (y.1, y.2 + P.enc x); pure (c, { z with vowed := update z.vowed (s, j) (some (c, some r)) })
/-- Tests the openings of the parties in the list, and adds their pieces to `m`. -/
def total (z : State P) (s : P.S) (k : P.κ) (r : P.Id → P.Rnd) : List P.Id → P.M → Prog Z V (Option P.M)
  | [], m => pure (some m)
  | j :: l, m => do
    let y ← answer σ z (.commit s j (r j)); let c := P.list s k j
    if y.1 = c.1 then total z s k r l (m + P.enc.symm (c.2 - y.2)) else pure none
/-- The value at the total, and the matrices at a seeded step. -/
def expand (z : State P) (s : P.S) (m : P.M) : Prog Z V (P.V × P.U) := do
  let v ← answer σ z (.toss s m)
  if P.seeded s then (v, ·) <$> answer σ z (.crs m) else pure (v, default)
/-- The piece behind the listed commitment of `j`, under the written pad or the pad of its fingerprint. -/
def piece (z : State P) (s : P.S) (k : P.κ) (j : P.Id) : Prog Z V P.M := let c := P.list s k j
  (fun pad => P.enc.symm (c.2 - pad)) <$> (((z.vowed (s, j)).bind (·.2)).bind fun r => z.com (s, j, r)).elim (σ.pad (s, j) c.1) fun y => pure y.2
def pieces (z : State P) (s : P.S) (k : P.κ) : List P.Id → Prog Z V P.M
  | [] => pure 0
  | j :: l => do let a ← piece σ z s k j; (a + ·) <$> pieces z s k l
/-- All late holders have opened on the view `k`, which lists their commitments. -/
def Settles (z : State P) (s : P.S) (k : P.κ) : Prop :=
  ∀ i ∈ P.late s, z.opened (s, i) = some k ∧ (z.vowed (s, i)).map (·.1) = some (P.list s k i)
/-- The state after `j` has opened `c` on the view `k` with the secret `r` and the pad. -/
def shown (z : State P) (s : P.S) (j : P.Id) (k : P.κ) (c : P.Fp × P.W) (r : P.Rnd) (pad : P.W) : State P :=
  { z with com := update z.com (s, j, r) (some (c.1, pad)), vowed := update z.vowed (s, j) (some (c, some r)), opened := update z.opened (s, j) (some k) }
/-- The opening of the late commitment `c`. If it is the last one, `v` and `u` are written at the total. -/
def opening (s : P.S) (j : P.Id) (k : P.κ) (c : P.Fp × P.W) (v : P.V) (u : P.U) (z : State P) : Prog Z V (P.Rnd × State P) := do
  let r ← sample (Common.unif P.Rnd); let pad ← sample (Common.unif P.W); let z := shown z s j k c r pad
  if Settles z s k then
    let m ← pieces σ z s k ((P.who s).sort (· ≤ ·))
    pure (r, { z with toss := update z.toss (s, m) (some v), crs := if P.seeded s ∧ z.crs m = none then update z.crs m (some u) else z.crs
                      done := update z.done s (some (k, v, if P.seeded s then u else default)) })
  else pure (r, z)
/-- The host of `MoulinUnaided/Statement/Tosses` on a source. `piece` stands for `extract`, and a total keeps its first matrices where that host keeps the last. -/
def host (real : Bool) : (x : Call P) → State P → Prog Z V (x.Ans × State P)
  | .G x, z => (·, z) <$> answer σ z x
  | .commit s j, z => match z.vowed (s, j) with
    | some c => pure (c.1, z)
    | none => if real ∨ j ∉ P.late s then vow σ s j z else
      (fun c => (c, { z with vowed := update z.vowed (s, j) (some (c, none)) })) <$> sample (Common.unif _)
  | .reveal s j k, z => match z.vowed (s, j) with
    | some (_, some r) => pure (r, z)
    | some (c, none) => do let v ← sample P.μ; let u ← sample P.ν; opening σ s j k c v u z
    | none => pure (default, z)
  | .read s k r, z => (·, z) <$> do
    match ← total σ z s k r ((P.who s).sort (· ≤ ·)) 0, z.done s with
    | none, _ => pure none
    | some m, some (k', v) => if k' = k then pure (some v) else some <$> expand σ z s m
    | some m, none => some <$> expand σ z s m

/-! ## The sources -/
variable (P)
/-- The distribution of `G`, and `G` as a source. The real host reads no pad by a fingerprint. -/
def hashLaw : (x : Hash P) → PMF x.Ans | .commit .. => Common.unif _ | .toss .. => P.μ | .crs _ => P.ν
def direct : Source P (Hash.Ans P) := let G (x : Hash P) := call (R := Hash.Ans P) x
  ⟨fun a r => G (.commit a.1 a.2 r), fun _ _ => pure 0, fun s m => G (.toss s m), fun m => G (.crs m)⟩
/-- The private oracles, point by point. -/
inductive Point | print (a : P.S × P.Id) (r : P.Rnd) | pad (a : P.S × P.Id) (fp : P.Fp) | toss (s : P.S) (m : P.M) | crs (m : P.M)
abbrev Point.Ans : Point P → Type | .print .. => P.Fp | .pad .. => P.W | .toss .. => P.V | .crs _ => P.U
def Point.law : (x : Point P) → PMF x.Ans | .print .. => Common.unif _ | .pad .. => Common.unif _ | .toss .. => P.μ | .crs _ => P.ν
def points : Source P (Point.Ans P) := let O (x : Point P) := call (R := Point.Ans P) x
  ⟨fun a r => do let fp ← O (.print a r); (fp, ·) <$> O (.pad a fp), fun a fp => O (.pad a fp), fun s m => O (.toss s m), fun m => O (.crs m)⟩
/-- The same oracles, with fingerprints and pads of one holder and step in one cell. -/
inductive Bundle | site (a : P.S × P.Id) | toss (s : P.S) (m : P.M) | crs (m : P.M)
abbrev Bundle.Ans : Bundle P → Type | .site _ => (P.Rnd → P.Fp) × (P.Fp → P.W) | .toss .. => P.V | .crs _ => P.U
def Bundle.law : (x : Bundle P) → PMF x.Ans | .site _ => Common.unif _ | .toss .. => P.μ | .crs _ => P.ν
def bundles : Source P (Bundle.Ans P) := let O (x : Bundle P) := call (R := Bundle.Ans P) x
  ⟨fun a r => (fun y => (y.1 r, y.2 (y.1 r))) <$> O (.site a), fun a fp => (·.2 fp) <$> O (.site a), fun s m => O (.toss s m), fun m => O (.crs m)⟩
/-- The games, in which the caller gives the verdict. -/
def realGame : Game Unit (Call.Ans P) Bool := Hop.box (hashLaw P) (.init P) (host (direct P) true) fun _ => True
def idealGame : Game Unit (Call.Ans P) Bool := Hop.box (Point.law P) (.init P) (host (points P) false) fun _ => True
def bundledGame : Game Unit (Call.Ans P) Bool := Hop.box (Bundle.law P) (.init P) (host (bundles P) false) fun _ => True
variable {P}
def isG : Call P → Bool := (· matches .G _)

/-! ## Claims -/
/-- The two terms in root form, for gains `v`, `n` steps of `N` holders at most, `a` secrets and `c` totals. The second also reads the number `b` of fingerprints. -/
def tossRoot (v : Gains) (N n a c : ℕ) : ℝ := let t := 2 * (N + 1) * (n + 2)
  v.hideX 1 t (1 / a) + v.hideX 1 t (1 / c) + v.hideX 1 t (n / c)
def tossPlain (v : Gains) (N n a b c : ℕ) : ℝ := let t := 2 * (N + 1) * (n + 2)
  v.hideE 1 t (1 / a) + v.collide 1 t (1 / b) + v.factor 1 t b + v.hideE 1 t (1 / c) + v.hideE 1 t (n / c) + n ^ 2 / (2 * c)
/-- **The real game is the real host of the classical statement**, with `G` as an oracle in place of a table. -/
def Moved : Prop := ∀ (P : Plan) (B : Caller (Call.Ans P)),
  (realGame P).chance B = (wins (Tosses.host true) (.init P) ((· = true) <$> B ())).toReal
/-- **A call of `G` draws nothing and keeps the state.** It makes one call, or two on `points`. -/
def Steady : Prop := ∀ (P : Plan) real, Law.Pointwise isG (fun _ => true) 1 (host (direct P) real) ∧
  Law.Pointwise isG (fun _ => true) 2 (host (points P) real) ∧ Law.Pointwise isG (fun _ => true) 1 (host (bundles P) real)
/-- **Points and bundles give one distribution.** -/
def Bundled : Prop := ∀ (P : Plan) (B : Caller (Call.Ans P)), (idealGame P).chance B = (bundledGame P).chance B
/-- **Tosses and seeds**, for each caller with gains `v` on its calls of `G` and at most `n` steps. -/
def Nearby : Prop := ∀ (P : Plan) [Countable P.V] [Countable P.U] (B : Caller (Call.Ans P)) (v : Gains) (n : ℕ), Signed v → v.Bounds isG B → Sends isG B n →
  Near ((realGame P).chance B) ((idealGame P).chance B) (tossRoot v P.N n (Fintype.card P.Rnd) (Fintype.card P.M))
    (tossPlain v P.N n (Fintype.card P.Rnd) (Fintype.card P.Fp) (Fintype.card P.M))
/-- **The terms in numbers**, for strings of 512 bits, 128 holders, `2⁷⁴` steps, `2¹²⁸` queries in `2⁶⁴` layers and `2⁹⁶` classical calls. -/
def TossSizes : Prop := ∀ q ≤ 2 ^ 128, ∀ d ≤ 2 ^ 64, ∀ h ≤ 2 ^ 96, ∀ n ≤ 2 ^ 74, let v := Gains.quantum q d h
  tossRoot v 128 n (2 ^ 512) (2 ^ 512) ≤ 1 / 2 ^ 121 ∧ tossPlain v 128 n (2 ^ 512) (2 ^ 512) (2 ^ 512) ≤ 1 / 2 ^ 123

end Glaze.Game.Quantum.Tossing
