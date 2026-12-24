import Gyre.Async.Statement.Circuit.Keygen
import Gyre.Async.Statement.Game.Fallback
import Gyre.Async.Statement.Game.Ideal
import Gyre.Async.Statement.Game.Signing
import Gyre.Async.Statement.Plan.Counts
import Gyre.Async.Statement.Plan.Proofs
import Gyre.Async.Statement.Sumcheck.Error
/-! # The game from key generation on: circuits and probabilities

This module defines the game that starts with no output (`State.init`). Honest processes take the steps of the game of
Gyre.Async.Statement.Model.Step with all flags off. They do so in sessions of all three kinds: key generation,
resharing from a blank output or from an output with a key, and signing. The protocol itself therefore makes each key,
share, commitment, encrypted share and output, on committees that processes approve. In each session a member may fall
back at any time (rule K9), deal dealings 2 and 3, and run box M. Hashes, honest draws, offsets and calls are those of
Gyre.Async.Statement.Game.Calls and Gyre.Async.Statement.Game.Fallback, whose headers map the digests of the
specification to the game. The hash and ExpandA of FIPS 204 are fixed functions `H` and `Ex`. The hash of the
specification stays a random oracle.

What stays ideal, beyond those headers: the pads of rule S1 are uniform draws that no call reaches. Calls at an honest
storage seed therefore stay a separate term, within q_H 2^-256.

What differs, beyond those headers:
- All values lie in one field L that holds the fields of both degrees. Each hash answer and honest draw lies in its
session's field (`inField`). A corrupt party may send any value of L.
- A process approves only committees whose eps lies within the setup's bound. The bound 2^38 q^4 serves all committees
of the specification.
- Encryption adds the pad in F_q place by place, where rule S1 adds bits. A process's life stands for its fresh bytes.
- No call reaches a corrupt party's pads.
- ω opens in a step of its own, on the same FIX as the commitments. The value t may leave before the commitments are
taken.
- Streams, pads and encrypted shares fill all 1,280 places of a blank output's third chunk, where bytes A4 use 268. No
form reads the extra places.
- The adversary gets the hash on ω as a whole function.
- Step 6 also shows mu.
- The game keeps N_T, N_G and N_C by refusing actions. N_C counts only commitments of kept positions.

Left out: bounds on N_G, several deployments, box L, erasure, time, progress, strong unforgeability, SampleInBall past
256 bytes, running time and quantum adversaries. -/
open Common Common.Coin
noncomputable section
namespace Gyre.Async.Game
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Classical
variable {L : Type} [Field L] [Algebra Fq L] (p : Setup L) (u : Public) (H : Bytes → Common.Out)
abbrev Sd (L : Type) := Sid ℕ (V L)
/-- The counts of bytes A7 to A9. A signing session takes its number of steps and its lengths from `p.sizes`. Other
sessions take them from `Plan.mldsa p.B`. The fields `e` and `perAttempt` come from `p.sizes`. -/
def Setup.counts : Plan.Sizes ℕ (V L) := { (Plan.mldsa p.B : Plan.Sizes ℕ (V L)) with
  e := p.sizes.e, perAttempt := p.sizes.perAttempt
  nsteps := fun s => if s.hd.kind = .sign then p.sizes.nsteps s else (Plan.mldsa p.B).nsteps s
  len := fun s => if s.hd.kind = .sign then p.sizes.len s else (Plan.mldsa p.B).len s }
/-- The ways of `p.ways` with the slope of the bit test of the specification. The bit is (1 + a/s)/2, where s is the root
of a^2, so the slope is 1/(2s). -/
def Setup.roots : Plan.Ways Fq (V L) := { p.ways with slope := fun w => (2 * root (p.sc (w 0)))⁻¹ }
/-- Places `n` scalar forms in the first `n` places of one value. -/
def Setup.spread {n : ℕ} (v : Fin n → Sv) : Form Fq (V L) Wire :=
  ⟨∑ i : Fin n, (p.sc ∘ₗ .proj 0).smulRight (p.ways.unit i) ∘ₗ (p.lift (v i)).lin, vec fun i => (v i).2⟩
/-- Lifts a scalar form on the chunks of an output (the `key` wires) to a form whose value stands in all places. -/
def Setup.onChunks (φ : Sv) : Form Fq (V L) ℕ := ⟨(p.lift φ).lin ∘ₗ .pi fun w => match w with
  | .key c => .proj c | _ => 0, (p.lift φ).cst⟩
/-- Value `y` of an output's s1, s2 and ω, laid out as in bytes A4. The value sits in chunk `y / 1280` at place `y %
1280`. -/
def value (y : ℕ) : Sv := Sc.coord (.key (y / 1280)) (.ofNat _ (y % 1280))
/-- The ω that the values `xs` of step `rho` give. It takes the scalars of `xs` in order and fills any missing ones with
zero. -/
def Setup.omegaOf (xs : List (V L)) : Omega := fun i => (p.scalars xs).getD i 0
/-- The key of the session's output. The function reads rho from the first part of the session's key. It computes A by
ExpandA (`u.2.2`) on rho and reads t from the second part. -/
def Setup.keyAt (s : Sd L) : Key := let y := s.key.getD 0; let rho : Rho := fun i => .ofNat _ (p.sc (nth y.1 i)).val
  ⟨rho, u.2.2 rho, fun i => p.sc (nth y.2 i)⟩
variable (s : Sd L) (η : Shape) (vals : List (Step × List (V L)))
/-- Trit slot `i` of key generation. Key generation owns 5,640 trit slots (bytes A9). Each slot has its a at own value 2i
and the l of a^2 at own value 2i + 1. This function gives the a. -/
def slotA (i : Fin 5640) : Sv := own η 0 (2 * i)
/-- The square a^2 of trit slot `i`: the value that step 1 gives for slot `i`, plus l at own value 2i + 1. -/
def Setup.slotSq (i : Fin 5640) : Sv := (p.scalars (valsAt vals (.pre 0))).getD i 0 • (1 : Sv) + own η 0 (2 * i + 1)
/-- Gives s1 and s2 from the trits, or `none` if the spare trits run out. -/
def Setup.trits : Option (Vec 5 Sv × Vec 6 Sv) :=
  keyOf (slotA η) (p.slotSq η vals) fun i => (p.scalars (valsAt vals (.pre 1))).getD i 0
/-- The Multiply steps of bytes A9 outside signing.
- Resharing: step 1 multiplies (a, a) for each bit.
- Key generation, step 1: multiplies (a, a) less l for each trit slot, then (a, a) for each bit.
- Key generation, later step: multiplies (a, a^2) for each slot, with l = 0. -/
def Setup.products (k : ℕ) : List (Sv × Sv × Sv) :=
  let bits := (List.range (p.counts.nbits s)).map fun i =>
    let a := own η 0 (p.counts.start1 s 0 η.proved .bits + i); (a, a, 0)
  if s.hd.kind ≠ .keygen then bits
  else if k = 0 then List.ofFn (fun i => (slotA η i, slotA η i, own η 0 (2 * i + 1))) ++ bits
  else List.ofFn fun i => (slotA η i, p.slotSq η vals i, 0)
/-- The base circuit. A signing session runs the signing circuit `p.base` on the key of its output. Key generation and
resharing sessions run Multiply steps with the products of `products`. In key generation, the secret holds s1, s2 and
12 further own values. ω lies at values 2816 to 2827, and t is A s1 + s2. `Plan.circ` handles the rows of the
specification on a non-residue and on no cube. It also tests the spare bits (`mayRun`) or leaves them out, since true
values pass them. -/
def Setup.whole : Circ Fq (V L) ℕ :=
  let sg (s : Sd L) := p.base H (p.keyAt u s); let pre (s : Sd L) := (List.range (p.counts.nsteps s)).map Step.pre
  { p.base H ⟨0, 0, 0⟩ with
    npre := fun s η => if s.hd.kind = .sign then (sg s).npre s η else p.counts.nsteps s
    mode := fun s η k => if s.hd.kind = .sign then (sg s).mode s η k else .mul
    reads := fun s η st => if s.hd.kind = .sign then (sg s).reads s η st else match st with
      | .pre k => if k < p.counts.nsteps s then (List.range k).map .pre else []
      | .give | .coms => pre s | .rho => if s.fromBlank then pre s else []
      | .pub => if s.fromBlank then pre s ++ [.rho] else [] | _ => []
    forms := fun s => (sg s).forms s, live := fun s => (sg s).live s, voids := fun s => (sg s).voids s
    accepts := fun s => (sg s).accepts s, result := fun s => (sg s).result s
    prods := fun s η vals k => if s.hd.kind = .sign then (sg s).prods s η vals k else
      (p.products s η vals k).map fun y => (p.lift y.1, p.lift y.2.1, p.lift y.2.2)
    runs := fun s η vals st => if s.hd.kind = .sign then (sg s).runs s η vals st else
      st matches .pre _ || s.hd.kind ≠ .keygen || (p.trits η vals).isSome
    secret := fun _ η vals c => (p.trits η vals).elim ⟨0, 0⟩ fun y => p.spread fun i : Fin 1280 =>
      (List.ofFn y.1 ++ List.ofFn y.2 ++ (List.range 12).map fun g => own η 0 (11280 + g)).getD (1280 * c + i) 0
    omega := (List.range 12).map fun g => p.onChunks (value (2816 + g))
    tee := fun xs => List.ofFn fun i => p.onChunks
      (((u.key (p.omegaOf xs) 0).A.app (fun c => value c) + fun c : Fin (6 * 256) => value (1280 + c)) i)
    key := fun xs ts => (vec fun i => ((u.2.1 (p.omegaOf xs) i).val : Fq), vec fun i : Fin 1536 => (p.scalars ts).getD i 0) }
/-- The full circuit: `Plan.circ` applied to the counts, the ways `roots` and the base circuit. -/
def Setup.circuit : Circ Fq (V L) ℕ := Plan.circ p.counts p.roots (p.whole u H)
/-- The name of a pad of rule S1. It consists of a party, a session, the target position, the fresh bytes, the chunk, and
a flag that selects the share (`false`) or its opening (`true`). -/
abbrev PadName (L : Type) := ℕ × Sd L × ℕ × ℕ × ℕ × Bool
variable (τ : Place (V L) → V L) (υ : MulCall (V L) → V L) (ς : SaltName (V L) → ℕ) (π : PadName L → V L)
/-- The game's parameters for a given circuit and given streams. They build on `bare`, with the pads `π`, the deal tags,
the weights, and box P built by `Plan.boxP` on the counts. A proof whose list of masked values has the wrong length
gets the constant form `never` in place of its forms. `never` is 1 in equation 2 and 0 elsewhere. -/
def Setup.params (circ : Circ Fq (V L) ℕ) (strm : Sd L → ℕ → ℕ → ℕ → V L → Use → V L) : Ctx Fq (V L) ℕ :=
  let ask s ds st j n hs ts v := υ ⟨s, ds, st, j, n, ⟨none, p.veiled s j hs, ts, v⟩⟩
  let c : Ctx Fq (V L) ℕ := { p.bare τ u.1 circ 0 strm with
    pad := fun q s j r k => (p.draw (π (q, s, j, r, k, false)) (.point (.share k)), p.draw (π (q, s, j, r, k, true)) (.point (.opn k)))
    dealTag := p.tag
    weight := fun s ds st j hs v => let θ b := diag (nth (ask s ds st j 0 hs [] []) b); θ 27 * Whole.bitProd 27 θ v }
  let B : Whole.BoxP (V L) ℕ := Plan.boxP p.counts
    { dealRounds := rounds, rounds := 0, mask := fun _ _ _ _ _ _ => .key 0
      dealTheta := fun s i prev N ro b => diag (nth (τ (.deal s i 0 ⟨prev, N, ro.take s.n, [], []⟩)) b)
      dealCalls := fun s i prev N ro => chain fun last v => τ (.deal s i (if last then 2 else 1) ⟨prev, N, ro, v, []⟩)
      chkCalls := fun s _ _ st j dg ts => chain fun last v => τ (.check s st j last ⟨dg, [], ts, v⟩)
      mulTheta := fun s _ pub st j hs ts b => diag (nth (ask s pub.deals st j 1 hs ts []) b)
      mulCalls := fun s _ pub st j hs ts => chain fun last v => ask s pub.deals st j (if last then 3 else 2) hs ts v }
  let c' := c.withBoxPOn B (Luck.Deal.coordClaims c (Luck.Deal.inAll Fq L))
  let never (e : ℕ) {ι : Type} : Form Fq (V L) ι := ⟨0, if e = 2 then 1 else 0⟩
  { c' with
    forms := fun s i prev N ro ms e => if ms.length = masks s prev - 2 then c'.forms s i prev N ro ms e
      else never e
    chkForms := fun s η pub st j pf e => if pf.masked.length = 2 * B.rounds s [η] st 1 + 2 then
      c'.chkForms s η pub st j pf e else never e
    mulForms := fun s ys pub st j pf e => if pf.masked.length = 2 * B.rounds s ys st 2 + 2 then
      c'.mulForms s ys pub st j pf e else never e }
/-- The game's parameters on the full circuit. A stream for which `pair` holds, between honest positions, reads the hash
at the key plus the offset `τ (.offset ..)`. Any other stream reads the hash at the key itself. -/
def Setup.game : Ctx Fq (V L) ℕ := p.params u τ υ π (p.circuit u H) fun s b i l key v =>
  τ (.stream s b i l (if p.pair s i l then key + diag (τ (.offset s b i l) 0) else key) v)
/-- The state as `blank₂` shows it to the adversary. It leaves out the contents of give messages to honest parties and
what honest processes keep and decode of give messages. -/
def Setup.hide (σ : State ℕ (V L)) : State ℕ (V L) :=
  { p.blank₂ σ with
    procs := (p.blank₂ σ).procs.map fun x => { x with mem := x.mem.map fun
      | .given q s _ => .given q s [] | .decoded s _ => .decoded s [] | y => y }
    net := (p.blank₂ σ).net.map fun y => match y.x.2 with
      | .give s j _ => if p.cor y.x.1 then y else { y with x := (y.x.1, .give s j []) } | _ => y }
/-- The action of the game of Gyre.Async.Statement.Model.Step that the adversary's action names, or `none` if the game
refuses it. The game refuses a committee whose eps exceeds the setup's bound `p.eps`. Other approvals and the output
acts pass unchanged. `resolve₂` names the remaining actions, which read no output. -/
def Setup.resolve (σ : State ℕ (V L)) : Act ℕ (V L) → Option (Act ℕ (V L))
  | .approve pid (.committee r) => if Luck.epsNum r.n r.f r.t * q ^ (16 - degree r) ≤ p.eps then
      some (.approve pid (.committee r)) else none
  | .approve pid y => some (.approve pid y)
  | .loc pid (.out b) => some (.loc pid (.out b))
  | a => p.resolve₂ τ ς ⟨⟨⟨0, .sign, .empty, 0, 0, []⟩, []⟩, .empty, none, [], []⟩ σ a
/-- The steps that an honest point has left, each with what it read. -/
def used (σ : State ℕ (V L)) : List (Sd L × Step × Pub ℕ (V L)) :=
  σ.procs.flatMap (·.mem.filterMap fun | .used s st _ pub => some (s, st, pub) | _ => none)
/-- The chunks of the kept positions of the target. A kept position has an acknowledgement in FIX and an honest party. -/
def Setup.kept (pub : Pub ℕ (V L)) : List (ℕ × ℕ) :=
  (s.positions'.filter fun j => ((pub.acks.getD []).lookup j).isSome ∧ (s.party' j).any (!p.cor ·)) ×ˢ List.range s.chunks'
/-- The caps of the specification. At most `N` attempts reach step 6, at most `NG` blank outputs open ω, and at most `NC`
commitments to chunks of kept positions are taken. -/
def Setup.Capped (σ : State ℕ (V L)) : Prop :=
  ((used σ).filterMap fun | (s, .w r, _) => some (s, r) | _ => none).dedup.length ≤ p.N ∧
    ((used σ).filterMap fun | (s, .rho, _) => s.out | _ => none).dedup.length ≤ p.NG ∧
    ((used σ).flatMap fun | (s, .coms, pub) => (p.kept s pub).map (s, ·) | _ => []).dedup.length ≤ p.NC
/-- One move of the game. The game resolves the adversary's action and takes the step. It keeps the new state only if the
state stays within the caps. -/
def Setup.move (step : Act ℕ (V L) → State ℕ (V L) → Option (State ℕ (V L))) (a : Act ℕ (V L)) (σ : State ℕ (V L)) :
    Option (State ℕ (V L)) := ((p.resolve τ ς σ a).bind (step · σ)).filter fun σ' => p.Capped σ'
/-- The answer to a call, as in Gyre.Async.Statement.Game.Fallback except for the view and the allowed actions.
- Calls to the key and offset hashes answer 0.
- An action answers the hidden new state and its public part, or `none` if the game refuses the action.
- A salt call answers the vector only when `pair` holds and the guess is right. -/
def Setup.reply (step : Act ℕ (V L) → State ℕ (V L) → Option (State ℕ (V L))) :
    (x : Call₂ (V L)) → State ℕ (V L) → x.Reply × State ℕ (V L)
  | .old (.hash (.key ..)), σ | .old (.hash (.offset ..)), σ => (0, σ)
  | .old (.hash x), σ => (τ x, σ)
  | .old (.guess s b i l h x), σ => (decide (p.Right τ s b i l h x), σ)
  | .old (.fips x), σ => (H x, σ)
  | .old (.act a), σ => let σ' := p.move τ ς step a σ; (σ'.map fun σ' => (p.hide σ', p.bared τ σ'), σ'.getD σ)
  | .mul x, σ => (υ x, σ)
  | .salt x v, σ => (if p.pair x.1 x.2.2.1 x.2.2.2 ∧ v = ς x then some (vectorAt σ x) else none, σ)
/-- An adversary. It takes the public values and runs a program of calls that ends in a forgery. -/
abbrev Adv (L : Type) [Field L] := Public → Coin.Prog (Call₂ (V L)) Call₂.Reply Forgery
/-- The keys of a run. A key is a pair (rho, t) whose t an honest point leaves in a resharing from a blank output. The
function reads t from the points that the counted headers bind. Each key comes with the encoded held MSGs of the
sessions on outputs with that key. -/
def Setup.keysIn (c : Ctx Fq (V L) ℕ) (σ : State ℕ (V L)) : List (Key × List Bytes) := (used σ).filterMap fun
  | (s, .pub, pub) =>
    let k := u.key (p.omegaOf (valsAt pub.vals .rho)) fun i => (p.scalars (c.stepVals .none s pub .pub (c.truePt s 0))).getD i 0
    some (k, σ.procs.flatMap (·.mem.filterMap fun
      | .held (.msg s' _ m) => if (p.keyAt u s').rho = k.rho ∧ (p.keyAt u s').t = k.t then some (p.enc m) else none
      | _ => none))
  | _ => none
/-- Finite sets of inputs of the hash, of calls of the chains of rule M2, of names of bytes, and of pad names. -/
abbrev Inputs (L : Type) := Base.Inputs L × Finset (PadName L)
/-- The game. The commitment key and the map from ω to rho are uniform, and ExpandA is `Ex`. The tables are drawn
uniformly on the inputs `S`, with each answer in its session's field. The adversary plays from `State.init`, and
`last` reads the end of the run. -/
def Setup.run [Fintype L] (Ex : Rho → Arith.Mat) (S : Inputs L) (𝒜 : Adv L)
    (last : Public → Ctx Fq (V L) ℕ → State ℕ (V L) → Forgery → Coin.P Bool) : Coin.P Bool := do
  let u : Public := (← Coin.unif Com, ← Coin.unif (Omega → Rho), Ex)
  let τ := inField sidOf (table S.1.1 (← Coin.unif (S.1.1 → V L)))
  let υ := inField (·.s) (table S.1.2.1 (← Coin.unif (S.1.2.1 → V L)))
  let ς := bytes S.1.2.2 (← Coin.unif (S.1.2.2 → Fin (2 ^ 256))); let π := table S.2 (← Coin.unif (S.2 → V L))
  let c := p.game u H τ υ π
  let (f, σ) ← (𝒜 u).serve (fun x σ => pure (p.reply H τ υ ς (c.step .none) x σ)) .init
  last u c σ f
/-- The real game with a test. It runs the protocol with hash `H` and expansion `Ex` on inputs `S` against the adversary
`𝒜`. At the end it applies `test` to oracle access to `H`, to the keys with their held messages (`keysIn`), and to the
adversary's output. -/
def Setup.real [Fintype L] (Ex : Rho → Arith.Mat) (S : Inputs L) (𝒜 : Adv L) (test : Test) : Coin.P Bool :=
  p.run H Ex S 𝒜 fun u c σ f => test (fun x => pure (H x)) (p.keysIn u c σ) f
end Gyre.Async.Game
