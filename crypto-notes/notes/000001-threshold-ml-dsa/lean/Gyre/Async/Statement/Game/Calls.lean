import Gyre.Async.Statement.Game.Values
import Gyre.Async.Statement.Sumcheck.Coordinates
/-! # Hashes, honest draws, views and calls

This module holds the parts of the game with chances that all sessions share: the inputs of the protocol's hash and
the names of honest draws, the parameters that read these tables, what the view hides, and the adversary's calls.
`Statement/Game/Run` puts them together.

An honest dealer's key toward an honest position is the shown key plus a hidden uniform offset times `lag`;
`Statement/Game/Digests` removes this device. A dealer proves 10,752 claims a chunk, where the specification has
5,120. A call of a stream gives one value. Columns hold whole masks, shares and openings (`colWeight`). A corrupt
party may send values of other lengths. -/
open Common
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical

/-- An input of the specification's hash H whose answer the game reads as values (bytes A3), or an honest draw. A call of
a chain hashes the call before it (rule R10), so its input holds all that the chain has read. -/
inductive Place (A : Type)
  /-- The input of a stream of rule D2. -/
  | stream (s : Sid ℕ A) (b i l : ℕ) (key : A) (u : Use)
  /-- A call of the chain of rule D5. The value `n = 0` marks call 0, `n = 3` marks call 1, `n = 1` marks a round's call,
  and `n = 2` marks the last call. -/
  | deal (s : Sid ℕ A) (i n : ℕ) (H : Header ℕ A)
  /-- The call of rule K4 on a digest. -/
  | kings (dg : Digest ℕ A)
  /-- A round's call, or the last call, of the chain of rule K6. -/
  | check (s : Sid ℕ A) (st : Step) (j : ℕ) (last : Bool) (pf : Proof ℕ A)
  /-- The draw of the shown key k_l of dealing `b` by the dealer at position `i`. The dealer makes this key once (rule
  R5). The adversary cannot call this input. -/
  | key (s : Sid ℕ A) (b i l : ℕ)
  /-- The hidden part of the key k_l of dealing `b` by the dealer at position `i`. The adversary cannot call this input. -/
  | offset (s : Sid ℕ A) (b i l : ℕ)
/-- The answers `τ` on a finite set `S` of inputs, with 0 outside `S`. The claims take all sets `S` that are large enough. -/
def table {X Y : Type} [Zero Y] (S : Finset X) (τ : S → Y) (x : X) : Y := if h : x ∈ S then τ ⟨x, h⟩ else 0
variable {L : Type} [Field L] [Algebra Fq L] (p : Setup L) (τ : Place (V L) → V L)
/-- The value `a` of K placed in all places. -/
def diag (a : L) : V L := algebraMap L _ a
/-- What a stream gives from the answer `o`. It gives a value of F_q for a row or a part, a value of K for a mask, 1,280
values of F_q for a share, and 3,584 values of F_q for an opening (rules D2, D3 and K2). -/
def Setup.draw (o : V L) : Use → V L
  | .point (.mask _) => diag (o 0)
  | .point (.share _) => vec fun c : Fin 1280 => p.sc (nth o c)
  | .point (.opn _) => vec fun c => p.sc (o c)
  | _ => algebraMap Fq _ (p.sc (o 0))
/-- Rule D2: the shown keys k_1 to k_n of the dealer at position `i` in dealing `b`. Each key is a uniform polynomial of
degree f over K, given by its values at 0 to f. -/
def keys (s : Sid ℕ (V L)) (b i : ℕ) : List (List (V L)) :=
  s.positions.map fun l => (List.range (s.f + 1)).map fun x => diag (nth (τ (.key s b i l)) x)
/-- The positions `i` and `l` of the session are honest. -/
def Setup.pair (s : Sid ℕ (V L)) (i l : ℕ) : Prop := ∀ j ∈ [i, l], (s.party j).any (!p.cor ·) = true
/-- The value at `j` of the polynomial of degree f that is 1 at 0 and 0 at the corrupt positions and at numbers above n. -/
def Setup.lag (s : Sid ℕ (V L)) (j : ℕ) : Fq :=
  let C := s.positions.filter fun h => (s.party h).any p.cor
  Hiding.lag nodes (C ++ List.range' (s.n + 1) (s.f - C.length)) j
/-- Rules P1 and P2: r_k is the first draw of its call, and ζ is the first challenge of its call other than 1, or 0 if
there is none. -/
def chain (x : Bool → List (V L) → V L) : Whole.Calls (V L) :=
  ⟨fun v => diag (x false v 0), fun v => diag (((List.ofFn (x true v)).find? (· ≠ 1)).getD 0)⟩
/-- Rule A7: the number c is lg of the number of claims if the dealing has a proof, and 0 otherwise. `coordClaims` has
10,752 claims a chunk, where the specification has 5,120, so c is 1 more than the specification's 13 or 14. -/
def rounds (s : Sid ℕ (V L)) (prev : List Shape) : ℕ := if s.proves prev then Plan.lg (3 * 3584 * s.chunks) else 0
/-- Rule D1: the 2c + 4 masks of a dealer's proof if the dealing has one, and 0 otherwise. -/
def masks (s : Sid ℕ (V L)) (prev : List Shape) : ℕ := if s.proves prev then 2 * rounds s prev + 4 else 0
/-- Rule D5: call 0 gives further challenges, and their product over the ones of `u` weighs column `u`. The first `u0`
columns hold χ, rows and masks, and column `u` has the number `u`. Each later column holds whole shares and openings,
and each of its 3,584 places has a number of its own. The products read 28 bits of a number. Rule A7 states that lg(U)
is below 28 on every plan, and the proof of the error bound shows from the plan's sizes that each number lies below
2^28. -/
def colWeight (θ : ℕ → V L) (u0 u : ℕ) : V L →ₗ[Fq] V L :=
  if u < u0 then .mulLeft Fq (Whole.bitProd 28 θ u) else ∑ c : Fin 3584,
    .mulLeft Fq (Whole.bitProd 28 θ (u0 + (u - u0) * 3584 + c)) ∘ₗ (Luck.Deal.inAll Fq L c).toLinearMap
/-- The parameters, except box P's proofs. `pad` gives the pads that decrypt a position's encrypted share, and `strm`
answers the streams. A line is a sequencer, a kind, an output, a target and a tag. No dealing after the first counts,
since no honest member states on it, so `dealTag` is 0. The weights of rule K4 and of rule D5's coefficients read 28
bits of an index, and these bits are 0 above rule A7's c_K and lg(f + 1). Call 0 gives θ_1 to θ_c from its first 28
draws and the columns' challenges from the next 28. -/
def Setup.bare (B : Com) (circ : Circ Fq (V L) ℕ) (pad : ℕ → V L × V L)
    (strm : Sid ℕ (V L) → ℕ → ℕ → ℕ → V L → Use → V L) : Ctx Fq (V L) ℕ :=
  { I := nodes, cor := p.cor, line := fun s => { s with hd := { s.hd with num := 0, lives := [] } }
    dealTag := fun _ => 0, nmask := masks, pad := fun _ _ j _ _ => pad j
    strm := fun s b i l key u => p.draw (strm s b i l key u) u
    colW := fun s i prev N ro => colWeight (fun b => diag (nth (τ (.deal s i 0 ⟨prev, N, ro, [], []⟩)) (28 + b)))
      (1 + (circ.rows s prev + masks s prev + s.f) / (s.f + 1))
    coefW := fun s i prev N ro => Whole.bitProd 28 fun b => diag (nth (τ (.deal s i 3 ⟨prev, N, ro, [], []⟩)) b)
    b1 := B.part 0 256, b2 := B.part 256 1280, weight := 0, circ := circ
    digestW := fun dg => Whole.bitProd 28 fun b => diag (nth (τ (.kings dg)) b)
    masked := fun _ _ _ _ _ _ => [], forms := fun _ _ _ _ _ _ _ => ⟨0, 0⟩, chkMasked := fun _ _ _ _ _ _ _ _ => []
    chkForms := fun _ _ _ _ _ _ _ => ⟨0, 0⟩, mulForms := fun _ _ _ _ _ _ _ => ⟨0, 0⟩
    mulMasked := fun _ _ _ _ _ _ _ _ => [] }

/-- The state without the shares and points that its processes hold. -/
def blank (σ : State ℕ (V L)) : State ℕ (V L) := { σ with procs := σ.procs.map fun x => { x with mem := x.mem.map fun
  | .joined s j _ => .joined s j [] | .pts s i H _ => .pts s i H [] | y => y } }
/-- The offset of each key between honest positions that a frame to a corrupt party carries. The frame may carry the key
whole, or as a leaf at an honest place or at place 0. -/
def Setup.bared (σ : State ℕ (V L)) : List (V L) := σ.net.flatMap fun y => match y.x.2 with
  | .frame fr => (((match fr.pay with | .deal H .. => [(H.b, fr.src, fr.dst)] | .help i b .. => [(b, i, fr.src)] | _ => []) ++
      (fr.pay.leavesIn.filter fun lf => lf.h = 0 ∨ p.pair fr.sid lf.h lf.h).map fun lf => (lf.b, lf.i, lf.l)).filter fun z =>
        p.cor y.x.1 ∧ p.pair fr.sid z.2.1 z.2.2).map fun z => τ (.offset fr.sid z.1 z.2.1 z.2.2)
  | _ => []
abbrev Seen (L : Type) := State ℕ (V L) × List (V L)
/-- The action of the game of `Ctx.step` that the adversary's action names. A dealer's keys are its own draws (`keys`).
The application approves signing sessions on the output `o` alone. The game refuses dealings other than dealing 1, box
M's vectors (`mulSend`), and every output act except the hold of an output. -/
def resolve (o : Out ℕ (V L)) (σ : State ℕ (V L)) : Act ℕ (V L) → Option (Act ℕ (V L))
  | .approve pid (.task k t o' r r') => if k = .sign ∧ o' = some o then some (.approve pid (.task k t o' r r')) else none
  | .loc pid (.deal (.deal s b _ N)) => if b = 1 then ((σ.running pid).bind (·.joinedAt s)).map fun y =>
      .loc pid (.deal (.deal s b (keys τ s b y.1) N)) else none
  | .loc pid (.out (.holdOut o' r js)) => some (.loc pid (.out (.holdOut o' r js)))
  | .loc _ (.out _) | .loc _ (.arith (.mulSend ..)) => none
  | a => some a
/-- A call of the adversary. -/
inductive Call (A : Type)
  /-- Call the specification's hash H on an input. -/
  | hash (x : Place A)
  /-- Ask whether `x` is k_l(h) of dealing `b` by the dealer at position `i`. -/
  | guess (s : Sid ℕ A) (b i l h : ℕ) (x : A)
  /-- Call the hash of FIPS 204. -/
  | fips (x : Bytes)
  /-- Name an action. -/
  | act (a : Act ℕ A)
/-- The reply to each call: a value, a bit, an output of the circuit, or what the adversary sees after the action if the
game takes it. -/
abbrev Call.Reply : Call (V L) → Type
  | hash _ => V L | guess .. => Bool | fips _ => Common.Out | act _ => Option (Seen L)
/-- The committee has at most 128 positions and f lies below n. The positions `i` and `l` are honest, and `h` is 0 or an
honest position. The value `x` is the specification's k_l(h): the shown key at `h` plus `lag` at `h` times the hidden
offset. -/
def Setup.Right (s : Sid ℕ (V L)) (b i l h : ℕ) (x : V L) : Prop := s.n ≤ 128 ∧ s.f < s.n ∧ p.pair s i l ∧ (h = 0 ∨ p.pair s h h) ∧
  x = nodes.interp (List.range (s.f + 1)) ((Ctx.keyOf (keys τ s b i) l).getD · 0) h + p.lag s h • diag (τ (.offset s b i l) 0)

end Gyre.Async.Base
