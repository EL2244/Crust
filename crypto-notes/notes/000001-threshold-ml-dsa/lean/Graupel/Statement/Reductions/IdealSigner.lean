import Graupel.Statement.Coarse
import Graupel.Statement.LockHides
import Graupel.Statement.Reductions.Engine
import Graupel.Statement.Smudging
/-! # Graupel's reductions: one ideal signer

Below the layers that turn the honest parties' messages into sums, a caller talks to one ideal signer. The caller
stands for the adversary with all public work. The signer holds the signing key s, Γ, the lock secrets and the
generator's seed. This file defines its oracles and calls, the rules for each game and layer that plays the signer
(`Code.serve`), and the real steps (`real`, `batch`). An attempt has two calls: `moment` opens w, picks the challenge
and shows v, and `lock` shows the lock and the masked z. The code here computes blocks in the clear and does not run
the homomorphic evaluator, which the layers above it run.

In the code `τ` names an attempt, `l'` is the reported value v', `T` is t, the field `γ` is Γ, `D` holds the five lock
secrets g, `sd` is an unlock string, `tau` is a batch's coin, and `tries` is the cap on attempts. -/
open Common Graupel.Lock
noncomputable section
namespace Graupel.Proof.Sign
open Classical Finset Function Common
open Graupel (Key)
open Common (Game)
open Graupel (RealPair)
open Graupel.Proof.Figures (gaussAt)
open Graupel.Lock (Stage mask)
open Graupel.Proof.Signer (points)

/-- The name of an attempt: the identifier of its batch and its number. -/
abbrev Name := Dig × Fin 56
/-- Vectors modulo 2 ^ 8 q, in which z is opened. -/
abbrev Fine := Vec 5 (ZMod (2 ^ 8 * q))
instance : Fintype Fine := inferInstance
/-- Two oracles: the hash H of FIPS 204 (`h`), and the mask on a party's share of z (`hide`), by attempt, party and unlock
string. -/
inductive Base | h (y : Bytes) | hide (τ : Name) (j : Fin 128) (sd : Key)
/-- H answers 256 bytes, and a mask is a vector modulo 2 ^ 8 q. -/
abbrev Base.Ans : Base → Type | h _ => Out | hide .. => Fine
/-- Each answer is uniform. -/
def Base.dist : (z : Base) → PMF z.Ans | h _ => unif _ | hide .. => unif _
/-- The oracles that attempts read: those of `Base`, and the lock's matrices, by attempt, commitment hash and tag. -/
abbrev Inner := Base ⊕ (_ : Name × Seed) × LockTag
/-- The answers of `Base`, and a matrix of the lock. -/
abbrev Inner.Ans : Inner → Type := Two Base.Ans fun _ => LockMatrix
/-- Each answer is uniform. -/
def Inner.dist : (z : Inner) → PMF z.Ans := laws Base.dist fun _ => unif LockMatrix
/-- The oracles that give blocks: a batch's coin (`tau`), a block's identifier from the coin and the block's number
(`name`), and the streams at an identifier (`gen`). -/
inductive Label | tau (x : Bytes) | name (tau : Dig) (b : Fin 8) | gen (n : Seed)
/-- A coin has 64 bytes, an identifier has 48 bytes, and one answer holds all streams of a block. -/
abbrev Label.Ans : Label → Type | tau _ => Dig | name .. => Seed | gen _ => Streams
/-- Each answer is uniform. -/
def Label.dist : (z : Label) → PMF z.Ans | tau _ => unif _ | name .. => unif _ | gen _ => unif _
/-- The oracles of `Inner` and of `Label`, which remain once the table is gone. -/
abbrev Mid := Inner ⊕ Label
/-- The answers of `Inner` and of `Label`. -/
abbrev Mid.Ans : Mid → Type := Two Inner.Ans Label.Ans
/-- Each answer is uniform. -/
def Mid.dist : (z : Mid) → PMF z.Ans := laws Inner.dist Label.dist
/-- The oracles that expand seeds: A at ρ (`a`), and the uniform halves of the rows under sk (`main`) and under ok (`sub`)
at the table's seed. -/
inductive Fixed | a (rho : Key) | main (seed : Key) | sub (seed : Key)
/-- A matrix, or one half of all rows under one key. -/
abbrev Fixed.Ans (E : Engine) : Fixed → Type | a _ => Mat | main _ => E.main.R | sub _ => E.sub.R
/-- Each answer is uniform. -/
def Fixed.dist (E : Engine) : (z : Fixed) → PMF (z.Ans E) | a _ => unif _ | main _ => unif _ | sub _ => unif _
/-- All oracles of the ideal signer: those of `Mid` and of `Fixed`. -/
abbrev Top := Mid ⊕ Fixed
/-- The answers of `Mid` and of `Fixed`. -/
abbrev Top.Ans (E : Engine) : Top → Type := Two Mid.Ans (Fixed.Ans E)
/-- Each answer is uniform. -/
def Top.dist (E : Engine) : (z : Top) → PMF (z.Ans E) := laws Mid.dist (Fixed.dist E)

/-- The cap on blocks, the cap on attempts, and the bits of the grid on which real values are drawn. -/
structure Caps where (blocks tries bits : ℕ)
/-- A request for `nb + 1` new blocks. The input of the coin's oracle is `pre`, then a piece that the signer draws, and
then `post`. -/
structure Batch where (pre post : Bytes) (nb : Fin 8)
/-- A request to open w for the attempt `τ`, at position `k` of block number `no`. `m` is the formatted message, or none
if the opening is bound to no message. `dev` holds the widths of the summed noise, which must be wide enough (`wide`),
and `u` is subtracted from the centre of the noisy nonce. The caller's `uo` and `sh` are added to w before and after
its rounding to 14 - `drop` bits when the inputs of H are formed (`Open.cells`), and the reply shows w without them.
Graupel's own claims take `drop` = 0, and the forms with tokens take up to 5. -/
structure Open where
  (τ : Name) (no : ℕ) (k : Fin 7) (m : Option Bytes) (dev : ℝ × ℝ) (wide : Rejection.WideEnough dev) (u : RealPair) (uo : Vec 6 Fq) (sh : Rounded)
  (drop : Fin 6)
/-- A request for the lock of the attempt `τ` at the reported value `l'`. `j` is the party whose unlock string the signer
draws, `rest` is the width of the last draw at each place, `n` is the number of places, and `u` gives the offset at
each place from the unlock string. The width is positive (`pos`), and there are at most 64 · 256 places (`fits`). -/
structure Close where
  (τ : Name) (j : Fin 128) (l' : Fin P4) (rest : ℝ) (n : ℕ) (u : Key → Fin n → ℝ) (pos : 0 < rest) (fits : n ≤ 64 * 256)
/-- The request in the form of the lock's games, for the unlock string `sd`. -/
abbrev Close.ask (x : Close) (sd : Key) : Request := ⟨x.l', x.rest, x.n, x.u sd, x.pos, x.fits⟩
/-- The reply: the symbols at the places of the lock, and the masked z. -/
abbrev Close.Value (x : Close) : Type := (Fin x.n → Lock.Symbol) × Fine
/-- The two calls of an attempt: `moment` opens w, and `lock` asks for the lock and the masked z. -/
inductive Use | moment (x : Open) | lock (x : Close)
/-- A call `moment` shows w, and v if a challenge is picked. A call `lock` shows the symbols and the masked z. -/
abbrev Use.Value : Use → Type | moment _ => Vec 6 Fq × Option (Fin P4) | lock x => x.Value
/-- A caller calls an oracle (`ora`), asks for more blocks (`more`), or makes a call of an attempt (`use`). -/
inductive Call (Z β : Type) | ora (z : Z) | more (x : β) | use (u : Use)
/-- An oracle's answer, or the reply to a request, which is none if the request is refused. -/
abbrev Call.Reply {Z β : Type} (V : Z → Type) (ρ : Type) : Call Z β → Type
  | ora z => V z | more _ => Option ρ | use u => Option u.Value
/-- Marks the calls of oracles. The layers of the claims after a tampered or an ideal key generation read it. -/
def Call.isOra {Z β : Type} : Call Z β → Bool | ora _ => true | _ => false
/-- The caller's output: a formatted message M' with a decoded signature, or none. -/
abbrev Output := Option (Bytes × Sig)

/-- What an attempt keeps after its pick: the commitment hash, the pick with v and the accept bits, and z modulo q. -/
abbrev Held := Seed × Picked × Vec 5 Fq
/-- The state of all attempts: the blocks, the positions used, the stage of each attempt, and the values μ of the messages
on which w was opened. -/
structure Tries (β : Type) where
  (blocks : List β) (used : List (ℕ × Fin 7)) (stage : Name → Stage (Vec 5 Fq)) (mus : List Bytes)
/-- No block and no attempt. -/
def Tries.start {β : Type} : Tries β := ⟨[], [], fun _ => .new, []⟩
variable {Q Z I β γ ρ σ κ : Type} {R : Q → Type} {V : Z → Type}
/-- The code in which games and layers differ, with a state `σ` of written oracle values. As types, `β` is a block, `γ` a
request for blocks and `ρ` the reply to it. `ora` answers oracle calls, `hash` is H as the code reads it, and `more`
makes blocks. `split` gives w for an opening with no message, `opens` gives w and the pick for an opening with a
message, and `closes` gives the lock and the masked z. -/
structure Code (R : Q → Type) (V : Z → Type) (β γ ρ σ : Type) where
  (ora : σ → (z : Z) → Prog Q R (V z)) (hash : σ → Bytes → Prog Q R Out)
  (more : γ → ℕ → σ → Prog Q R (Option (ρ × List β × σ))) (split : Open → β → Prog Q R (Vec 6 Fq))
  (opens : Open → Bytes → β → σ → Prog Q R (Vec 6 Fq × Option Held × σ)) (closes : (x : Close) → Held → Prog Q R x.Value)
variable (c : Code R V β γ ρ σ) (C : Caps) (pk : PK)
/-- The rules for each game and layer that plays the signer. Oracle calls and requests for blocks go to the code. A call
`moment` is answered once for each attempt and once for each position of a block that exists, within the cap on
attempts. If it names a message, μ is computed by two calls of H and listed, whether or not a challenge is picked. A
call `lock` is answered once, after a pick. Other calls are refused and change nothing. Each `moment` scans the list
of used positions. -/
def Code.serve : (x : Call Z γ) → Tries β × σ → Prog Q R (x.Reply V ρ × Tries β × σ)
  | .ora z, s => (·, s) <$> c.ora s.2 z
  | .more x, (t, s) => (fun | some r => (some r.1, { t with blocks := t.blocks ++ r.2.1 }, r.2.2) | none => (none, t, s)) <$>
      c.more x t.blocks.length s
  | .use (.moment x), (t, s) => match t.blocks[x.no]?, t.stage x.τ with
    | some b, .new => if (x.no, x.k) ∉ t.used ∧ t.used.length < C.tries then
        let t' := { t with used := (x.no, x.k) :: t.used, stage := update t.stage x.τ .over }
        match x.m with
        | none => (fun w => (some (w, none), t', s)) <$> c.split x b
        | some m => do
          let mu ← digest (c.hash s) pk m; let r ← c.opens x mu b s
          pure (some (r.1, r.2.1.map (·.2.1.v)), { t' with
            stage := update t.stage x.τ (r.2.1.elim .over fun h => .ready h.1 h.2.1 h.2.2), mus := mu :: t.mus }, r.2.2)
      else pure (none, t, s)
    | _, _ => pure (none, t, s)
  | .use (.lock x), (t, s) => match t.stage x.τ with
    | .ready n a z => (fun y => (some y, { t with stage := update t.stage x.τ .over }, s)) <$> c.closes x (n, a, z)
    | _ => pure (none, t, s)
/-- The caller has forged: verification accepts, with no limit on the hints, and the μ of the message is not listed. It
reads H at most six times, as the code reads it, so values written into H count. The layer `toWide` has dropped each
signature with more than 55 hints. -/
def Code.forges (o : Output) (s : Tries β × σ) : Prog Q R Bool := o.elim (pure false) fun f => do
  let ok ← verify (c.hash s.2) pk f.1 f.2; let mu ← digest (c.hash s.2) pk f.1; pure (decide (ok ∧ mu ∉ s.1.mus))
/-- `Code.serve` for code that reads data `κ` fixed at the start, such as the key. -/
def hosting (code : κ → Code R V β γ ρ σ) (key : κ → PK) (x : Call Z γ) (s : κ × Tries β × σ) :
    Prog Q R (x.Reply V ρ × κ × Tries β × σ) := (fun r => (r.1, s.1, r.2)) <$> (code s.1).serve C (key s.1) x s.2

variable (E : Engine) (hash : Bytes → Prog Q R Out) (up : (z : Inner) → Prog Q R z.Ans)
/-- What the ideal signer holds: the public key, t, the signing key s, Γ and the five lock secrets. -/
structure Holder where (pk : PK) (T : Vec 6 Fq) (s : Pair) (γ : Gamma) (D : Fin 5 → LockSecret)
/-- The noisy nonce y: discrete Gaussians of the widths `dev`, centred at κ x - u. -/
def dither (x : Open) (b : E.Block) : PMF Pair := gaussAt x.dev.1 x.dev.2 (scaledNonce (E.nonce b x.k) - x.u)
/-- The rounded w, on 14 bits. If bits are dropped, it is 2 ^ `drop` times the value on fewer bits. -/
def Open.rounded (x : Open) (w : Vec 6 Fq) : Rounded := match x.drop with
  | ⟨0, _⟩ => roundTo 14 (w + x.uo) + x.sh
  | d => widen d (roundCoarse d (w + x.uo) + x.sh)
/-- The 16 inputs of H for an attempt: μ with the high bits at the 16 best of 8,192 offsets of the rounded w. -/
def Open.cells (x : Open) (A : Mat) (mu : Bytes) (w : Vec 6 Fq) : Fin 16 → Bytes := points row A mu (x.rounded w)
/-- The 16 candidate challenges: SampleInBall of H at the first 48 bytes of each value. -/
def balls (o : Fin 16 → Out) : Prog Q R (Fin 16 → Challenge) := each 16 fun j => sampleInBall <$> hash (take 48 (o j))
/-- Takes the first good challenge and runs the rejection test on it in the clear, with s and Γ. It gives none if no
challenge is good, and it reads H 16 times. -/
def arm (b : E.Block) (k : Fin 7) (s : Pair) (γ : Gamma) (o : Fin 16 → Out) : Prog Q R (Option Picked) :=
  (fun c => (firstGood c).map fun j => let v := E.gate b k (c j) s γ; ⟨j, v.1, v.2⟩) <$> balls hash o
/-- After a pick, reads the challenge c again and keeps the commitment hash, the pick and z = y₁ + c s₁ modulo q. -/
def keep (s y : Pair) (o : Fin 16 → Out) (a : Option Picked) : Prog Q R (Option Held) := a.elim (pure none) fun a =>
  (fun c => some (short (o a.pick), a, modq (y.1 + scale (sampleInBall c) s.1))) <$> hash (take 48 (o a.pick))
/-- The symbols of the lock under the mask `M`. At each place, a real error of width 1.5 on the grid 2 ^ -bits is divided
by 769 and added to the mask and the offset. A discrete Gaussian of the requested width is drawn at 2 ^ 11 times that
sum and read modulo 2 ^ 11. -/
def placed (x : Request) (M : LockPlace → ℝ) : PMF (Fin x.n → Lock.Symbol) :=
  each x.n fun π => (wrappedDraw (2 ^ C.bits) x.width (M (x.place π) + x.offset π)).map Int.cast
/-- 2 ^ 8 z, modulo 2 ^ 8 q. -/
def raised (z : Vec 5 Fq) : Fine := fun i => (2 ^ 8 * (z i).val : ℕ)
/-- 2 ^ 8 z plus the oracle's mask for the attempt, the party `x.j` and the unlock string `sd`. -/
def covered (x : Close) (z : Vec 5 Fq) (sd : Key) : Prog Q R Fine :=
  (fun t : Fine => raised z + t) <$> up (.inl (.hide x.τ x.j sd))
/-- The real reply to `lock`. It draws the unlock string, reads the five matrices that v' names, and gives the symbols
under the mask of the lock secrets, with the masked z. -/
def locked (D : Fin 5 → LockSecret) (x : Close) (h : Held) : Prog Q R x.Value := do
  let sd ← sample (unif Key); let a ← each 5 fun j => up (.inr ⟨(x.τ, h.1), lockTag j x.l'⟩)
  let y ← sample (placed C (x.ask sd) (Lock.mask a D (h.2.1.delta x.l') (h.2.1.rejected x.l')))
  (y, ·) <$> covered up x h.2.2 sd
/-- The real steps of an attempt, on the holder's secrets. An opening draws the noisy nonce y and shows w = A y₁ + y₂.
With a message it then hashes the 16 inputs, picks the challenge, runs the rejection test and keeps z, by at most 33
calls of H. A call `lock` is answered by `locked`, and `ora` and `more` are given. -/
def real (ora : σ → (z : Z) → Prog Q R (V z)) (more : γ → ℕ → σ → Prog Q R (Option (ρ × List E.Block × σ))) (k : Holder) :
    Code R V E.Block γ ρ σ where
  ora := ora
  hash _ y := up (.inl (.h y))
  more := more
  split x b := Common.image k.pk.A <$> sample (dither E x b)
  opens x mu b s := do
    let y ← sample (dither E x b); let w := Common.image k.pk.A y
    let o ← each 16 fun j => up (.inl (.h (x.cells k.pk.A mu w j)))
    let a ← arm E (fun y => up (.inl (.h y))) b x.k k.s k.γ o
    (w, ·, s) <$> keep (fun y => up (.inl (.h y))) k.s y o a
  closes := locked C up k.D
/-- Within the cap on blocks, draws the piece u, reads the coin, the blocks' identifiers and their streams, and makes each
block in the clear from the seed `K`. The reply is u. -/
def batch (label : (z : Label) → Prog Q R z.Ans) (K : GeneratorSeed) (x : Batch) (n : ℕ) (s : σ) :
    Prog Q R (Option (Dig × List E.Block × σ)) := if n + x.nb < C.blocks then do
    let u ← sample (unif Dig); let tau ← label (.tau (x.pre ++ List.ofFn u ++ x.post))
    let b ← each (x.nb + 1) fun b => label (.name tau (b.castLE x.nb.2)) >>= fun n => E.generate K <$> label (.gen n)
    pure (some (u, List.ofFn b, s))
  else pure none

/-- What the caller sees at the start: ρ, t, the table's seed, and the halves c0 of the rows under sk (`main`) and under
ok (`sub`). -/
structure Public where (rho : Key) (T : Vec 6 Fq) (seed : Key) (main : E.main.R) (sub : E.sub.R)
/-- The ideal signer's code on the oracles of its game. Used in the proof alone. -/
def signing (k : Holder × GeneratorSeed) : Code (Top.Ans E) (Top.Ans E) E.Block Batch Dig Unit :=
  real C E (fun z => call (Sum.inl (Sum.inl z))) (fun _ => call) (batch C E (fun z => call (Sum.inl (Sum.inr z))) k.2) k.1
/-- The replies of the ideal signer, where a request for blocks gets the drawn piece of the coin. -/
abbrev Reply (E : Engine) : Call Top Batch → Type := Call.Reply (Top.Ans E) Dig
/-- A caller of the ideal signer. Used in the proof alone. -/
abbrev Caller (E : Engine) := Public E → Prog (Call Top Batch) (Reply E) Output
end Graupel.Proof.Sign
