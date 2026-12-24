import Graupel.Statement.Reductions.Ciphertexts
/-! # Graupel's reductions: sums over the honest signers

Once pads are taken away, the steps of an attempt show sums over the honest signers alone: w, then v, then the lock
and z. The file gives the requests for such sums and the rules under which they are answered (`Code.serve`). The games
and the layer `toSign` share these rules and differ in a `Code` alone. A `moment` is the last opening of w in step W1,
`tell` is step W2 and `close` is step W3. In the code, `τ` names an attempt by its batch and number, `l'` is the
reported value v', `sd` is an unlock string and `mus` lists the values μ of the messages that were named at a first
step. -/
open Graupel.Lock Graupel.Proof.Sign
noncomputable section
namespace Graupel.Proof.Up
open Classical Finset Function Common
open Graupel (Key)
open Common (Game Layer Nothing)
open Graupel.Proof.Sign (Engine Public Top Caps Batch Name Fine Output raised)
open Graupel (Streams)
open Graupel.NoiseDraw (bits)
open Graupel.Proof.Signer (points)
variable {Q Y : Type} {R : Q → Type} {E : Engine}

/-- What a party draws: noise for `n` values at step `k`, or an unlock string. Used in the proof alone. -/
inductive Use | noise (k : SmudgeStep) (n : ℕ) | sd
/-- The name of a draw: the run of the party, the attempt and the use. Used in the proof alone. -/
abbrev Draws := ℕ × Fin 56 × Use
/-- The values of a draw. Used in the proof alone. -/
abbrev Draws.Ans : Draws → Type | (_, _, .noise _ n) => Fin n → ℤ | (_, _, .sd) => Key
/-- The distribution of a draw: noise from the table sampler, or a uniform string. Used in the proof alone. -/
def Draws.dist : (c : Draws) → PMF c.Ans | (_, _, .noise k n) => each n fun i => NoiseDraw.noise (k.draw i) | (_, _, .sd) => unif Key
section
variable (up : (z : Sign.Top) → Prog Q R (z.Ans E))
/-- The hash H of FIPS 204. -/
def hashing (y : Bytes) : Prog Q R Out := up (.inl (.inl (.inl (.h y))))
/-- The mask on the share of z that the unlock string `sd` of party `j` opens. -/
def masking (τ : Name) (j : Party) (sd : Key) : Prog Q R Fine := up (.inl (.inl (.inl (.hide τ j sd))))
/-- The five lock matrices for an attempt, its commitment hash and the reported value. -/
def multipliers (τ : Name) (c : Seed) (l' : Fin P4) : Prog Q R (Fin 5 → LockMatrix) :=
  each 5 fun k => up (.inl (.inl (.inr ⟨(τ, c), lockTag k l'⟩)))
/-- The streams of `nb + 1` blocks, read at the names that the batch's coin `tau` gives. -/
def streams (tau : Dig) (nb : Fin 8) : Prog Q R (Fin (nb + 1) → Streams) :=
  each (nb + 1) fun b => up (.inl (.inr (.name tau (b.castLE nb.2)))) >>= fun n => up (.inl (.inr (.gen n)))
/-- Ranks the public offsets of the rounded w, hashes the 16 best with μ, and returns the commitment hash and the
challenge of the first good one, as `pickChallenge` does. It calls H 32 times. -/
def steer (A : Mat) (mu : Bytes) (wt : Rounded) : Prog Q R (Option (Seed × Challenge)) := do
  let o ← each 16 fun j => hashing up (points Sign.row A mu wt j)
  (fun c => (firstGood c).map fun j => (Sign.short (o j), c j)) <$> Sign.balls (hashing up) o
end

/-- A request for the sum of the shares of w in the attempt `τ`, at position `k` of block number `no`, for the signer set
`set` whose runs `who` numbers. `m` is the message, which the layer above names only if all honest signers opened on
the same data. The caller names what is added to the sum before the rounding (`uo`) and after it (`sh`). -/
structure Moment where
  (τ : Name) (no : ℕ) (k : Fin 7) (set : Finset Party) (who : Party → ℕ) (m : Option Bytes) (uo : Vec 6 Fq) (sh : Rounded)
/-- A sum of shares of v, modulo 2 ^ 8 P ^ 4. -/
abbrev Told := ZMod (2 ^ 8 * P4)
/-- The sums of step W3: the lock at each place, and the masked z modulo 2 ^ 8 q. -/
abbrev Closed := (LockPlace → Lock.Symbol) × Fine
/-- The requests: an oracle call, a new batch, and the three steps of an attempt. -/
inductive Sums.Call | ora (z : Sign.Top) | more (x : Batch) | moment (x : Moment) | tell (τ : Name) | close (τ : Name) (l' : Fin P4)
/-- The replies. A batch gets the last honest piece of its coin, and `none` is a refusal. -/
abbrev Sums.Call.Reply (E : Engine) : Sums.Call → Type
  | ora z => z.Ans E | more _ => Option Dig | moment _ => Option (Vec 6 Fq) | tell _ => Option Told | close .. => Option Closed
/-- Marks oracle calls. -/
def Sums.Call.isOra : Sums.Call → Bool | ora _ => true | _ => false
/-- What an attempt keeps once a challenge is picked: its first request, the streams of its block, the commitment hash
`name`, the challenge, and a value `y` of the code. -/
structure Kept (Y : Type) where (x : Moment) (α : Streams) (name : Seed) (c : Challenge) (y : Y)
/-- The stage of an attempt: new, with a challenge picked, after step W2, or over. -/
inductive Stage (Y : Type) | new | picked (h : Kept Y) | told (h : Kept Y) | over
/-- What the attempt keeps, if step W3 is still to come. -/
def Stage.live {Y : Type} : Stage Y → Option (Kept Y) | .picked h | .told h => some h | _ => none
/-- The streams of all blocks, the positions in use, the stage of each attempt, and the values μ of opened messages. -/
structure Tries (Y : Type) where
  (blocks : List Streams) (used : List (ℕ × Fin 7)) (stage : Name → Stage Y) (mus : List Bytes)
/-- The empty state. -/
def Tries.start : Tries Y := ⟨[], [], fun _ => .new, []⟩
/-- The parts in which a game and a layer differ: the oracles, the last piece of a coin, and the sums of the three steps. -/
structure Code (R : Q → Type) (E : Engine) (Y : Type) where
  (up : (z : Sign.Top) → Prog Q R (z.Ans E)) (piece : Batch → Prog Q R Dig) (shown : Moment → Streams → Prog Q R (Vec 6 Fq × Y))
  (told : Kept Y → Prog Q R Told) (closed : Kept Y → Fin P4 → Prog Q R Closed)
variable (C : Caps) (S : Setup E) (T : Table E)
/-- The rules. A batch within the cap on blocks gets a piece of the coin, and its streams are read at the coin and stored,
about 2 ^ 20.6 residues for each block. The first step of an attempt needs a new name, an unused position, room under
the cap on attempts, a set of `t` or more signers and a block that passes, for which the rule runs the evaluator. If
it names a message, μ is noted and the challenge is picked from the rounded w. With no message, or with no good
challenge, the attempt is over. The later steps come once each and in order. The sum for v may be left out, as
when builds form different encryptions of v. A refusal changes nothing. The first
step scans the list of used positions. -/
def Code.serve (c : Code R E Y) : (x : Sums.Call) → Tries Y → Prog Q R (x.Reply E × Tries Y)
  | .ora z, t => (·, t) <$> c.up z
  | .more x, t => if t.blocks.length + x.nb < C.blocks then do
      let u ← c.piece x; let tau ← c.up (.inl (.inr (.tau (x.pre ++ List.ofFn u ++ x.post))))
      (fun b => (some u, { t with blocks := t.blocks ++ List.ofFn b })) <$> streams c.up tau x.nb
    else pure (none, t)
  | .moment x, t => match t.blocks[x.no]?, t.stage x.τ with
    | some α, .new => if (x.no, x.k) ∉ t.used ∧ t.used.length < C.tries ∧ S.Takes x.set ∧ S.passes (S.eval T α) then
        let t' := { t with used := (x.no, x.k) :: t.used, stage := update t.stage x.τ .over }
        c.shown x α >>= fun r => match x.m with
        | none => pure (some r.1, t')
        | some m => do
          let mu ← digest (hashing c.up) T.pk m; let o ← steer c.up T.A mu (roundTo 14 (r.1 + x.uo) + x.sh)
          pure (some r.1, { t' with
            stage := update t.stage x.τ (o.elim .over fun o => .picked ⟨x, α, o.1, o.2, r.2⟩), mus := mu :: t.mus })
      else pure (none, t)
    | _, _ => pure (none, t)
  | .tell τ, t => match t.stage τ with
    | .picked h => (fun v => (some v, { t with stage := update t.stage τ (.told h) })) <$> c.told h
    | _ => pure (none, t)
  | .close τ l', t => match (t.stage τ).live with
    | some h => (fun v => (some v, { t with stage := update t.stage τ .over })) <$> c.closed h l'
    | none => pure (none, t)
/-- The encryption of v for the attempt, as the least honest signer forms it. It runs the evaluator on the block's streams. -/
def Kept.ctL (h : Kept Y) : S.Ct := S.ctL (S.lead h.x.set) T (S.eval T h.α) h.x.k h.c
/-- Integers read modulo 2 ^ 8 q. -/
def fine (z : Vec 5 ℤ) : Fine := fun i => z i
/-- The values `f` on the first `n` places of the lock, and 0 on the others. -/
def spread {n : ℕ} (f : Fin n → Lock.Symbol) (π : LockPlace) : Lock.Symbol := if h : π.val < n then f ⟨π, h⟩ else 0

section
variable (draw : (c : Draws) → Prog Q R c.Ans)
/-- Each honest signer adds noise to its values `v` and rounds, and the results are added. Used in the proof alone. -/
def total (x : Moment) (k : SmudgeStep) {n : ℕ} (v : Party → Fin n → ZQ) : Prog Q R (Fin n → ℤ) :=
  (fun d => ∑ a, S.noisy k (v (S.hon x.set a)) (d a)) <$> each _ fun a => draw (x.who (S.hon x.set a), x.τ.2, .noise k n)
end
def forges (up : (z : Sign.Top) → Prog Q R (z.Ans E)) (o : Output) (mus : List Bytes) : Prog Q R Bool :=
  o.elim (pure false) fun f => do
    let ok ← verify (hashing up) T.pk f.1 f.2; let mu ← digest (hashing up) T.pk f.1; pure (decide (ok ∧ mu ∉ mus))

/-- Programs that call the ideal signer and have no oracle of their own. -/
abbrev Below (E : Engine) := Prog (Sign.Call Sign.Top Batch ⊕ Empty) (Two (Sign.Reply E) Nothing)
/-- One call to the ideal signer. -/
def below (x : Sign.Call Sign.Top Batch) : Below E (Sign.Reply E x) := call (Sum.inl x)
end Graupel.Proof.Up
