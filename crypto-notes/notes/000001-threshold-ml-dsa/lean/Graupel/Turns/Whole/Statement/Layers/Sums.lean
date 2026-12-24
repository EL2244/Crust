import Graupel.Statement.Reductions.Points
import Graupel.Turns.Whole.Statement.Signer
/-! # Graupel with tokens, reductions: sums over the honest members

This is Graupel/Statement/Reductions/Sums for the forms with tokens. A moment is the last opening of w, at which the
tokens of all honest members are drawn. tell gives the sum for v and close the sum of the locks. verdict tests a reply
against the token of one member, once. respond gives the sum for z, once the least honest member has accepted. -/
noncomputable section
namespace Graupel.Proof.Up.Tokens
open Classical Finset Function Common
open Graupel.Proof.Sign (Engine Top Caps Batch Name)
open Graupel.NoiseDraw (bits)
open Graupel.Turns (Token Accepted)
open Graupel.Turns.Whole (Response drop guard)
variable {Q Y : Type} {R : Q → Type} {E : Engine}

/-- What a member draws: noise for n values at step k, or a token. Used in the proof alone. -/
inductive Use | noise (k : SmudgeStep) (n : ℕ) | token (T : ℕ)
/-- The name of a draw: the run of the member, the attempt and the use. Used in the proof alone. -/
abbrev Draws := ℕ × Fin 56 × Use
abbrev Draws.Ans : Draws → Type | (_, _, .noise _ n) => Fin n → ℤ | (_, _, .token T) => Token T
def Draws.dist : (c : Draws) → PMF c.Ans
  | (_, _, .noise k n) => each n fun i => NoiseDraw.noise (k.draw i) | (_, _, .token T) => unif (Token T)
/-- One vector for each modulus q 2 ^ g in which z may be opened. A message uses one of them. -/
abbrev Responses := (g : Fin 9) → Response g
/-- 2 ^ g y, modulo q 2 ^ g. -/
def raisedAt (g : Fin 9) (y : Vec 5 Fq) : Responses := Pi.single g fun i => (2 ^ g.val * (y i).val : ℕ)
/-- Integers read modulo q 2 ^ g. -/
def fineAt (g : Fin 9) (z : Vec 5 ℤ) : Responses := Pi.single g fun i => z i
/-- The values that a member masks with pads: w, v, the lock, and z modulo q 2 ^ g. -/
inductive Field | w | l | lock | z (g : Fin 9)
/-- Where a pad is used: the masked value, the digest of the view, the attempt and a hash. -/
abbrev PadName := Field × Dig × Fin 56 × Dig
/-- One entry for each masked value, in the order w, v, lock, z. -/
abbrev Pads := Vec 6 Fq × Told × LockShare × Responses
instance : Fintype Pads := inferInstance

/-- A request for the sum of the shares of w, as in Graupel. exact names the form. -/
structure Moment where
  (τ : Name) (no : ℕ) (k : Fin 7) (set : Finset Party) (who : Party → ℕ) (m : Option Bytes) (uo : Vec 6 Fq) (sh : Rounded)
  (exact : Bool)
/-- The guard on z for the crew of the request. -/
def Moment.g (x : Moment) : Fin 9 := guard x.exact #x.set
/-- The requests: an oracle call, a new batch, and the five steps of an attempt. -/
inductive Sums.Call
  | ora (z : Sign.Top) | more (x : Batch) | moment (x : Moment) | tell (τ : Name) | close (τ : Name) (l' : Fin P4)
  | verdict (τ : Name) (j : Party) (x : ℕ → ZMod 128) | respond (τ : Name)
/-- The replies. none is a refusal. -/
abbrev Sums.Call.Reply (E : Engine) : Sums.Call → Type
  | ora z => z.Ans E | more _ => Option Dig | moment _ => Option (Vec 6 Fq) | tell _ => Option Told
  | close .. => Option LockShare | verdict .. => Option Bool | respond _ => Option Responses
/-- Marks oracle calls. -/
def Sums.Call.isOra : Sums.Call → Bool | ora _ => true | _ => false
/-- What an attempt keeps once a challenge is picked: as in Graupel, with the members' tokens. -/
structure Kept (Y : Type) where (x : Moment) (α : Streams) (name : Seed) (c : Challenge) (tk : Party → Token #x.set) (y : Y)
/-- The stage of an attempt: new, with a challenge picked, after the sum for v, after the sum of the locks, or over. -/
inductive Stage (Y : Type) | new | picked (h : Kept Y) | told (h : Kept Y) | locked (h : Kept Y) | over
/-- The crew of an opened attempt, its honest members and their tokens. -/
structure Crew where (set hon : Finset Party) (tk : Party → Token #set)
/-- The state of Graupel's sums, the crew of each opened attempt, the members that tested a reply, and the value that the
code gave when the least honest member accepted. -/
structure Tries (Y : Type) where
  (blocks : List Streams) (used : List (ℕ × Fin 7)) (stage : Name → Stage Y) (mus : List Bytes)
  (crew : Name → Option Crew) (tested : List (Name × Party)) (cleared : Name → Option (Vec 5 Fq))
/-- The empty state. -/
def Tries.start : Tries Y := ⟨[], [], fun _ => .new, [], fun _ => none, [], fun _ => none⟩
/-- The parts in which a game and a layer differ. tests is the test at the least honest member, which gives a value if the
reply passes. -/
structure Code (R : Q → Type) (E : Engine) (Y : Type) where
  (up : (z : Sign.Top) → Prog Q R (z.Ans E)) (piece : Batch → Prog Q R Dig) (shown : Moment → Streams → Prog Q R (Vec 6 Fq × Y))
  (drawn : (x : Moment) → Prog Q R (Party → Token #x.set)) (told : Kept Y → Prog Q R Told)
  (closed : Kept Y → Fin P4 → Prog Q R LockShare) (tests : Name → Crew → (ℕ → ZMod 128) → Prog Q R (Option (Vec 5 Fq)))
  (responds : Kept Y → Vec 5 Fq → Prog Q R Responses)
variable (C : Caps) (S : Setup E) (T : Table E)
/-- The rounded w that the pick reads. -/
def Moment.rounded (x : Moment) (w : Vec 6 Fq) : Rounded := widen (drop #x.set) (roundCoarse (drop #x.set) (w + x.uo) + x.sh)
/-- The rules. Batches, the first step of an attempt and the sum for v are as in Graupel, and the first step also draws the
tokens. The sum of the locks follows that for v. Each honest member of an opened attempt tests one reply. The sum for z
needs a pick and the accept of the least honest member, and it ends the attempt. A refusal changes nothing. -/
def Code.serve (c : Code R E Y) : (x : Sums.Call) → Tries Y → Prog Q R (x.Reply E × Tries Y)
  | .ora z, t => (·, t) <$> c.up z
  | .more x, t => if t.blocks.length + x.nb < C.blocks then do
      let u ← c.piece x; let tau ← c.up (.inl (.inr (.tau (x.pre ++ List.ofFn u ++ x.post))))
      (fun b => (some u, { t with blocks := t.blocks ++ List.ofFn b })) <$> streams c.up tau x.nb
    else pure (none, t)
  | .moment x, t => match t.blocks[x.no]?, t.stage x.τ with
    | some α, .new => if (x.no, x.k) ∉ t.used ∧ t.used.length < C.tries ∧ S.Takes x.set ∧ S.passes (S.eval T α) then do
        let r ← c.shown x α; let tk ← c.drawn x
        let t' := { t with
          used := (x.no, x.k) :: t.used, stage := update t.stage x.τ .over,
          crew := update t.crew x.τ (some ⟨x.set, x.set \ S.bad, tk⟩) }
        match x.m with
        | none => pure (some r.1, t')
        | some m => do
          let mu ← digest (hashing c.up) T.pk m; let o ← steer c.up T.A mu (x.rounded r.1)
          pure (some r.1, { t' with
            stage := update t.stage x.τ (o.elim .over fun o => .picked ⟨x, α, o.1, o.2, tk, r.2⟩), mus := mu :: t.mus })
      else pure (none, t)
    | _, _ => pure (none, t)
  | .tell τ, t => match t.stage τ with
    | .picked h => (fun v => (some v, { t with stage := update t.stage τ (.told h) })) <$> c.told h
    | _ => pure (none, t)
  | .close τ l', t => match t.stage τ with
    | .told h => (fun v => (some v, { t with stage := update t.stage τ (.locked h) })) <$> c.closed h l'
    | _ => pure (none, t)
  | .verdict τ j x, t => match t.crew τ with
    | some e => if j ∈ e.hon ∧ (τ, j) ∉ t.tested then
        let t' := { t with tested := (τ, j) :: t.tested }
        if IsLeast (e.hon : Set Party) j then
          (fun z => (some z.isSome, { t' with cleared := update t.cleared τ z })) <$> c.tests τ e x
        else pure (some (decide (Accepted #e.set (fun i => x i) (e.tk j))), t')
      else pure (none, t)
    | none => pure (none, t)
  | .respond τ, t => match t.stage τ, t.cleared τ with
    | .picked h, some z | .told h, some z | .locked h, some z => (fun v => (some v, { t with stage := update t.stage τ .over })) <$> c.responds h z
    | _, _ => pure (none, t)
/-- The encryption of v for the attempt, as the least honest member forms it. It runs the evaluator on the block's streams. -/
def Kept.ctL (h : Kept Y) : S.Ct := S.ctL (S.lead h.x.set) T (S.eval T h.α) h.x.k h.c
/-- A member's noisy value at step k and the modulus m. Used in the proof alone. -/
def noisy (m : ℕ) (k : SmudgeStep) {n : ℕ} (x : Fin n → ZQ) (d : Fin n → ℤ) (i : Fin n) : ℤ :=
  roundGrid (bits (k.draw i)) (S.cut (k.draw i) m (x i)).1.2 (d i)
/-- Each honest member adds noise to its values v and rounds, and the results are added. Used in the proof alone. -/
def total (draw : (c : Draws) → Prog Q R c.Ans) (x : Moment) (m : ℕ) (k : SmudgeStep) {n : ℕ} (v : Party → Fin n → ZQ) :
    Prog Q R (Fin n → ℤ) :=
  (fun d => ∑ a, noisy S m k (v (S.hon x.set a)) (d a)) <$> each _ fun a => draw (x.who (S.hon x.set a), x.τ.2, .noise k n)
/-- The value at party j, modulo q, of the polynomial that is 1 at 0 and 0 at each party of bad. -/
def away (bad : Finset Party) (j : Party) : Fq := ∏ k ∈ bad, (1 - ((j.val + 1 : ℕ) : Fq) * ((k.val + 1 : ℕ) : Fq)⁻¹)
/-- Programs that call the signer with tokens and have no oracle of their own. -/
abbrev Below (E : Engine) := Prog (Sign.Tokens.Call ⊕ Empty) (Two (Sign.Tokens.Call.Reply E) Nothing)
/-- One call to the signer with tokens. -/
def below (x : Sign.Tokens.Call) : Below E (x.Reply E) := call (Sum.inl x)
end Graupel.Proof.Up.Tokens
