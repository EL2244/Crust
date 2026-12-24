import Graupel.Statement.Reductions.IdealGame
import Graupel.Statement.Reductions.Verdict
import Graupel.Turns.Whole.Statement.Rows
/-! # Graupel with tokens: one ideal signer with a token

Below the layers that turn the honest members' messages into sums, a caller talks to one ideal signer, which stands for
the least honest member of each crew. At the opening of w it draws a token. It adds the token to the lock, tests one reply
for each attempt, and shows z if the reply passes. The game tokens is a device of the proof.

The layer toTokens plays this signer over Graupel's ideal signer, which shows z only under a mask that its unlock string
opens. The layer asks for 3,840 more places of the lock, which hold each bit of that string 15 times, and shows them to
nobody. If a reply passes, it reads the string there and takes the mask off. If this fails, as on an attempt that is
shut, the layer raises a flag. -/
noncomputable section
/-- One symbol for each place of the lock. -/
abbrev Graupel.Proof.LockShare := Graupel.LockPlace → Graupel.Lock.Symbol
namespace Graupel.Proof.Sign.Tokens
open Classical Finset Function Common
open Graupel.Turns (Token Accepted lockLength)
open Graupel.Turns.Whole (ownPlaces)
open Graupel.Proof.Up.Held (Ends)

/-- A request for the lock of the attempt τ at the reported value l'. rest is the width of the last draw at each place,
which is at most 49 for 128 members, and u gives the offset at each place. The lock may turn out open or shut. -/
structure Shut where (τ : Name) (l' : Fin P4) (rest : ℝ) (u : ℕ → ℝ) (pos : 0 < rest) (narrow : rest ≤ 49)
/-- An oracle call, a request for blocks, the opening of w for the crew A whose least honest member is j, the lock, and
the test of a reply x. -/
inductive Call
  | ora (z : Top) | more (x : Batch) | moment (x : Open) (A : Finset Party) (j : Party) | lock (x : Shut)
  | test (τ : Name) (x : ℕ → ZMod 128)
/-- none is a refusal. A test gives z if the reply passes. -/
abbrev Call.Reply (E : Engine) : Call → Type
  | ora z => z.Ans E | more _ => Option Dig | moment .. => Option (Vec 6 Fq × Option (Fin P4))
  | lock _ => Option LockShare | test .. => Option (Option (Vec 5 Fq))
/-- Marks the calls of oracles. -/
def Call.isOra : Call → Bool | ora _ => true | _ => false
/-- What an opened attempt keeps: the crew, the member, its token, whether a reply was tested, and a value y. -/
structure Entry (Y : Type) where (A : Finset Party) (j : Party) (tk : Token #A) (tested : Bool) (y : Y)
variable {Y : Type}
/-- The offset at place π: that of the request, and 16 times the token at the member's own places, over 2 ^ 11. -/
def Entry.offset (e : Entry Y) (x : Shut) (π : ℕ) : ℝ := x.u π + 16 * ownPlaces e.A e.j e.tk π / 2 ^ 11
/-- The reply passes the test of the token. -/
def Entry.Passes (e : Entry Y) (x : ℕ → ZMod 128) : Prop := Accepted #e.A (fun i => x i) e.tk
/-- The first n values on the places of the lock, and 0 on the others. -/
def shown {m : ℕ} (n : ℕ) (y : Fin m → Lock.Symbol) : LockShare := fun π => if h : π.val < n ∧ π.val < m then y ⟨π, h.2⟩ else 0
variable (C : Caps) (E : Two.Sign.Engine)

/-- The answers of the signer with tokens, on Graupel's state of attempts. Used in the proof alone. -/
def answer (k : Holder × GeneratorSeed) : (x : Call) → (Tries E.Block × Unit) × (Name → Option (Entry (Vec 5 Fq))) →
    Prog Top (Top.Ans E) (x.Reply E × (Tries E.Block × Unit) × (Name → Option (Entry (Vec 5 Fq))))
  | .ora z, s => (·, s) <$> call z
  | .more x, (t, e) => (fun r => (r.1, r.2, e)) <$> (signing C E k).serve C k.1.pk (.more x) t
  | .moment x A j, (t, e) => (signing C E k).serve C k.1.pk (.use (.moment x)) t >>= fun r => r.1.elim (pure (none, t, e)) fun w =>
      (fun tk => (some w, r.2, update e x.τ (some ⟨A, j, tk, false, match r.2.1.stage x.τ with | .ready _ _ z => z | _ => 0⟩))) <$>
        sample (unif (Token #A))
  | .lock x, (t, e) => match t.1.stage x.τ, e x.τ with
    | .ready name a _, some o => if h : lockLength #o.A ≤ 10380 then do
        let m ← each 5 fun i => call (Sum.inl (Sum.inl (Sum.inr ⟨(x.τ, name), lockTag i x.l'⟩)))
        let y ← sample (placed C ⟨x.l', x.rest, lockLength #o.A, fun π => o.offset x π, x.pos, by omega⟩
          (Lock.mask m k.1.D (a.delta x.l') (a.rejected x.l')))
        pure (some (shown (lockLength #o.A) y), ({ t.1 with stage := update t.1.stage x.τ .over }, t.2), e)
      else pure (none, t, e)
    | _, _ => pure (none, t, e)
  | .test τ x, (t, e) => pure <| match e τ with
    | some o => if o.tested then (none, t, e) else
        (some (if o.Passes x then some o.y else none), t, update e τ (some { o with tested := true }))
    | none => (none, t, e)
/-- The game with one ideal signer with tokens, and the last step v. Used in the proof alone. -/
def tokens {α : Type} (v : Ends E α) : Game (Public E) (Call.Reply E) α :=
  .on (Top.dist E) ((fun r => (r.1, r.2, (Tries.start, ()), fun _ => none)) <$> Two.Sign.start E)
    (fun x s => (fun r => (r.1, s.1, r.2)) <$> answer C E s.1 x s.2) fun a s => v a s.1.1.pk s.2.1.1.mus

/-! ## The layer -/
/-- Bit t of a string, low bit first. -/
def bit (sd : Key) (t : ℕ) : ℕ := (∑ b, (sd b).val * 256 ^ b.val) / 2 ^ t % 2
/-- The string that 3,840 symbols hold. A symbol in [512, 1536) reads as 1, and 8 of 15 symbols decide a bit. -/
def decode (y : ℕ → Lock.Symbol) : Key := fun i => .ofNat 256 (∑ b ∈ range 8,
  if 8 ≤ #{r ∈ range 15 | 512 ≤ (y (15 * (8 * i + b) + r)).val ∧ (y (15 * (8 * i + b) + r)).val < 1536} then 2 ^ b else 0)
/-- The request below: the places of the lock with the token, and 3,840 more with the offset b / 2 for a bit b of the
string. -/
def Entry.close (o : Entry Y) (x : Shut) (h : lockLength #o.A ≤ 10380) : Close :=
  let n := lockLength #o.A
  ⟨x.τ, o.j, x.l', x.rest, n + 3840, fun sd π => if π.val < n then o.offset x π else bit sd ((π - n) / 15) / 2, x.pos, by omega⟩
/-- What the layer keeps of a lock: the symbols on the further places, and the masked z. -/
abbrev Spare := Option ((ℕ → Lock.Symbol) × Fine)
/-- The output that stands for the flag. Its commitment hash is empty, so the verifier refuses it. -/
def flag : Output := some ([], ⟨[], 0, fun _ => false⟩)
/-- **The signer with tokens, over Graupel's ideal signer.** Oracle calls, requests for blocks and openings go below. After
an opening that is granted the layer draws the token. It sends a request for the lock below as Entry.close, shows the
symbols on the places of the lock, and keeps the rest. If a reply passes the test, it decodes the string, reads the mask
by one oracle call, and subtracts it. If each value is then a multiple of 2 ^ 8, it shows the quotient as z. If not, or if
it holds no lock for the attempt, it raises the flag. It returns raised if the flag is up, and else the caller's output,
or none in place of the output flag. -/
def toTokens (raised : Output) : Layer (Public E) (Call.Reply E) Output (Public E) (Reply E) Output where
  σ := (Name → Option (Entry Spare)) × Bool
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := pure (i, fun _ => none, false)
  host
    | .ora z, s => .ask (.inl (.ora z)) fun v => .ret (v, s)
    | .more x, s => .ask (.inl (.more x)) fun v => .ret (v, s)
    | .moment x A j, (e, up) => .ask (.inl (.use (.moment x))) fun r => r.elim (pure (none, e, up)) fun w =>
        (fun tk => (some w, update e x.τ (some ⟨A, j, tk, false, none⟩), up)) <$> sample (unif (Token #A))
    | .lock x, (e, up) => match e x.τ with
      | some o => if h : lockLength #o.A ≤ 10380 then .ask (.inl (.use (.lock (o.close x h)))) fun r =>
          .ret (r.elim (none, e, up) fun y => (some (shown (lockLength #o.A) y.1), update e x.τ (some { o with
            y := some (fun t => if h : lockLength #o.A + t < lockLength #o.A + 3840 then y.1 ⟨_, h⟩ else 0, y.2) }), up))
        else pure (none, e, up)
      | none => pure (none, e, up)
    | .test τ x, (e, up) => match e τ with
      | some o => let e' := update e τ (some { o with tested := true })
        if o.tested then pure (none, e, up) else if ¬ o.Passes x then pure (some none, e', up) else
          o.y.elim (pure (some (some 0), e', true)) fun y =>
            .ask (.inl (.ora (.inl (.inl (.inl (.hide τ o.j (decode y.1))))))) fun (m : Fine) =>
              .ret (if ∀ i, ((y.2 - m) i).val % 2 ^ 8 = 0 then (some (some fun i => (((y.2 - m) i).val / 2 ^ 8 : ℕ)), e', up)
                else (some (some 0), e', true))
      | none => pure (none, e, up)
  last o s := pure (if s.2 then raised else if o = flag then none else o)
end Graupel.Proof.Sign.Tokens
