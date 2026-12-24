import Cost.Statement.Machine
import Aggregate.Statement
/-! # One proof with no digest, with counted reductions

`Aggregate.Flat` bounds a forger of the aggregate by the extraction error and by forgers of ML-DSA-65, and counts no work of
these forgers. Here each forger is a program of the step machine. The programs depend on the number of honest keys and on the
guessed key alone. They are fixed before the signature scheme, the proof system, the codes, the prices and the adversary.

A program makes the other keys, signs for them, passes on the requests for the guessed key, and answers the proof's hash on
demand from a table. It ends with the check and the extractor. The table, the record of signed messages and the choice of the
forged pair are code. A draw and five routines are lent, at the prices below. Three of them run `said`, which reads the adversary's
output. Their steps are trusted, and their text and memory are not counted. Memory is free and read at the cost of an address, and
a forger keeps each call of the hash. The adversary is classical, and its own work is not counted. -/
noncomputable section
namespace Aggregate.Forgers
open Classical Common Cost Cost.Val Form
open Cost.Data (code)

instance : Data Empty := ⟨Empty.elim⟩
variable {Γ : Scheme} [Inhabited Γ.Sig] (F : Form Γ (noDigest Γ.Sig)) [Unique F.Salt] (U : ℕ) {Y : Type}

/-! ## The adversary on the wire -/
/-- A request for a signature, a corruption, or a call of the proof's hash. -/
abbrev Move := (Fin U × Bytes) ⊕ Fin U ⊕ F.proof.In
@[inherit_doc Move] abbrev Reply : Move F U → Type :=
  Two (fun _ => Option Γ.Sig) (Two (fun _ => Γ.SK) fun _ => F.proof.Out)
/-- A player gets the honest keys and ends with a finite value in `Y`. -/
abbrev Player (Y : Type) := (Fin U → Γ.PK) → Prog (Move F U) (Reply F U) Y
variable {F U} (said : Y → F.Sub × F.proof.Pf)
/-- The call of the game that a move makes. -/
def Move.called : Move F U → F.Call U ⊕ F.proof.In
  | .inl x => .inl (.sign x.1 x.2) | .inr (.inl u) => .inl (.corrupt u) | .inr (.inr c) => .inr c
/-- The player as an adversary of the game. Each move is one call, and `said` reads the submission and the proof. -/
def rival (B : Player F U Y) : F.Adversary U := fun pk _ _ => said <$> (B pk).via fun
  | .inl x => call (Move.called (.inl x)) | .inr (.inl u) => call (Move.called (.inr (.inl u)))
  | .inr (.inr c) => call (Move.called (.inr (.inr c)))
/-- The move calls the hash. -/
def hashes : Move F U → Bool | .inr (.inr _) => true | _ => false
/-- The move asks for a signature under key `u`. -/
def asks (u : Fin U) : Move F U → Bool | .inl x => x.1 = u | _ => false
/-- On each path the calls that `o` marks have at most `t` bits together. -/
def Sends {Q α : Type} {R : Q → Type} [Data Q] (o : Q → Bool) : Prog Q R α → ℕ → Prop
  | .ret _, _ => True
  | .draw _ k, t => ∀ b, Sends o (k b) t
  | .ask x k, t => (o x).toNat * (code x).size ≤ t ∧ ∀ r, Sends o (k r) (t - (o x).toNat * (code x).size)
/-- The caps: `q` requests and corruptions, `k` requests under each key, `n` calls of the hash, `t` bits in all moves, `o` bits in
the output and `m` bits in requests. They range over keys and replies of any length. A player that stops at a long one loses nothing (`Witness.trimmed`). -/
structure Caps where (q k n t o m : ℕ)
variable [Data Γ.PK] [Data Γ.SK] [Data Γ.Sig] [Data F.proof.In] [Data F.proof.Out] [Data Y] [Nonempty Y] [Nonempty Γ.PK] [Nonempty Γ.SK]
@[inherit_doc Caps] def Capped (B : Player F U Y) (x : Caps) : Prop := ∀ pk, (B pk).Calls (!hashes ·) x.q ∧
  (B pk).Calls hashes x.n ∧ Sends (fun _ => true) (B pk) x.t ∧ Leaves (fun y => (code y).size ≤ x.o) (B pk) ∧
  (∀ u, (B pk).Calls (asks u) x.k) ∧ Sends (·.isLeft) (B pk) x.m

/-! ## The lent routines -/
/-- The statement, and the check, whose calls of the hash a program must answer itself. -/
def stated (y : Y) : F.Stmt := F.stmt (fun _ => ()) default (said y).1
@[inherit_doc stated] def check (y : Y) : Prog F.proof.In (fun _ => F.proof.Out) Prop :=
  (· ∧ F.admitted (fun _ => ()) [] (said y).1) <$> F.proof.verify (stated said y) (said y).2
variable (F) in
/-- The log that a table holds. A cell that is empty or holds no code is an input that was not called. -/
def logOf (t : Val) (c : F.proof.In) : Option F.proof.Out := let w := t.get (code c).path
  if w ≠ num 0 ∧ Codes F.proof.Out w.snd then some (decode w.snd) else none
/-- The message of a named pair with the signature that the extractor reads for it, or a fixed value if none is named. -/
def forged (y : Y) (e : Option (Γ.PK × Bytes)) (log : F.proof.In → Option F.proof.Out) : Bytes × Γ.Sig := e.elim default fun e =>
  (e.2, F.unpack e.1 e.2 (F.digest (said y).1 (F.proof.extract log (stated said y) (said y).2) e))
/-- The prices in steps. `bit` is paid for each bit that signing, the check, the list of pairs or the extractor gets from the
adversary, and `index` for each bit of the log. The list of pairs is priced as the check. A request to the signer below costs `request`, so its factor in a bound on
steps caps the number of requests. -/
structure Prices where (draw keygen sign check decode bit index request : ℕ)
/-- A uniform value of the hash (0), key generation (1), signing (2), the check (3), the pairs that a submission asserts (4)
and the extractor (5). -/
def library (p : Prices) : Library where
  law | 0, _ => (unif F.proof.Out).map code | _, _ => .pure (num 0)
  box | 1, v => boxed (fun _ : Unit => Γ.keygen) v | 2, v => boxed (fun x : Γ.SK × Bytes => Γ.sign x.1 x.2) v
      | 3, v => boxed (check said) v | 4, v => boxed (fun y => (pure (F.asserts (said y).1) : Closed _)) v
      | 5, v => boxed (fun z : Y × _ => (pure (forged said z.1 z.2 (logOf F v.snd)) : Closed _)) v.fst | _, _ => pure (num 0)
  fee | 0, _ => p.draw | 1, _ => p.keygen | 2, v => p.sign + p.bit * v.size | 3, v | 4, v => p.check + p.bit * v.size
      | _, v => p.decode + p.bit * v.fst.size + p.index * v.snd.size
  toll | .inl _ => p.request | .inr _ => 0
/-- Codes are one to one. Keys and signatures have at most `2^16` bits, and values of the hash at most `v`. The check makes at most
`c` calls of at most `s` bits, and the asserted pairs are parts of the output. -/
structure Fits (c s v : ℕ) : Prop where
  codes : (code (α := Γ.PK)).Injective ∧ (code (α := Γ.SK)).Injective ∧ (code (α := Γ.Sig)).Injective ∧
    (code (α := F.proof.In)).Injective ∧ (code (α := F.proof.Out)).Injective ∧ (code (α := Y)).Injective
  keys : Leaves (fun k => (code k).size ≤ 2 ^ 16) Γ.keygen
  signed : ∀ sk m, Leaves (fun o => (code o).size ≤ 2 ^ 16) (Γ.sign sk m)
  read : ∀ y e log, (code (forged said y e log).2).size ≤ 2 ^ 16
  values : v ≤ 2 ^ 16 ∧ ∀ y : F.proof.Out, (code y).size ≤ v
  calls : ∀ y, (check said y).Calls (fun _ => true) c
  cells : ∀ y, (check said y).Calls (fun x => s < (code x).size) 0
  pairs : ∀ y, (F.asserts (said y).1).length ≤ (code y).size ∧ ∀ e ∈ F.asserts (said y).1, (code e).size ≤ 2 * (code y).size + 1

/-! ## The programs and their steps -/
/-- The signer below. -/
abbrev Signs (Γ : Scheme) := Two (fun _ : Empty => Unit) fun _ : Bytes => Option Γ.Sig
instance : ∀ x, Nonempty (Reply F U x) | .inl _ => ⟨none⟩ | .inr (.inl _) => ‹_› | .inr (.inr _) => F.proof.inhabited
variable (p : Prices) (M : Reduction) (B : Player F U Y)
/-- The forger that `M` makes of the player. Each move goes to `M.host`. -/
def around : Γ.Forger (Bytes × Γ.Sig) := (M.layer (library said p) fun _ => false :
  Layer (Fin U → Γ.PK) (Reply F U) Y Γ.PK (Signs Γ) (Bytes × Γ.Sig)).run B
/-- Around the player, `M` takes at most `T` steps, on keys and signatures from below of at most `2^16` bits. -/
def Runs (T : ℕ) : Prop := M.Costs Γ.PK (Bytes × Γ.Sig) (Signs Γ) (library said p) (fun _ => false) (2 ^ 16) ((U + 1) * 2 ^ 17) B
  (2 ^ 16) T fun _ => True
/-- The steps for the keys, the moves to honest parties, the requests below, the calls of the hash by player and check, the bits of all calls, and
the end. The square pays for the search among the asserted pairs. -/
def steps (U c s v : ℕ) (x : Caps) : ℕ := (U + 1) * (p.keygen + 2 ^ 18 + 2 ^ 5 * U.size) +
  x.q * (p.sign + (p.bit + 1) * 2 ^ 17 + 2 ^ 3 * U.size) + x.k * p.request + (x.n + c) * (p.draw + p.index * (v + 3) + 2 ^ 8) +
  (x.t + c * s) * (4 * p.index + 8) + x.m * p.bit + (2 * p.check + p.decode + p.index + (x.o + 1) * (5 * p.bit + 2 ^ 4 * x.o + 2 ^ 18))

/-- **The forgers are short programs.** For each form with no digest, no registration and one salt, the forger of
`Aggregate.Flat` has the advantage of a program that takes the stated steps. -/
def Counted : Prop := ∀ U (u : Fin U), ∃ M : Reduction, M.size ≤ 2 ^ 11 + 2 ^ 4 * U.size ∧
  ∀ (Γ : Scheme) [Inhabited Γ.Sig] (F : Form Γ (noDigest Γ.Sig)) [Unique F.Salt] (Y : Type) (said : Y → F.Sub × F.proof.Pf)
    [Data Γ.PK] [Data Γ.SK] [Data Γ.Sig] [Data F.proof.In] [Data F.proof.Out] [Data Y] [Nonempty Y] [Nonempty Γ.PK] [Nonempty Γ.SK]
    c s v, Fits said c s v → ∀ p x (B : Player F U Y), Capped B x → Runs said p M B (steps p U c s v x) ∧
      Γ.euf .closed (around said p M B) = Γ.euf .closed (forger (rival said B).machine (fun _ => ()) (· = u) u)
end Aggregate.Forgers
