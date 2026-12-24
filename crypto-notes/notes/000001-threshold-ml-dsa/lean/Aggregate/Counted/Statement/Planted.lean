import Aggregate.Counted.Statement
import Aggregate.Statement.Lazy
/-! # Forms with a digest, with counted reductions

The forger, the testers and the player of `Aggregate.Lazy` are programs of the step machine. All run the adversary once among
the honest parties, keep the log of the proof's hash and the record of registrations, and make an entry of the digest's table
when it is read. They differ in what they call below, in how they make an entry and in what they give at the end (a `Role`).
The programs depend on the number of honest keys, the guessed key and the count of samples for an entry alone. The routines
of `library` are lent at the stated prices, and four of them run `said`. Their steps are trusted, and their text and memory are not
counted. Memory is free, and a program keeps each call of the hash and each entry. A registration answers with the salt alone: the rest of
its work is public and falls on the adversary. The trapdoor stands at the address of the
guessed key. The adversary is classical, and its own work is not counted. -/
noncomputable section
namespace Aggregate.Planted
open Classical Common Cost Cost.Val Form
open Cost.Data (code)
open Forgers (Sends Signs)

/-- A form with its planted table, the places that a submission names and a bound `most` on their count, the address of a key, the reading `said` of the
adversary's finite output, and codes. The claims hold for all codes that fit, with the same programs. -/
structure Setting where
  Γ : Scheme
  (Place Y : Type)
  [finite : Fintype Place]
  D : DigestScheme Place
  F : Form Γ D
  P : Lazy.Pointwise D
  names : F.Sub → List Place
  most : ℕ
  addr : Γ.PK → Place
  said : Y → F.Sub × F.proof.Pf
  [pk : Data Γ.PK] [sk : Data Γ.SK] [sig : Data Γ.Sig] [cell : Data F.proof.In] [value : Data F.proof.Out] [out : Data Y]
  [place : Data Place] [entry : Data D.Entry] [list : Data F.List'] [salt : Data F.Salt]
  [noSig : Inhabited Γ.Sig] [somePk : Nonempty Γ.PK] [someSk : Nonempty Γ.SK] [someOut : Nonempty Y]
attribute [instance] Setting.finite Setting.pk Setting.sk Setting.sig Setting.cell Setting.value Setting.out Setting.place
  Setting.entry Setting.list Setting.salt Setting.noSig Setting.somePk Setting.someSk Setting.someOut
variable (X : Setting) (U : ℕ)

/-! ## The adversary on the wire -/
/-- A request for a signature, a corruption, a registration, a read of the table, or a call of the proof's hash. -/
abbrev Move := (((Fin U × Bytes) ⊕ Fin U ⊕ X.F.List') ⊕ X.Place) ⊕ X.F.proof.In
@[inherit_doc Move] abbrev Reply : Move X U → Type := Two (Two (Two (fun _ => Option X.Γ.Sig)
  (Two (fun _ => X.Γ.SK) fun _ => X.F.Salt)) fun _ => X.D.Entry) fun _ => X.F.proof.Out
instance : ∀ x, Nonempty (Reply X U x)
  | .inl (.inl (.inl _)) => ⟨none⟩ | .inl (.inl (.inr (.inl _))) => X.someSk | .inl (.inl (.inr (.inr _))) => X.F.inhabited
  | .inl (.inr _) => X.D.inhabited | .inr _ => X.F.proof.inhabited
/-- A player gets the honest keys and the salt of the set-up, and ends with a finite value. -/
abbrev Player := (Fin U → X.Γ.PK) × X.F.Salt → Prog (Move X U) (Reply X U) X.Y
variable {X U}
/-- The call of the game that a move makes. -/
def Move.called : Move X U → (X.F.Call U ⊕ X.Place) ⊕ X.F.proof.In
  | .inl (.inl (.inl x)) => .inl (.inl (.sign x.1 x.2)) | .inl (.inl (.inr (.inl u))) => .inl (.inl (.corrupt u))
  | .inl (.inl (.inr (.inr l))) => .inl (.inl (.register l)) | .inl (.inr β) => .inl (.inr β) | .inr c => .inr c
/-- The player as an adversary that reads the table by calls. -/
def reader (B : Player X U) : Lazy.Reader X.F U := fun pk s => X.said <$> (B (pk, s)).via fun
  | .inl (.inl (.inl x)) => call (Move.called (.inl (.inl (.inl x))))
  | .inl (.inl (.inr (.inl u))) => call (Move.called (.inl (.inl (.inr (.inl u)))))
  | .inl (.inl (.inr (.inr l))) => call (Move.called (.inl (.inl (.inr (.inr l)))))
  | .inl (.inr β) => call (Move.called (.inl (.inr β))) | .inr c => call (Move.called (.inr c))
/-- The move asks for a signature, or for one under key `u`. -/
def signs : Move X U → Bool | .inl (.inl (.inl _)) => true | _ => false
@[inherit_doc signs]
def asks (u : Fin U) : Move X U → Bool | .inl (.inl (.inl x)) => x.1 = u | _ => false
/-- The caps: `q` requests and corruptions, `k` requests under each key, `r` reads, `n` calls of the hash, `t` bits in all moves, `o`
bits in the output, `g` registrations and calls of the salt hash, and `m` bits in requests. They range over keys and replies of any length. A player that stops at a long one loses nothing
(`Witness.trimmed`). -/
structure Caps where (q k r n t o g m : ℕ)
@[inherit_doc Caps] def Capped (B : Player X U) (x : Caps) : Prop := ∀ i, (B i).Calls (· matches .inl (.inl (.inl _)) | .inl (.inl (.inr (.inl _)))) x.q ∧
  (B i).Calls (· matches .inl (.inr _)) x.r ∧ (B i).Calls (·.isRight) x.n ∧ Sends (fun _ => true) (B i) x.t ∧
  Leaves (fun y => (code y).size ≤ x.o) (B i) ∧ (∀ u, (B i).Calls (asks u) x.k) ∧
  (B i).Calls (· matches .inl (.inl (.inr (.inr _)))) x.g ∧ Sends signs (B i) x.m

/-! ## Roles and lent routines -/
variable (X) in
/-- A reduction draws a seed once. For an entry it is told whether the place is the planted one, gets a value from below and
reads its own coins at that place. At the end it has the output, the forged pair if there is one, the salt, the seed, the
entries that the submission names and the log. -/
structure Role where
  (Seed Coins Got Out : Type) [finS : Fintype Seed] [someS : Nonempty Seed] [finC : Fintype Coins] [someC : Nonempty Coins]
  [seed : Data Seed] [coins : Data Coins] [got : Data Got] [out : Data Out] [someG : Nonempty Got] [someO : Nonempty Out]
  make : Seed × Prop × Got × Coins → X.D.Entry
  finish : X.Y × Option (X.Γ.PK × Bytes) × X.F.Salt × Seed → X.D.Table → (X.F.proof.In → Option X.F.proof.Out) → Out
attribute [instance] Role.finS Role.someS Role.finC Role.someC Role.seed Role.coins Role.got Role.out Role.someG Role.someO
variable (X) in
/-- The entries that a table holds, and junk elsewhere, as `Lazy.look` gives them. -/
def tableOf (t : Val) (β : X.Place) : X.D.Entry := let w := t.get (code β).path
  if w ≠ num 0 ∧ Codes X.D.Entry w.snd then decode w.snd else choice inferInstance
/-- The check, on the output, the salt, the entries and the record of registrations. -/
def check (y : X.Y × X.F.Salt) (T : X.D.Table) (lists : List (X.F.List' × X.F.Salt)) :
    Prog X.F.proof.In (fun _ => X.F.proof.Out) Prop :=
  (· ∧ X.F.admitted T lists (X.said y.1).1) <$> X.F.proof.verify (X.F.stmt T y.2 (X.said y.1).1) (X.said y.1).2
/-- The log that a table holds. -/
def logOf (X : Setting) (t : Val) (c : X.F.proof.In) : Option X.F.proof.Out := let w := t.get (code c).path
  if w ≠ num 0 ∧ Codes X.F.proof.Out w.snd then some (decode w.snd) else none
/-- The prices in steps, as in `Forgers.Prices`. `draw` is also the price of a salt, `entry` that of a seed, of the coins at a place and of
making one entry, and `request` that of each call below. The check pays `index` in place of `bit` for each bit of the record of registrations, and the test
whether a salt is hashed pays `index` for each bit of the list. -/
structure Prices extends Forgers.Prices where entry : ℕ
/-- A function as a routine on codes. -/
def plain {α β : Type} [Data α] [Data β] (f : α → β) := boxed fun a => (pure (f a) : Closed β)
variable (ρ : Role X) (p : Prices)
/-- A value of the hash (0), key generation (1), signing (2), the check (3), the asserted pairs (4), the end of the role (5), a
salt (6), a seed (7), coins (8), an entry (9), the named places (10), the address of a key (11) and the test whether a salt is
hashed (12). -/
def library : Library where
  law | 0, _ => (unif X.F.proof.Out).map code | 6, _ => (unif X.F.Salt).map code | 7, _ => (unif ρ.Seed).map code
      | 8, _ => (unif ρ.Coins).map code | _, _ => .pure (num 0)
  box | 1, v => boxed (fun _ : Unit => X.Γ.keygen) v | 2, v => boxed (fun x : X.Γ.SK × Bytes => X.Γ.sign x.1 x.2) v
      | 3, v => boxed (fun z : _ × _ => check z.1 (tableOf X v.fst.snd) z.2) (pair v.fst.fst v.snd)
      | 4, v => plain (fun y => X.F.asserts (X.said y).1) v
      | 5, v => plain (fun z => ρ.finish z (tableOf X v.fst.snd) (logOf X v.snd)) v.fst.fst
      | 9, v => plain ρ.make v | 10, v => plain (fun y => X.names (X.said y).1) v | 11, v => plain X.addr v
      | 12, v => plain X.F.hashed v | _, _ => pure (num 0)
  fee | 0, _ | 6, _ => p.draw | 1, _ => p.keygen | 2, v => p.sign + p.bit * v.size
      | 3, v => p.check + p.bit * v.fst.size + p.index * v.snd.size | 5, v => p.decode + p.bit * v.fst.size + p.index * v.snd.size
      | 7, _ | 8, _ | 9, _ => p.entry | 4, v | 10, v => p.check + p.bit * v.size | 12, v => p.index * v.size | _, v => p.bit * v.size
  toll | .inl _ => p.request | .inr _ => 0
/-- One to one, with codes of at most `κ` bits. -/
def Short (κ : ℕ) (α : Type) [Data α] : Prop := (code (α := α)).Injective ∧ ∀ a : α, (code a).size ≤ κ
variable (X) in
/-- Codes are one to one. Keys, signatures, places, entries and salts have at most `κ` bits, and values of the hash and salts at most
`v` too. The check makes at most `c` calls of at most `s` bits. Pairs are parts of the output, and a pair's place is the address of its key. -/
structure Setting.Fits (κ c s v : ℕ) : Prop where
  codes : (code (α := X.Γ.PK)).Injective ∧ (code (α := X.Γ.SK)).Injective ∧ (code (α := X.Γ.Sig)).Injective ∧
    (code (α := X.Y)).Injective ∧ (code (α := X.F.List')).Injective
  short : Short κ X.F.proof.Out ∧ Short κ X.Place ∧ Short κ X.D.Entry ∧ Short κ X.F.Salt ∧ (code (α := X.F.proof.In)).Injective
  values : (∀ y : X.F.proof.Out, (code y).size ≤ v) ∧ ∀ y : X.F.Salt, (code y).size ≤ v
  keys : Leaves (fun k => (code k).size ≤ κ) X.Γ.keygen
  signed : ∀ sk m, Leaves (fun o => (code o).size ≤ κ) (X.Γ.sign sk m)
  calls : ∀ y T l, (check (X := X) y T l).Calls (fun _ => true) c
  cells : ∀ y T l, (check (X := X) y T l).Calls (fun x => s < (code x).size) 0
  pairs : ∀ y, (X.F.asserts (X.said y).1).length ≤ (code y).size ∧
    ∀ e ∈ X.F.asserts (X.said y).1, (code e).size ≤ 2 * (code y).size + 1
  named : ∀ y, (X.names (X.said y).1).length ≤ X.most
  placed : ∀ o e, X.F.place o e = X.addr e.1
/-- The role's values fit too, and its output has at most `ω` bits beside those of the adversary's output and pair. -/
structure Role.Fits (κ ω : ℕ) : Prop where
  short : Short κ ρ.Seed ∧ Short κ ρ.Coins ∧ Short κ ρ.Got
  codes : (code (α := ρ.Out)).Injective
  ends : ∀ z T log, (code (ρ.finish z T log)).size ≤ (code z.1).size + (code z.2.1).size + ω

/-! ## The three roles -/
variable (X) in
/-- The witness that the extractor reads. -/
def witness (y : X.Y) (s : X.F.Salt) (T : X.D.Table) (log : X.F.proof.In → Option X.F.proof.Out) : X.F.proof.Wit :=
  X.F.proof.extract log (X.F.stmt T s (X.said y).1) (X.said y).2
/-- The entry, changed at the planted place. -/
def bumped (b : Prop) (x : X.D.Entry) : X.D.Entry := if b then X.P.bump x else x
variable (X) in
/-- The forger makes entries from its secret, and decodes the pair's signature with it. -/
def forger [Data X.P.Secret] [Data X.P.Coins] : Role X where
  Seed := X.P.Secret
  Coins := X.P.Coins
  Got := Unit
  Out := Bytes × X.Γ.Sig
  make z := bumped z.2.1 (X.P.make z.1 z.2.2.2)
  finish z T log := z.2.1.elim default fun e =>
    (e.2, decoded (X.P.trapdoor z.2.2.2) T (X.said z.1).1 (witness X z.1 z.2.2.1 T log) e)
open Digest.Family in
/-- A test on streams as a test on matrices, which `write` writes over streams of its own. -/
def rewritten {p : Params} (write : X.D.Entry → KeyMatrix p → X.D.Entry) (test : Prog X.Place (fun _ => X.D.Entry) Prop) :
    Prog X.Place (fun _ => KeyMatrix p) Prop := aside (fun _ : X.Place => unif X.D.Entry) (test.via fun β => do
  let G ← call (R := Two _ _) (.inl β); pure (write (← call (R := Two _ _) (.inr β)) G))
open Digest.Family in
/-- Tester `r` gets one sample for each column, as `Lazy.mix` does, and says whether there is a pair and `good` holds. -/
def tester {p : Params} [Data (RP p)] (write : X.D.Entry → KeyMatrix p → X.D.Entry) (good : X.F.Stmt → X.F.proof.Wit → Prop)
    (r : Fin p.width) : Role X where
  Seed := Fin p.width → Secret p
  Coins := (Fin p.width → Fin p.width → Coins p p.ηE × RP p) × X.D.Entry
  Got := Fin p.width → (Fin p.rank → RP p) × RP p
  Out := Prop
  make z := bumped z.2.1 (write z.2.2.2.2 (stack p (fun c => (z.2.2.1 c).1) fun r' c =>
    if r' < r then lwe p (z.1 r') (z.2.2.1 c).1 (z.2.2.2.1 r' c).1 else if r' = r then (z.2.2.1 c).2 else (z.2.2.2.1 r' c).2))
  finish z T log := z.2.1.isSome ∧ good (X.F.stmt T z.2.2.1 (X.said z.1).1) (witness X z.1 z.2.2.1 T log)
/-- The player gets entries from its challenger, and hands over the witness in the finite form `shown`. -/
def player {W : Type} [Data W] (shown : X.F.proof.Wit → W) : Role X where
  Seed := Unit
  Coins := Unit
  Got := X.D.Entry
  Out := Option (X.Y × W × X.Γ.PK × Bytes)
  make z := z.2.2.1
  finish z T log := z.2.1.map fun e => (z.1, shown (witness X z.1 z.2.2.1 T log), e)

/-! ## The programs and their steps -/
variable {I Q : Type} (R : Q → Type) [Data I] [Data Q] [∀ x, Data (R x)] (M : Reduction) (B : Player X U)
/-- The program that `M` makes of the player. Each move goes to `M.host`. -/
def around : I → Prog Q R ρ.Out := (M.layer (library ρ p) fun _ => false :
  Layer ((Fin U → X.Γ.PK) × X.F.Salt) (Reply X U) X.Y I R ρ.Out).run B
variable (I) in
/-- Around the player, `M` takes at most `T` steps, on inputs of at most `ι` bits and replies from below of at most `κ` bits. -/
def Runs (ι κ T : ℕ) : Prop := M.Costs I ρ.Out R (library ρ p) (fun _ => false) κ ((U + 2) * (κ + 1)) B ι T fun _ => True
/-- The steps for the keys, the moves to honest parties with `a` calls below, the entries at `m` calls below each (those that are read and the `L` that
the submission names), the calls of the hash and the registrations, the bits of all calls, and the end. -/
def steps (U κ c s v ω m L a : ℕ) (x : Caps) : ℕ := (U + 2) * (p.keygen + p.entry + p.draw + (p.bit + 2) * κ + 2 ^ 11 + 2 ^ 6 * U.size) +
  x.q * (p.sign + p.bit * (κ + 1) + 2 ^ 3 * U.size + 2 ^ 8) + a * p.request +
  (x.r + L) * (m * (p.request + κ + 2 ^ 8 * m) + 2 * p.entry + 4 * κ + 2 ^ 9) + L * ((10 * p.bit + 4) * (κ + 1) + L.size) +
  (x.n + x.g + c) * (p.draw + p.index * (v + 3) + 2 ^ 8) + (x.t + c * s) * (4 * p.index + 8) + x.m * p.bit +
  (3 * p.check + p.decode + 2 * p.index + 4 * p.bit * (κ + 2) + ω + (x.o + 1) * (8 * p.bit + 2 ^ 4 * x.o + κ + 2 ^ 9))

/-- **The forger** has the advantage of a short program, which calls the signer alone. -/
def Forger : Prop := ∀ U (u : Fin U), ∃ M : Reduction, M.size ≤ 2 ^ 12 + 2 ^ 5 * U.size ∧
  ∀ (X : Setting) [Data X.P.Secret] [Data X.P.Coins] κ c s v ω, X.Fits κ c s v → (forger X).Fits κ ω → ∀ p x (B : Player X U), Capped B x →
    Runs (forger X) p X.Γ.PK (Signs X.Γ) M B κ κ (steps p U κ c s v ω 0 X.most x.k x) ∧ X.Γ.euf .closed (around (forger X) p (Signs X.Γ) M B) =
      X.Γ.euf .closed (Lazy.forger X.P X.names (reader B) (fun pk => X.addr (pk u)) (· = u) u)
open Digest.Family in
/-- **Each tester** has the advantage against Module-LWE of a short program, which asks for `m` samples for an entry. -/
def Tester : Prop := ∀ U (u : Fin U) m, ∃ M : Reduction, M.size ≤ 2 ^ 12 + 2 ^ 5 * (U.size + m.size) ∧
  ∀ (X : Setting) (q : Params) [Data (RP q)] write good (r : Fin q.width) κ c s v ω, q.width = m → X.Fits κ c s v →
    (tester (X := X) write good r).Fits κ ω → ∀ p x (B : Player X U), Capped B x →
    let R := fun _ : X.Place × Fin q.width => (Fin q.rank → RP q) × RP q
    Runs (tester write good r) p Unit R M B 1 κ (steps p U κ c s v ω m X.most 0 x) ∧ Lazy.lwe q (around (tester write good r) p R M B ()) =
      Lazy.lwe q (Lazy.mix q r (rewritten write (Lazy.tester X.P X.names (reader B) (fun pk => X.addr (pk u)) (· = u) good)))
/-- Key pairs of at most `κ` bits, as key generation gives them. -/
abbrev Keys (X : Setting) (U κ : ℕ) := {k : Fin U → X.Γ.PK × X.Γ.SK // ∀ i, (code (k i)).size ≤ κ}
instance {κ : ℕ} : Data (Keys X U κ) := ⟨fun k => code k.1⟩
/-- **The player** of the inner game makes the keys and names the address of key `u`. It then runs a short program on these keys
and the challenger's salt, which asks for salts and entries. `back` undoes `shown` on extracted witnesses. -/
def Plays : Prop := ∀ U (u : Fin U), ∃ M : Reduction, M.size ≤ 2 ^ 12 + 2 ^ 5 * U.size ∧
  ∀ (X : Setting) (W : Type) [Data W] (shown : X.F.proof.Wit → W) (back : W → X.F.proof.Wit) κ c s v ω, X.Fits κ c s v →
    (player shown).Fits κ ω → (∀ y s T log, back (shown (witness X y s T log)) = witness X y s T log) →
    ∀ p x (B : Player X U), Capped B x → let R := Two (fun _ : X.F.List' => X.F.Salt) fun _ : X.Place => X.D.Entry
    Runs (player shown) p (Keys X U κ × X.F.Salt) R M B ((U + 2) * (κ + 1)) κ (steps p U κ c s v ω 1 X.most x.g x) ∧
    inner ⟨_, do let keys ← each U fun _ => X.Γ.keygen; pure (X.addr (keys u).1, keys), fun keys _ T s₀ =>
      if h : ∀ i, (code (keys i)).size ≤ κ then (Option.map fun z => ⟨(X.said z.1).1, back z.2.1, z.2.2⟩) <$>
        (around (player shown) p R M B ((⟨keys, h⟩ : Keys X U κ), s₀)).via (Lazy.given T) else pure none⟩ =
      inner (Lazy.player X.names (reader B) (fun pk => X.addr (pk u)) (· = u))
end Aggregate.Planted
