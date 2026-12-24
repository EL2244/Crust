import Refine.Nunatak.Statement.JoinedLateLink
import Nunatak.Engine.Keygen.Statement.Signed
/-!
# From key generation with signed replies to a signature

The game of Statement.JoinedBound, with a real signature in place of the ideal authentication of round 1. The caller of each honest
party holds one lasting pair of keys of a scheme Γ. The adversary reads both public keys and gives the corrupt party's key, and new
takes the bytes of the three. A caller signs each reply of round 1 whole. In round 2 the adversary gives any bytes and signature in
the other honest party's name, and the caller passes the bytes to checked if the signature verifies. Otherwise checked takes no
bytes in their place, and refuses. So no link of key generation is ideal here. The keys serve other ends too. A caller signs any
string that does not start with the label of a reply and its own number, which covers replies under another number in another
group. It also signs *abroad* a reply under its own number whose digest hashes any bytes that do not start as the input of a generation under
this list of keys, as for an import or another group. A win is a win of Statement.JoinedBound's game, in which a pass is noted on
the first run that sent the bytes, or a pass of checked on bytes that no run sent.

**The reductions.** stripped holds the signing keys, runs the adversary once, and names the run that sent the bytes in their place.
toEuf j plays the game on the code once, with the challenge key as party j's, and outputs the forged reply. finder plays it too, and
outputs two strings with one digest.

**The claims.** Carried: a win costs the mean, over the signing keys, of stripped's chance in Statement.JoinedBound's game, and three
new terms for any number of runs: EUF-CMA for each honest key, and the chance that bytes hashed abroad and other bytes that an
instance hashed have one digest, which Finds takes to the collision game of the hash. Counted carries the counts over, and bounds
the calls of each forger's signer. Secure adds that stripped meets the bounds of Statement.JoinedLateLink under all keys. So the sizes
are those of that file and of JoinedLate, where **at the solvers' work the bound passes 1** at 2^128 calls, and a collision is paid
four times in all. One number comes from a bound that holds under all signing keys that can be drawn (Uniform). By hand, a forger
or finder does the work of one run of the game, and finder then hashes each pair of a string from abroad, of any length, and one
of 3 n inputs. At a birthday price the fourth collision stays under 2^-198 at 2^157 bytes, and the two terms of EUF-CMA are priced as
the scheme is.

**Limits.** The callers are not in the crate: this file writes them. tests/common/links.rs plays them with ML-DSA-87 under one
context, which is such a scheme (Witness/JoinedSignedLinks), and uses of its keys under other contexts or on hashed messages are
then outside the game. The scheme is any triple of programs that call no oracle of the game, with a verifier that draws nothing, and
its public keys have any writing as bytes. No claim gives the three new terms a number. They are not advantages of one program
each, but means over the game's tables of non-uniform ones: a forger or finder holds whole tables, runs the crate's calls on them,
and takes the key of the hand-over by choice, where a program would add the pieces of the shares. The solvers under stripped hold
the signing keys as advice. No claim counts steps, or the bytes of the other strings that are signed. One list of keys serves all
runs of the game. The adversary picks the corrupt party's key from the honest keys before any call, and runs under another list
count as abroad, with no guarantee. So the right side is that of Nunatak.Whole.Late, and the claims of
Nunatak.Whole.Signed on keys that change from run to run, on a digest that is a random oracle, on how recent a reply is and on
the wider win do not reach the code. A list whose keys are empty, equal or of 2^30 bytes or more plays no run, and bind refuses the first two kinds. If
two runs send the same reply, a pair with the later one may not count. The corrupt party's reply is taken with no test of a
signature, which only helps the adversary. Signed bytes of 2^30 or more count as not signed. Signing keys and the signers' coins do
not leak, the parties hold each other's true public keys, and MACs in place of signatures are left out. The corrupt party's key enters the
digest of each own seed, which is a stand-in with no term. All other limits are those of Statement.JoinedBound and JoinedLate.
-/
noncomputable section
namespace Refine.Nunatak.Joined.Signed
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function MeasureTheory
open _root_.Nunatak.Engine (B32)
open _root_.Nunatak.Engine.Keygen (Call Str32 third)
open _root_.Nunatak.Engine.Keygen.Signed (Scheme shut two)
open _root_.Nunatak.Whole (corrupt)
open _root_.Nunatak.Whole.Bound (pairAt)
open Refine.Nunatak.Keygen (kem field read64 str64 headOf runInput roleByte identityKeys)
open Refine.Nunatak.Keygen.Bound (hashed noted)
open Refine.Nunatak.Keygen.Linked (Identity Keyed called)
open Refine.Nunatak.Joined.Bound (named Counts LateBounds oneKey)
open Refine.Nunatak.Wire (world)
open Refine.Nunatak.Batch (the)
open Refine.Nunatak.Code (Output wins)

/-- A call on the runs of key generation, or on the callers' signers. -/
inductive Run (B : Keygen.Hashes) (Γ : Scheme)
  | start (roles : Roles)
  /-- The input z, and in round 2 any bytes with a signature in the other honest party's name. -/
  | deliver (k : ℕ) (i : Party) (z : Bytes) (signed : Option (Bytes × Γ.Sig))
  | oracle (z : Call field (kem B))
  | opens (k : ℕ) (i : Party)
  /-- A signature of party i on a string that does not start with the label of a reply and the number i. -/
  | other (i : Party) (m : Bytes)
  /-- A signature of party i on a reply with the digest of x, which does not start as the input of a generation under this list of keys. -/
  | abroad (i : Party) (x cts : Bytes)
variable {B : Keygen.Hashes} {Γ : Scheme}
abbrev Run.Reply : Run B Γ → Type
  | .start _ => Unit
  | .deliver .. => Option (Bytes × Option Γ.Sig)
  | .oracle z => z.Reply
  | .opens k i => (Bound.Run.opens (B := B) k i).Reply
  | .other .. | .abroad .. => Option Γ.Sig
abbrev Second (B : Keygen.Hashes) (Γ : Scheme) := Prog (Run B Γ ⊕ Whole.Move) (Two Run.Reply Whole.Move.Reply)
structure Stages (B : Keygen.Hashes) (Γ : Scheme) where
  (σ : Type) (first : Prog (Run B Γ) Run.Reply (ℕ × σ)) (rest : σ → Key → Bool → Second B Γ Output)
/-- An adversary reads the honest parties' public keys, and gives the bytes of the corrupt party's key and its two stages. -/
abbrev Adversary (B : Keygen.Hashes) (Γ : Scheme) := (Party → Γ.PK) → alloc.vec.Vec U8 × Stages B Γ

/-! ## The game -/

/-- The runs, the inputs whose digests were signed abroad, and the first forged reply with its sender and signature. -/
structure State (B : Keygen.Hashes) (Γ : Scheme) where
  (w : Keygen.Bound.World B) (abroad : List Bytes) (forged : Option (Party × Bytes × Γ.Sig))
/-- A program that asks for a party's signature on a string. -/
abbrev Signing (Γ : Scheme) := Prog (Party × Bytes) fun _ => Option Γ.Sig
def sign (i : Party) (m : Bytes) : Signing Γ (Option Γ.Sig) := call (i, m)
/-- The start of each reply of party i. -/
def label (i : Party) : Bytes := ascii "nunatak/keygen-bound" ++ [.ofNat 256 i]
/-- The bytes x start as the input of a generation's digest under these keys. -/
def Home (keys : Identity) (x : Bytes) : Prop := ∃ ρ, runInput (roleByte ρ) (identityKeys keys) (fun _ => []) <+: x
variable (B) in
/-- The reply that is signed abroad. -/
def lent (i : Party) (x cts : Bytes) : Bytes := headOf i (str64 (read64 (B.sha x))) ++ cts
/-- The bytes that the caller takes: those whose signature verifies under pk. -/
def taken (pk : Γ.PK) : Option (Bytes × Γ.Sig) → Prog Empty (fun _ => Unit) (Option Bytes)
  | none => pure none
  | some m => (fun v : Prop => if v ∧ m.1.length < 2 ^ 30 then some m.1 else none) <$> Γ.verify pk m.1 m.2
variable (C : Keygen.Linked.Outside B) (D : Whole.Outside) (T : Keygen.Game.Tables B × Whole.Tables) (c : Party) (pk : Party → Γ.PK)
  (keys : Identity)
/-- A delivery to the live instance x of party i in run k, whose table is t. The caller gives checked the bytes that it took, or
none, and signs a reply of round 1 whole. -/
def deliver (s : State B Γ) (k : ℕ) (t : Keygen.Bound.Table B) (i : Party) (x : nunatak.keygen.Keygen) (z : Bytes)
    (signed : Option (Bytes × Γ.Sig)) : Signing Γ (Option (Bytes × Option Γ.Sig) × State B Γ) := do
  let y ← shut (taken (pk (third i c)) signed)
  let src := y.bind fun y => s.w.runs.findIdx? fun u => u.sent 1 (third i c) = some y
  match called c C T.1 keys t.toLinked i x z (y.getD []) with
  | none => pure (none, { s with w := { s.w with broke := true } })
  | some (o, u) => do
    let σ ← if x.step.val = 1 then o.elim (pure none) (sign i) else pure none
    pure (o.map (·, σ), { s with
      w := { s.w with runs := s.w.runs.set k ⟨u, noted c (s.w.runs.map (·.note)) t.note i x.step.val z src o⟩ }
      forged := if x.step.val = 2 ∧ o.isSome ∧ src = none then signed.map (third i c, ·) else none })
/-- The runs on the code with their callers. After a forged reply the game is won, and they answer nothing more. -/
def runs (closed : ℕ → Party → Prop) : (m : Run B Γ) → State B Γ → Signing Γ (m.Reply × State B Γ)
  | .start ρ, s => if s.forged.isSome then pure ((), s) else
      (fun r => ((), { s with w := r.2 })) <$> shut (Bound.runs C T c keys closed (.start ρ) s.w)
  | .deliver k i z signed, s => match s.w.runs[k]? with
    | none => pure (none, s)
    | some t => match t.phase i with
      | .live x => if s.forged.isSome ∨ i = c ∨ 2 ^ 30 ≤ z.length then pure (none, s) else deliver C T c pk keys s k t i x z signed
      | _ => pure (none, s)
  | .oracle z, s => pure (T.1 z, s)
  | .opens k i, s => if s.forged.isSome then pure (none, s) else
      (fun r => (r.1, { s with w := r.2 })) <$> shut (Bound.runs C T c keys closed (.opens k i) s.w)
  | .other i m, s => if s.forged.isSome ∨ i = c ∨ label i <+: m then pure (none, s) else (·, s) <$> sign i m
  | .abroad i x cts, s => if s.forged.isSome ∨ i = c ∨ Home keys x then pure (none, s) else
      (·, { s with abroad := x :: s.abroad }) <$> sign i (lent B i x cts)
/-- The game of Statement.JoinedBound on these runs: whether the adversary won there, and the last state. -/
def play (J : Set ℕ) (strong : Bool) (A : Stages B Γ) : Signing Γ (Prop × State B Γ) := do
  let ((k, x), s) ← A.first.serve (runs C T c pk keys fun _ _ => False) ⟨⟨[], false⟩, [], none⟩
  if ¬ Counts c J (k, True) (s.w.runs.map (·.note)) then pure (s.w.broke = true, s) else
  match kept s.w.plain (pairAt c k (c + 1)) (c + 1), kept s.w.plain (pairAt c k (c + 2)) (c + 2) with
  | some u, some v => match the (OneKey c u v) with
    | none => pure (True, s)
    | some K => do
      let (o, s, b) ← (A.rest x (K.a, image K.a.2 K.s) true).serve (fun
        | .inl m, s => (fun r => (r.1, r.2, s.2)) <$> runs C T c pk keys (named c k) m s.1
        | .inr m, s => (fun r => (r.1, s.1, r.2)) <$> shut (Whole.host D T.2 (corrupt c) K m s.2)) (s, handOver c u v)
      pure (s.w.broke = true ∨ wins (corrupt c) K strong o b, s)
  | some y, none | none, some y => match the (Names y) with
    | none => pure (True, s)
    | some key => do
      let (o, s) ← (A.rest x key false).serve (fun
        | .inl m, s => runs C T c pk keys (named c k) m s
        | .inr m, s => pure (lonely T m, s)) s
      pure (s.w.broke = true ∨ mldsa.verify.verify_internal .MlDsa65 y.pk.deref o.msg o.sig ≠ ok false, s)
  | none, none => pure (s.w.broke = true, s)
variable (enc : Γ.PK → alloc.vec.Vec U8)
/-- The list of keys that new takes: the bytes of the honest parties' public keys, and own for the corrupt party. -/
def identity (own : alloc.vec.Vec U8) : Identity :=
  let key (p : Party) := if p = c then own else enc (pk p)
  Array.make 3#usize [key 0, key 1, key 2]
/-- The game on the public keys pk. A list whose keys are not distinct, short and nonempty plays no run. -/
def onKeys (J : Set ℕ) (strong : Bool) (A : Adversary B Γ) : Signing Γ (Prop × Identity × State B Γ) :=
  let keys := identity c pk enc (A pk).1
  if Keyed keys then (fun r => (r.1, keys, r.2)) <$> play C D T c pk keys J strong (A pk).2
  else pure (False, keys, ⟨⟨[], false⟩, [], none⟩)
/-- The honest parties' lasting pairs of keys. -/
abbrev pairsOf (Γ : Scheme) (c : Party) : world.Prog (Party → Γ.PK × Γ.SK) := Nunatak.Engine.Keygen.Signed.keys c
/-- The keys are drawn, and each caller signs under its own. -/
def game (J : Set ℕ) (strong : Bool) (A : Adversary B Γ) : world.Prog (Prop × Identity × State B Γ) := do
  let ks ← pairsOf Γ c
  (onKeys C D T c (fun i => (ks i).1) enc J strong A).via fun y => Γ.sign (ks y.1).2 y.2
/-- The mean from above over uniform tables. -/
def above (f : Keygen.Game.Tables B × Whole.Tables → ℝ) : ℝ :=
  (⨅ (u : Keygen.Game.Tables B × Whole.Tables → ENNReal) (_ : Measurable u) (_ : ∀ T, .ofReal (f T) ≤ u T),
    ∫⁻ T, u T ∂(Measure.infinitePi fun z => (Call.law z).toMeasure).prod Whole.uniform).toReal
/-- **The chance of a win**: a win of Statement.JoinedBound's game, or a pass of checked on a reply that no run sent. -/
def chance (J : Set ℕ) (strong : Bool) (A : Adversary B Γ) : ℝ :=
  above fun T => world.Pr ((fun r => r.1 ∨ r.2.2.forged.isSome) <$> game C D T c enc J strong A)
/-- The chance that bytes hashed abroad and other bytes that an instance hashed have one digest. -/
def clash (J : Set ℕ) (strong : Bool) (A : Adversary B Γ) : ℝ :=
  above fun T => world.Pr ((fun r => ∃ x ∈ r.2.2.abroad, ∃ t ∈ r.2.2.w.runs, ∃ i, (t.note.digest i).isSome ∧
    x ≠ hashed B r.2.1 t.note i ∧ read64 (B.sha x) = read64 (B.sha (hashed B r.2.1 t.note i))) <$> game C D T c enc J strong A)

/-! ## The reductions -/

/-- **The forger against party j's key.** It draws the other honest party's keys, plays the game on the code once with the tables T,
asks its signer for party j's signatures, and outputs the forged reply. -/
def toEuf [Nonempty Γ.Sig] (J : Set ℕ) (strong : Bool) (j : Party) (A : Adversary B Γ) : Γ.Forger (Bytes × Γ.Sig) := fun key => do
  let k ← shut Γ.keygen
  let r ← (onKeys C D T c (if j = c + 1 then two c key k.1 else two c k.1 key) enc J strong A).via fun y =>
    if y.1 = j then call (R := Two (fun _ : Empty => Unit) fun _ : Bytes => Option Γ.Sig) (.inr y.2) else shut (Γ.sign k.2 y.2)
  pure (r.2.2.forged.elim ([], Classical.arbitrary _) (·.2))
/-- The two terms of EUF-CMA, each as a mean over the tables. -/
def forgeries [Nonempty Γ.Sig] (J : Set ℕ) (strong : Bool) (A : Adversary B Γ) : ℝ :=
  above (fun T => Γ.euf .closed (toEuf C D T c enc J strong (c + 1) A)) +
    above fun T => Γ.euf .closed (toEuf C D T c enc J strong (c + 2) A)
variable (B) in
/-- The first bytes hashed abroad and other bytes of an instance that have one digest, or two empty strings. -/
def colliding (r : Prop × Identity × State B Γ) : Bytes × Bytes :=
  ((r.2.2.abroad ×ˢ r.2.2.w.runs.flatMap fun t => (List.finRange 3).map fun i => hashed B r.2.1 t.note i).find?
    fun y => y.1 ≠ y.2 ∧ read64 (B.sha y.1) = read64 (B.sha y.2)).getD ([], [])
/-- **The finder of collisions.** -/
def finder (J : Set ℕ) (strong : Bool) (A : Adversary B Γ) : world.Prog (Bytes × Bytes) := colliding B <$> game C D T c enc J strong A
/-- What the layer keeps of a run: for each party, the rounds that it has answered and its reply of round 1. -/
structure Memo where (stage : Party → ℕ) (said : Party → Option Bytes)
variable (ks : Party → Γ.PK × Γ.SK)
/-- The callers' part, over the calls of Statement.JoinedBound. It names the first run that sent the bytes taken. -/
def layer : (m : Run B Γ) → List Memo → Prog (Bound.Run B) Bound.Run.Reply (m.Reply × List Memo)
  | .start ρ, N => do call (R := Bound.Run.Reply) (.start ρ); pure ((), N ++ [⟨fun _ => 0, fun _ => none⟩])
  | .deliver k i z signed, N => match N[k]? with
    | none => pure (none, N)
    | some n => do
      let y ← shut (taken (ks (third i c)).1 signed)
      let src := y.bind fun y => N.findIdx? fun n' => n'.said (third i c) = some y
      match ← call (R := Bound.Run.Reply) (.deliver k i z src) with
      | none => pure (none, N)
      | some o => do
        let σ ← if n.stage i = 1 then shut (Γ.sign (ks i).2 o) else pure none
        pure (some (o, σ), N.set k ⟨update n.stage i (n.stage i + 1), if n.stage i = 1 then update n.said i (some o) else n.said⟩)
  | .oracle z, N => (·, N) <$> call (R := Bound.Run.Reply) (.oracle z)
  | .opens k i, N => (·, N) <$> call (R := Bound.Run.Reply) (.opens k i)
  | .other i m, N => if i = c ∨ label i <+: m then pure (none, N) else (·, N) <$> shut (Γ.sign (ks i).2 m)
  | .abroad i x cts, N => if i = c ∨ Home keys x then pure (none, N) else (·, N) <$> shut (Γ.sign (ks i).2 (lent B i x cts))
/-- **The adversary of Statement.JoinedBound.** It holds the signing keys and runs both stages once over layer. -/
def stripped (A : Stages B Γ) : Bound.Adversary B where
  σ := A.σ × List Memo
  first := (fun r => (r.1.1, r.1.2, r.2)) <$> A.first.serve (layer c keys ks) []
  rest x key both := let R := Two (Bound.Run.Reply (B := B)) Whole.Move.Reply
    Prod.fst <$> (A.rest x.1 key both).serve (fun
      | .inl m, N => (layer c keys ks m N).via fun y => call (R := R) (.inl y)
      | .inr m, N => (·, N) <$> call (R := R) (.inr m)) x.2
/-- The mean over the signing keys of the chance of stripped in the game of Statement.JoinedBound. -/
def unsigned (J : Set ℕ) (strong : Bool) (A : Adversary B Γ) : ℝ :=
  (mean (world.env.law (pairsOf Γ c)) fun ks =>
    let pk (i : Party) := (ks i).1
    let keys := identity c pk enc (A pk).1
    if Keyed keys then .ofReal (Bound.chance C D c keys J strong (stripped c keys ks (A pk).2)) else 0).toReal

/-! ## The claims -/

/-- **A win with signed replies is a win with ideal ones**, a forgery against the scheme, or a collision with a digest from abroad. -/
def Carried : Prop := Words64 → ∀ (_ : Keygen.Game.Coded) (B : Keygen.Hashes) (Γ : Scheme) [Nonempty Γ.Sig] (C : Keygen.Linked.Outside B)
  (D : Whole.Outside) (F : Prf B) (c : Party) (enc : Γ.PK → alloc.vec.Vec U8) (J : Set ℕ) (strong : Bool) (A : Adversary B Γ),
  Keygen.Game.Takes B → Keygen.Game.Expands B F → (∀ pk m σ, NoDraw (Γ.verify pk m σ)) →
  chance C D c enc J strong A ≤ unsigned C D c enc J strong A + forgeries C D c enc J strong A + clash C D c enc J strong A
/-- **The clash is a collision that finder outputs.** -/
def Finds : Prop := ∀ (B : Keygen.Hashes) (Γ : Scheme) (C : Keygen.Linked.Outside B) (D : Whole.Outside) (c : Party)
  (enc : Γ.PK → alloc.vec.Vec U8) (J : Set ℕ) (strong : Bool) (A : Adversary B Γ), clash C D c enc J strong A ≤
    above fun T => collision world.env (fun x => pure (read64 (B.sha x))) (finder C D T c enc J strong A)
/-- A bound on stripped under all signing keys that can be drawn bounds the mean. -/
def Uniform : Prop := ∀ (B : Keygen.Hashes) (Γ : Scheme) (C : Keygen.Linked.Outside B) (D : Whole.Outside) (c : Party)
  (enc : Γ.PK → alloc.vec.Vec U8) (J : Set ℕ) (strong : Bool) (A : Adversary B Γ) (ε : ℝ), 0 ≤ ε →
  (∀ ks ∈ (world.env.law (pairsOf Γ c)).support, let pk (i : Party) := (ks i).1
    let keys := identity c pk enc (A pk).1
    Keyed keys → Bound.chance C D c keys J strong (stripped c keys ks (A pk).2) ≤ ε) → unsigned C D c enc J strong A ≤ ε
def Stages.Short (A : Stages B Γ) : Prop :=
  ∀ x key both, (A.rest x key both).Calls (Sum.elim (fun _ => false) Whole.Move.calls) (2 ^ 20 - 1)
/-- The counts of Statement.JoinedBound, and at most s deliveries and other asks to sign over both stages. -/
structure Stages.Makes (A : Stages B Γ) (n₁ n d r m b o s : ℕ) : Prop where
  starts : A.first.Calls (· matches .start _) n₁
  keys : ∀ key both, let p : Second B Γ Output := do
      let (_, x) ← A.first.via fun y => call (R := Two Run.Reply Whole.Move.Reply) (.inl y)
      A.rest x key both
    p.Calls (· matches .inl (.start _)) n ∧ p.Calls (· matches .inl (.deliver ..)) d ∧ p.Calls (· matches .inl (.oracle _)) r ∧
      p.Calls (· matches .inl (.deliver ..) | .inl (.other ..) | .inl (.abroad ..)) s
  batches : ∀ x key both, (A.rest x key both).Calls (Sum.elim (fun _ => false) Whole.Move.starts) m ∧
    (A.rest x key both).Calls (Sum.elim (fun _ => false) Whole.Move.batch) b ∧
    (A.rest x key both).Calls (Sum.elim (fun _ => false) (!·.calls)) o
/-- On each path the second stage delivers at most T items of signing. -/
def Carries {β : Type} : Second B Γ β → ℕ → Prop
  | .ret _, _ => True
  | .draw _ k, T => ∀ b, Carries (k b) T
  | .ask (.inl _) k, T => ∀ r, Carries (k r) T
  | .ask (.inr m) k, T => m.items ≤ T ∧ ∀ r, Carries (k r) (T - m.items)
/-- stripped keeps to the same counts, and each forger asks its signer at most s times. -/
def Counted : Prop := ∀ (B : Keygen.Hashes) (Γ : Scheme) [Nonempty Γ.Sig] (c : Party),
  (∀ keys ks (A : Stages B Γ), (A.Short → (stripped c keys ks A).Short) ∧
    (∀ n₁ n d r m b o s, A.Makes n₁ n d r m b o s → (stripped c keys ks A).Makes n₁ n d r m b o) ∧
    ∀ T, (∀ x key, Carries (A.rest x key true) T) → ∀ x key, Bound.Carries ((stripped c keys ks A).rest x key true) T) ∧
  ∀ C D T enc J strong j (A : Adversary B Γ) n₁ n d r m b o s, (∀ pk, (A pk).2.Makes n₁ n d r m b o s) →
    ∀ key, (toEuf C D T c enc J strong j A key).Calls Sum.isRight s
/-- **The bounds from key generation with signed replies on**, at KMAC. -/
def Secure : Prop := Words64 → ∀ (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded) (B : Keygen.Hashes) (Γ : Scheme) [Nonempty Γ.Sig]
  (C : Keygen.Linked.Outside B) (D : Whole.Outside) (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F) (c : Party)
  (enc : Γ.PK → alloc.vec.Vec U8) (J : Set ℕ) (A : Adversary B Γ) (n₁ n d r m b o s P T : ℕ), AtKmac B D e e' →
  (∀ pk m σ, NoDraw (Γ.verify pk m σ)) → (∀ pk, (A pk).2.Short ∧ (A pk).2.Makes n₁ n d r m b o s ∧
    ∀ x key, Carries ((A pk).2.rest x key true) T) → 6 ≤ P →
  (∀ strong, chance C D c enc J strong A ≤ unsigned C D c enc J strong A + forgeries C D c enc J strong A + clash C D c enc J strong A) ∧
  ∀ ks : Party → Γ.PK × Γ.SK, let pk (i : Party) := (ks i).1
    let keys := identity c pk enc (A pk).1
    let A' := stripped c keys ks (A pk).2
    Keyed keys → LateBounds C D c keys e e' h g J A' n₁ n d r m b o P
      (Bound.lateCost D c keys (kmacJoint B) e e' h g J A' (oneKey c g d r) n₁ n m b o T)

end Refine.Nunatak.Joined.Signed
