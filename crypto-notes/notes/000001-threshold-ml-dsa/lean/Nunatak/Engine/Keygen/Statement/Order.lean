import Nunatak.Engine.Keygen.Statement.Bind
/-! # The binding of a run, in both directions and in time

`Statement.Bind` pairs an instance that passes its check with one instance of the other honest party. It does not say that this
peer has one partner alone, or that it answered after the instance's string was shown. This file states both, in the same game, and so
states that a message fails if its digest was formed before that. It also writes out the finder of collisions for a digest that is a fixed hash.

**Time.** The game is that of `Statement.Bind`, and it also keeps the notes as they stood before each ask (`traced`). No party reads
them, and they change no chance (`SameGame`). An instance is *silent* while its fresh string is not shown: its run has not started,
or it has sent no broadcast and was not opened. A digest is *older* than an instance if it was formed while the instance was silent.

**The claims.** `Mutual`: the pairing holds in both directions, within the terms of `Binds`. `Recent`: an instance is paired with a peer
whose digest is older with chance at most `n² / 2^255`, for every digest, since the peer must have been given a string that nobody
had seen. `Replays`: an instance passes its check on an older digest only with that chance or by a collision. So a replay fails
if its run answered round 1 while the instance was silent, whether that run was opened or not. `Matched` joins the three under a random oracle. `ReducesLater` is `Reduces` for
a wider win, which counts also if an opened instance with an older digest is paired with the named one. So an opening harms no
instance that speaks after the opened one has answered round 1. `Finds`: for a digest that hashes a code of its input, the term for
`Collides` is at most the chance of a written finder in Common's game of collisions. `Witness.Order` shows that a replay passes on an
older digest if the digest is one constant, and that the same adversary fails under a random oracle.

**Cost.** `toCollision` runs the adversary once, with the honest code of all runs, and compares at most `(3 n)²` pairs of entries. It
calls the oracles of the game, so a finder against a real hash draws them itself. No claim counts steps.

**What is left out.** An instance that is opened before it answers round 1 may pair with any instance, and that pair is lost.
The hash of `Finds` is a fixed function beside the random oracle that names a run, and no term pays for one function in both
places. A label and the three identity keys can be a fixed part of the code. `Finds` asks for a code that is one to one on all inputs,
also on lists of keys of other lengths. A layout that joins the broadcasts with no lengths is one to one on well-formed inputs alone.
By hand digests form on these alone, so a code that agrees with the layout there serves. The tie to the code writes the finder on
the layout's bytes (`Refine.Nunatak.clashFound`). All that `Statement.Bind` leaves out: the claims
rest on one party corrupt from the start, fresh uniform strings, state that is never copied or restored, and an ideal signature. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Bind
open Classical Finset Function Common Nunatak.Protocol

variable {G : FieldQ} {κ : Kem} {Yb X α : Type} {RX : X → Type} {L : ℕ} (c : Party)

/-! ## Events -/

/-- One instance is paired with two instances of the other honest party. -/
def Shared (N : List (Note κ)) : Prop := ∃ a j k k', j ≠ c ∧ k ≠ k' ∧ Paired c N a j k ∧ Paired c N a j k'
/-- In the notes `N`, party `i` of run `k` is silent: the run has not started, or the instance has sent no broadcast and was not
opened. -/
def Silent (N : List (Note κ)) (k : ℕ) (i : Party) : Prop := ∀ n, N[k]? = some n → n.own i = none ∧ ¬ n.opened i
/-- In the notes `N`, party `j` of run `a` has formed its digest. -/
def Formed (N : List (Note κ)) (a : ℕ) (j : Party) : Prop := ∃ n, N[a]? = some n ∧ (n.digest j).isSome
section Past
variable (past : List (List (Note κ))) (N : List (Note κ))
/-- The digest of the other honest party in run `a` is older than party `i` of run `k`: before some ask, it was formed and the
instance was silent. -/
def Older (k : ℕ) (i : Party) (a : ℕ) : Prop := ∃ N ∈ past, Silent N k i ∧ Formed N a (third i c)
/-- Some instance is paired with a peer whose digest is older. -/
def Stale : Prop := ∃ k i a, i ≠ c ∧ Paired c N k i a ∧ Older c past k i a
/-- Some instance passed its check on an older digest. -/
def Replayed : Prop := ∃ k i n a, N[k]? = some n ∧ n.passed i = some a ∧ Older c past k i a
end Past
/-- The win of `Wins`, which now counts also beside an opened instance that is paired with the named one, if its digest is older. -/
def WinsLater (y : (ℕ × Party) × Prop) (past : List (List (Note κ))) (N : List (Note κ)) : Prop :=
  y.2 ∧ ∃ n, N[y.1.1]? = some n ∧ (n.passed y.1.2).isSome ∧ ¬ n.opened y.1.2 ∧
    ∀ a n', Paired c N y.1.1 y.1.2 a → N[a]? = some n' → n'.opened (third y.1.2 c) → Older c past y.1.1 y.1.2 a

/-! ## The game with its past, and the finder -/

variable [Fintype Yb] [Nonempty Yb] (C : Wire.Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag)
  (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat)
/-- The honest parties of `host`, with the notes as they stood before each ask. -/
def traced (dg : Digest G κ) (x : Call G κ ⊕ Ask G κ Yb) (u : List (Run G κ (Yb × Wire.Link L)) × List (List (Note κ))) :
    GProg G κ X RX (Two Call.Reply Ask.Reply x × List (Run G κ (Yb × Wire.Link L)) × List (List (Note κ))) :=
  (fun y => (y.1, y.2, u.1.map Run.note :: u.2)) <$> host c C nm Mac F expandA dg x u.1
/-- **The chance of an event** of the adversary's result, the earlier notes and the last notes, with random oracles. -/
def timed (dg : Digest G κ) (E : α → List (List (Note κ)) → List (Note κ) → Prop) (B : Adversary G κ Yb α) : ℝ :=
  (Env.random Call.law).Pr (((fun y => E y.1 y.2.2 (y.2.1.map Run.note)) <$>
    B.serve (traced (X := Empty) (RX := fun e => e.elim) c C nm Mac F expandA dg) ([], [])).via fun
    | .inl x => call x
    | .inr e => e.elim)
/-- What a digest reads. -/
abbrev Heard (κ : Kem) := Roles × (Party → Hello κ)
/-- The digest that hashes a code of its input. -/
def byHash (h : Bytes → Str64) (code : Heard κ → Bytes) : Digest G κ := byFunction fun ρ hs => h (code (ρ, hs))
/-- The coded inputs of the notes, each with its digest if one was formed. -/
def entries (code : Heard κ → Bytes) (N : List (Note κ)) : List (Bytes × Option Str64) :=
  N.flatMap fun n => (List.finRange 3).map fun i => (code (n.roles, n.heard i), n.digest i)
/-- The first two entries with one digest and different inputs, or two empty strings. -/
def pick (l : List (Bytes × Option Str64)) : Bytes × Bytes :=
  (((l ×ˢ l).find? fun y => y.1.2.isSome ∧ y.1.2 = y.2.2 ∧ y.1.1 ≠ y.2.1).map fun y => (y.1.1, y.2.1)).getD ([], [])
/-- **The finder of collisions.** It plays the game once and searches its notes. -/
def toCollision (h : Bytes → Str64) (code : Heard κ → Bytes) (B : Adversary G κ Yb α) :
    Prog (Call G κ) Call.Reply (Bytes × Bytes) :=
  ((fun y => pick (entries code (y.2.map Run.note))) <$>
    play (X := Empty) (RX := fun e => e.elim) c C nm Mac F expandA (byHash h code) B).via fun
    | .inl x => call x
    | .inr e => e.elim

/-! ## The claims -/

/-- **The past changes no chance.** An event that reads no earlier notes has the chance that it has in `Statement.Bind`'s game. -/
def SameGame : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64)
    (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (c : Party)
    (dg : Digest G κ) (α : Type) (E : α → List (Note κ) → Prop) (B : Adversary G κ Yb α),
    timed c C nm Mac F expandA dg (fun y _ N => E y N) B = chance c C nm Mac F expandA dg E B
/-- **The check binds in both directions.** For every digest and every adversary that starts at most `n` runs, the chance that an
instance is unbound or that one instance is paired with two is at most the bound of `Binds`. -/
def Mutual : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64)
    (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (c : Party)
    (dg : Digest G κ) (α : Type) (B : Adversary G κ Yb α) (n : ℕ), B.Calls (fun x => x matches .inr (.start _)) n →
    chance c C nm Mac F expandA dg (fun _ N => Unbound c N ∨ Shared c N) B ≤
      chance c C nm Mac F expandA dg (fun _ => Collides) B + n ^ 2 / 2 ^ 255
/-- **A peer answers after the instance's string was sent or opened.** For every digest and every adversary that starts at most `n` runs and opens any
instances, an instance is paired with a peer whose digest is older with chance at most `n² / 2^255`. -/
def Recent : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64)
    (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (c : Party)
    (dg : Digest G κ) (α : Type) (B : Adversary G κ Yb α) (n : ℕ), B.Calls (fun x => x matches .inr (.start _)) n →
    timed c C nm Mac F expandA dg (fun _ => Stale c) B ≤ n ^ 2 / 2 ^ 255
/-- **A replay fails.** An instance passes its check on an older digest at most as often as two instances hold one digest of
different inputs, plus `n² / 2^255`. It leaves out how rare a collision is. -/
def Replays : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64)
    (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (c : Party)
    (dg : Digest G κ) (α : Type) (B : Adversary G κ Yb α) (n : ℕ), B.Calls (fun x => x matches .inr (.start _)) n →
    timed c C nm Mac F expandA dg (fun _ => Replayed c) B ≤
      chance c C nm Mac F expandA dg (fun _ => Collides) B + n ^ 2 / 2 ^ 255
/-- **Under a random oracle, instances go on in matched pairs.** With at most `n` runs, `d` deliveries and `q` classical calls, each
instance that passes does so on the digest of its one peer, which has no other partner and answered after the instance's
string was sent or opened, but with chance `(q + 301 d)² / 2^512 + n² / 2^254`. -/
def Matched : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64)
    (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (c : Party)
    (α : Type) (B : Adversary G κ Yb α) (n d q : ℕ), B.Calls (fun x => x matches .inr (.start _)) n →
    B.Calls (fun x => x matches .inr (.deliver ..)) d → B.Calls Sum.isLeft q →
    timed c C nm Mac F expandA byOracle (fun _ past N => Unbound c N ∨ Shared c N ∨ Replayed c past N) B ≤
      (q + 301 * d) ^ 2 / 2 ^ 512 + n ^ 2 / 2 ^ 254
/-- **An opening harms no instance that speaks after the opened one answered round 1.** The bound of `Reduces` holds for `WinsLater`, at `n² / 2^255` more. As there, the
guess is the adversary's own, and the claim has content for a guess that is rare in the byte game. -/
def ReducesLater : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64)
    (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (c : Party)
    (dg : Digest G κ) (B : Adversary G κ Yb ((ℕ × Party) × Prop)) (n : ℕ), B.Calls (fun x => x matches .inr (.start _)) n →
    timed c C nm Mac F expandA dg (WinsLater c) B ≤
      ∑ k₁ ∈ range n, ∑ k₂ ∈ range n,
        Wire.realPr C nm Mac F c expandA (onePair c C nm Mac F expandA dg (pair c k₁ k₂) (within (pair c k₁ k₂) B)) +
      chance c C nm Mac F expandA dg (fun _ => Collides) B + n ^ 2 / 2 ^ 254
/-- **A collision in the game is a collision of the hash.** For every hash `h` and every one-to-one code of the roles and the three
broadcasts, two instances hold one digest of different inputs at most as often as `toCollision` finds two strings with one hash. -/
def Finds : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64)
    (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (c : Party)
    (h : Bytes → Str64) (code : Heard κ → Bytes) (α : Type) (B : Adversary G κ Yb α), Injective code →
    chance c C nm Mac F expandA (byHash h code) (fun _ => Collides) B ≤
      collision (Env.random Call.law) (fun x => pure (h x)) (toCollision c C nm Mac F expandA h code B)

end Nunatak.Engine.Keygen.Bind
