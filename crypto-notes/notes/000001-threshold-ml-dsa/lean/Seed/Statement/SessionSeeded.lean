import Seed.Statement.SessionSigned
/-! # Varve's session with a process's secrets expanded from one seed

The game of Seed.Statement.SessionSigned, with secrets made as the specification makes them. A process has one uniform
seed. A random oracle gives the seeds of its KEM key and signing key under its attempt and point. A second one gives its
coins of ciphertexts, its part of the coin and its blinds under the run and the point at which the run names its key,
where the address holds the run itself and not its digest. A third one gives a party's KEM seed and own secret from
its long-term secret. The adversary may call the three oracles, and sees a process's seed once it is exposed and a
long-term secret once its party is corrupt. Long-term signing keys, and values at addresses that name no process, stay
fresh draws. In the protocol a process's seed is a hash of fresh bytes and the long-term secret, and here it is drawn.
The chain stays ideal, and adversaries are classical.

A written-out simulator turns each adversary into one of that game, and each event keeps its chance up to the term
Guess: a call holds a hidden seed at its address or a hidden long-term secret, or two holders have one. The simulator
draws its tables whole, and Seed.Statement.LazySession shows that its answers read few cells. With seeds of 32 bytes,
long-term secrets of 64, 2^64 calls and 2^10 processes of a party in one attempt, the term is below 2^-181. So many
restarts raise the links of Seed.Statement.SessionKem from 2^47 to 2^56, and its failure term to 2^-118.8. -/
noncomputable section
namespace Seed.Session.Real
open Classical Finset Common Seed.Session.Frame
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col Sd Cn EK DK Ct VK : Type} {k : ℕ} {Y α : Type}
  [Fintype VK] [Fintype EK] [Fintype Ct] (w : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k) (Dg : Type)
  {Ss SK O Rn Sg Gs Lg : Type}

/-- The three oracles: before the join, after it, and on a long-term secret. -/
structure Expand (Ss Gs Lg : Type) where
  pre : S → F → Gs → Sd × Ss
  post : w.τ.Run → F → Gs → (F → Bool → Cn) × p.Coin × Blind (F := F) w.τ
  lasting : Lg → Sd × K
/-- The draws of Seed.Statement.SessionSigned, the seeds, the long-term secrets and the oracles. -/
abbrev XDraws (Y Ss Gs Lg : Type) := SDraws w Dg Y Ss × (Pr → Gs) × (P → Lg) × Expand w Ss Gs Lg
variable {w Dg}
/-- The process that a run names by its key at the point i of its committee. -/
def ownerAt (r : w.τ.Run) (i : F) : Option Pr := if i ∈ p.committee r.1 then (r.2 i).bind (·.2.getLeft?) else none
/-- The draws that the seeds and the oracles give. -/
def expand (d : XDraws w Dg Y Ss Gs Lg) : SDraws w Dg Y Ss :=
  let T := d.2.2.2; let g := d.2.1; let l := d.2.2.1; let y := d.1
  let after (r : w.τ.Run) (i : F) := (ownerAt r i).map fun π => T.post r i (g π)
  (((fun | .inl π => (T.pre (w.attempt π) (w.point π) (g π)).1 | .inr a => (T.lasting (l a)).1,
      fun a => (T.lasting (l a)).2,
      fun r i j b => ((after r i).map fun v => v.1 j b).getD (y.1.1.2.2 r i j b)),
    { y.1.2 with
      part := fun r i => ((after r i).map (·.2.1)).getD (y.1.2.part r i)
      blind := fun r i => ((after r i).map (·.2.2)).getD (y.1.2.blind r i) }),
    fun | .inl π => (T.pre (w.attempt π) (w.point π) (g π)).2 | .inr a => y.2 (.inr a))

variable (w Dg O Rn Sg Gs Lg) in
inductive XCall
  | signed (x : SCall w Dg O Rn Sg) | pre (s : S) (i : F) (u : Gs) | lasting (l : Lg)
  | coins (r : w.τ.Run) (i : F) (u : Gs) (j : F) (b : Bool) | part (r : w.τ.Run) (i : F) (u : Gs)
  | processSeed (π : Pr) | longTerm (a : P)
variable (Y Ss) in
abbrev XCall.Reply : XCall w Dg O Rn Sg Gs Lg → Type
  | .signed x => x.Reply Y Ss | .pre .. => Sd × Ss | .lasting _ => Sd × K | .coins .. => Cn
  | .part .. => p.Coin × Blind (F := F) w.τ | .processSeed _ => Option Gs | .longTerm _ => Option Lg
def XCall.signed? : XCall w Dg O Rn Sg Gs Lg → Option (SCall w Dg O Rn Sg) | .signed x => some x | _ => none

variable [Fintype Pr] (sig : Option (Pr ⊕ P) → Sig Ss VK SK (Msg w Dg O) Rn Sg) (real : Bool)
/-- The state of Seed.Statement.SessionSigned after the calls xs, on the draws y. -/
def sState (kem : Kem Sd Cn EK DK Ct K) (y : SDraws w Dg Y Ss) (xs : List (SCall w Dg O Rn Sg)) :
    State (withSecrets w y.1.1 (onSeeds kem)) Dg :=
  xs.foldr (fun x σ => sStep sig (keysOf sig y.2) (withSecrets w y.1.1 (onSeeds kem)) y.1.2 σ x) {}
/-- The answer of Seed.Statement.SessionSigned, on the draws y after the calls xs. -/
def sAnswer (kem : Kem Sd Cn EK DK Ct K) (y : SDraws w Dg Y Ss) (xs : List (SCall w Dg O Rn Sg))
    (x : SCall w Dg O Rn Sg) : x.Reply Y Ss :=
  let w' := withSecrets w y.1.1 (onSeeds kem); let vk := keysOf sig y.2; let σ := sState sig kem y xs
  sReply sig vk w' real y.1.2 σ y.2 (said xs) ((asked sig vk w' y.1.2 σ x).map fun r => signWith sig y.2 r.1 r.2) x

/-- The answer after the calls xs. -/
def xAnswer (kem : Kem Sd Cn EK DK Ct K) (d : XDraws w Dg Y Ss Gs Lg) (xs : List (XCall w Dg O Rn Sg Gs Lg)) :
    (x : XCall w Dg O Rn Sg Gs Lg) → x.Reply Y Ss :=
  let b := (sState sig kem (expand d) (xs.filterMap XCall.signed?)).book
  fun | .signed x => sAnswer sig real kem (expand d) (xs.filterMap XCall.signed?) x
      | .pre s i u => d.2.2.2.pre s i u
      | .lasting l => d.2.2.2.lasting l
      | .coins r i u j t => (d.2.2.2.post r i u).1 j t
      | .part r i u => (d.2.2.2.post r i u).2
      | .processSeed π => if π ∈ b.exposed then some (d.2.1 π) else none
      | .longTerm a => if a ∈ b.corrupt then some (d.2.2.1 a) else none

/-! ## The simulator -/
/-- The first element on which E holds, in a list of T that is fixed ahead. As written it scans all of T, where an
index by attempt and point, or by secret, would read a few entries. -/
def anyOf {T : Type} [Fintype T] (E : T → Prop) : Option T := (univ : Finset T).toList.find? (E ·)
abbrev SProg (w : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k) (Dg Y Ss O Rn Sg α : Type) :=
  Prog (SCall w Dg O Rn Sg) (SCall.Reply Y Ss) α
def askS (x : SCall w Dg O Rn Sg) : SProg w Dg Y Ss O Rn Sg (x.Reply Y Ss) := call x
/-- If the holder a has been read, the program q on its signing seed, and else the value v. -/
def ifRead {β : Type} (a : Option (Pr ⊕ P)) (v : β) (q : Pr ⊕ P → Ss → SProg w Dg Y Ss O Rn Sg (Option β)) :
    SProg w Dg Y Ss O Rn Sg β := match a with
  | none => pure v
  | some a => do
    let o : Option Ss ← askS (.signSeed a)
    match o with | none => pure v | some s => (·.getD v) <$> q a s
variable [Fintype P] in
/-- How the simulator with the seeds g, the long-term secrets l and the tables T answers a call. On the seed of a holder
that has been read it gives the game's own values. -/
def seededHost (g : Pr → Gs) (l : P → Lg) (T : Expand w Ss Gs Lg) :
    (x : XCall w Dg O Rn Sg Gs Lg) → SProg w Dg Y Ss O Rn Sg (x.Reply Y Ss)
  | .signed y => askS y
  | .pre s i u => ifRead ((anyOf fun π => w.attempt π = s ∧ w.point π = i ∧ g π = u).map .inl) (T.pre s i u) fun a sd =>
      (fun o : Option (Option Sd) => o.join.map (·, sd)) <$> askS (.kem (.keySeed a))
  | .lasting u => ifRead ((anyOf fun a => l a = u).map .inr) (T.lasting u) fun a _ => do
      let o : Option (Option Sd) ← askS (.kem (.keySeed a))
      let κ : Option (Option K) ← (a.getRight?.map fun a => askS (.kem (.lasting a))).getD (pure none)
      pure (o.join.bind fun sd => κ.join.map (sd, ·))
  | .coins r i u j t => ifRead (((ownerAt r i).filter (g · = u)).map .inl) ((T.post r i u).1 j t) fun _ _ =>
      Option.join <$> askS (.kem (.kemCoins r i j t))
  | .part r i u => ifRead (((ownerAt r i).filter (g · = u)).map .inl) (T.post r i u).2 fun _ _ =>
      Option.join <$> askS (.kem (.game (.coins r i)))
  | .processSeed π => ifRead (some (.inl π)) none fun _ _ => pure (some (some (g π)))
  | .longTerm a => ifRead (some (.inr a)) none fun _ _ => pure (some (some (l a)))

variable [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G]
  [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd] [Nonempty Sd] [Fintype Cn]
  [Nonempty Cn] [Fintype Ss] [Nonempty Ss] [Fintype Gs] [Nonempty Gs] [Fintype Lg] [Nonempty Lg]
  (kem : Kem Sd Cn EK DK Ct K)
instance : Finite (Expand w Ss Gs Lg) := by
  have : Finite ((F → Bool → Cn) × p.Coin × Blind (F := F) w.τ) := inferInstance
  have : Finite (w.τ.Run → F → Gs → (F → Bool → Cn) × p.Coin × Blind (F := F) w.τ) := inferInstance
  exact .of_injective (fun T => (T.pre, T.post, T.lasting)) fun a b h => by cases a; cases b; simp_all
instance : Nonempty (Expand w Ss Gs Lg) :=
  ⟨⟨fun _ _ _ => choice inferInstance, fun _ _ _ => (fun _ _ => choice ‹_›, 0), fun _ => choice inferInstance⟩⟩
instance : Fintype ((Pr → Gs) × (P → Lg) × Expand w Ss Gs Lg) := .ofFinite _
instance : Fintype (XDraws w Dg Y Ss Gs Lg) := .ofFinite _
abbrev XAdversary (w : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k) (Dg Y Ss O Rn Sg Gs Lg α : Type) :=
  Prog (XCall w Dg O Rn Sg Gs Lg) (XCall.Reply Y Ss) α
def xPlay (𝒜 : XAdversary w Dg Y Ss O Rn Sg Gs Lg α)
    (E : α → (w' : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k) → Draws w' Dg Y → State w' Dg → Prop) : ℝ :=
  chance (fun d x xs => (xAnswer sig real kem d xs x, x :: xs)) [] 𝒜 fun a d xs =>
    E a _ ((expand d).1.2.to _) (sState sig kem (expand d) (xs.filterMap XCall.signed?))
def toSigned (𝒜 : XAdversary w Dg Y Ss O Rn Sg Gs Lg α) : SAdversary w Dg Y Ss O Rn Sg α := do
  let e ← sample (unif ((Pr → Gs) × (P → Lg) × Expand w Ss Gs Lg))
  𝒜.via (seededHost e.1 e.2.1 e.2.2)

/-! ## The claims -/
variable (Pr P Gs Lg) in
/-- The term Guess for q calls of the oracles, where a party has R processes in one attempt at most. -/
def guess (R q : ℕ) : ℝ :=
  (q + Fintype.card Pr) * R / Fintype.card Gs + (q + Fintype.card P) * Fintype.card P / Fintype.card Lg
variable (w) in
def Restarts (R : ℕ) : Prop := 1 ≤ R ∧ ∀ s i, #{π | w.attempt π = s ∧ w.point π = i} ≤ R
variable (Y Gs Lg)
/-- Each event keeps its chance up to Guess. -/
def Expands : Prop := ∀ (α : Type) real (𝒜 : XAdversary w Dg Y Ss O Rn Sg Gs Lg α) E R q, Restarts w R →
  𝒜.Calls (· matches .pre .. | .lasting _ | .coins .. | .part ..) q →
    |xPlay sig real kem 𝒜 E - sPlay sig real kem (toSigned 𝒜) E| ≤ guess P Pr Gs Lg R q
/-- The claims of Seed.Statement.SessionSigned in the adversary's own counts, with T for signatures and Guess added. The
simulator makes three calls at most for one. -/
def XBounds (T : (α : Type) → Bool → SAdversary w Dg Y Ss O Rn Sg α → ℝ) : Prop :=
  ∀ N B R ε η γ, w.Ok N B ε η → Restarts w R → Spread kem γ →
  2 * N < Fintype.card F → Fintype.card Dg ≤ Fintype.card (Point p w.τ) → Fintype.card Dg ≤ Fintype.card (Col → F) →
  (∀ real (𝒜 : XAdversary w Dg Y Ss O Rn Sg Gs Lg Unit) (q c n l : ℕ), 𝒜.Calls (fun _ => true) q →
    𝒜.Calls (· matches .signed (.round ..)) c → 𝒜.Calls (· matches .signed (.kem (.game (.hashPad ..)))) n →
    𝒜.Calls (· matches .signed (.kem (.game (.hashWeigh ..)))) l →
      let d := collide Dg N (6 * q) c + added real kem N (6 * q) c γ (unsign sig (toSigned 𝒜)) +
        T _ real (toSigned 𝒜) + guess P Pr Gs Lg R q
      xPlay sig real kem 𝒜 (fun _ _ _ σ => TwoRecords σ) ≤ d ∧
      xPlay sig real kem 𝒜 (fun _ _ z σ => Untrue z σ) ≤
        split (Pr := Pr) N B η l + d ∧
      xPlay sig real kem 𝒜 (fun _ _ z σ => OtherValue z σ) ≤
        (n + Fintype.card Pr * Fintype.card V * N ^ 2) * ε + split (Pr := Pr) N B η l + d ∧
      xPlay sig real kem 𝒜 (fun _ _ z σ => FalseField z σ) ≤
        Fintype.card Pr * Fintype.card V * N ^ 2 * ε + split (Pr := Pr) N B η l + d) ∧
  ∀ (𝒜 : XAdversary w Dg Y Ss O Rn Sg Gs Lg Bool) (q c n l m : ℕ), 𝒜.Calls (fun _ => true) q →
    𝒜.Calls (· matches .signed (.round ..)) c → 𝒜.Calls (· matches .signed (.kem (.game (.hashPad ..)))) n →
    𝒜.Calls (· matches .signed (.kem (.game (.hashWeigh ..)))) l →
    𝒜.Calls (· matches .signed (.kem (.game (.hashSeed ..)))) m →
      |xPlay sig true kem 𝒜 (fun b _ _ _ => b = true) - xPlay sig false kem 𝒜 (fun b _ _ _ => b = true)| ≤
        n / Fintype.card K + m / Fintype.card F ^ p.a + split (Pr := Pr) N B η l + 2 * collide Dg N (6 * q) c +
          ∑ b : Bool, (added b kem N (6 * q) c γ (unsign sig (toSigned 𝒜)) + T _ b (toSigned 𝒜)) +
          2 * guess P Pr Gs Lg R q
def XClaim : Prop := Expands Y Gs Lg sig kem ∧ XBounds Y Gs Lg sig kem fun _ real => forge sig real kem
end Seed.Session.Real
