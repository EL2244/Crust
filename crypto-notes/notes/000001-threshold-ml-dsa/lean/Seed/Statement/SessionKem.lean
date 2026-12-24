import Seed.Statement.SessionDigests
/-! # The seed's session with a real KEM and real digests

The game of Seed.Statement.SessionDigests with the secrets drawn: the key seed of each process and party, each long-term
secret, and the coins of each ciphertext under the name of its run. H answers every call. Public keys are shown to all,
and seeds, secrets and coins once their holder is corrupt or exposed. Signatures, the chain, and the expansion of one
seed into a process's coins stay ideal, and adversaries are classical. Tests follow the rule Safe in all claims, which
limits an adversary only once it has made a test.

The claims are those of that game, with the terms Hit, Fail and Guess added. For each link from a process to a key that
it may encapsulate to, they hold the advantage of a written-out reduction against IND-CCA security, a failure rate and
guesses. The reduction keeps the game's state and asks for N decapsulations a round and one a vote at most. It draws
its tables whole for brevity, and Seed.Statement.LazySession shows that its answers read few of their cells.
At N = 128, with 2^39 processes that do not restart, there are 2^47 links, so the IND-CCA term is summed 2^47 times, and
twice that for secrecy. Then the failure rate of ML-KEM-1024 in FIPS 203 sums to 2^-127.7, and the guesses of 2^64 calls
with 2^43 rounds to 2^-142.9, for shared keys and coins of 32 bytes and key seeds of 64. The premise Spread holds for ML-KEM at γ = 2^-249 for all but 2^-211 of
the functions G (proofs/varve-padding.md, Lemma 5), and its term stays below the others. -/
noncomputable section
namespace Seed.Session.Real
open Classical Finset Common Seed.Session.Frame
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col L Sd Cn EK DK Ct : Type} {k : ℕ} {Y α : Type}
  [Fintype L] [Fintype EK] [Fintype Ct]

/-- A decapsulation key is held as its seed. -/
abbrev kinds (L Sd Cn EK Ct : Type) [Fintype L] [Fintype EK] [Fintype Ct] : Kinds :=
  { L := L, Sd := Sd, Cn := Cn, EK := EK, DK := Sd, Ct := Ct }
def onSeeds (kem : Kem Sd Cn EK DK Ct K) : Kem Sd Cn EK Sd Ct K :=
  ⟨fun sd => ((kem.keygen sd).1, sd), kem.encaps, fun sd => kem.decaps (kem.keygen sd).2⟩
/-- Under any key, at most a share γ of the coins gives a named shared key. -/
def Spread [Fintype Cn] (kem : Kem Sd Cn EK DK Ct K) (γ : ℝ) : Prop :=
  ∀ ek κ, Seed.share (fun m => (kem.encaps ek m).2 = κ) ≤ γ

variable (w : Frame p Pr (kinds L Sd Cn EK Ct) K G Col k) (Dg : Type)
abbrev Secrets := (Pr ⊕ P → Sd) × (P → K) × (w.τ.Run → F → F → Bool → Cn)
/-- The frame w with these secrets and this KEM. -/
def withSecrets (x : Secrets w) (κ : Kem Sd Cn EK Sd Ct K) : Frame p Pr (kinds L Sd Cn EK Ct) K G Col k :=
  { w with seed := x.1, lasting := x.2.1, coins := x.2.2, base := { w.base with kem := κ } }
inductive KCall
  | game (x : Call w Dg) | publicKey (a : Pr ⊕ P) | keySeed (a : Pr ⊕ P) | lasting (a : P)
  | kemCoins (r : w.τ.Run) (i j : F) (b : Bool)
variable {w Dg} (Y) in
abbrev KCall.Reply : KCall w Dg → Type
  | .game x => x.Reply Y | .publicKey _ => EK | .keySeed _ => Option Sd | .lasting _ => Option K
  | .kemCoins .. => Option Cn

/-! ## The same inputs, draws, calls and answers over another frame -/
variable {w Dg} (w' : Frame p Pr (kinds L Sd Cn EK Ct) K G Col k)
def In.to : In w Dg → In w' Dg
  | .run r => .run r | .part x => .part x | .id r i d => .id r i d | .counted r x => .counted r x
  | .fileId c h x => .fileId c h x | .echoed c x => .echoed c x | .slice x => .slice x | .root t => .root t
def Draws.to (z : Draws w Dg Y) : Draws w' Dg Y :=
  ⟨fun x => z.hash (x.to w), z.part, z.blind, z.key, z.pad, z.stream, z.weigh, z.seed, z.freshSeed, z.freshTail⟩
def Call.to : Call w Dg → Call w' Dg
  | .hash x => .hash (x.to w') | .hashKey r v j h κ => .hashKey r v j h κ | .hashPad r v j h κ => .hashPad r v j h κ
  | .hashStream r i j κ => .hashStream r i j κ | .hashWeigh r i d => .hashWeigh r i d
  | .hashSeed r u y => .hashSeed r u y | .corrupt a => .corrupt a | .erase π b => .erase π b | .coins r i => .coins r i
  | .memory π => .memory π | .carry π => .carry π | .round π x => .round π x | .fix t => .fix t
  | .vote r v j h c => .vote r v j h c | .tail r v => .tail r v | .testSeed r u => .testSeed r u
  | .testTail r v => .testTail r v | .tailPoint r j => .tailPoint r j | .standing r j => .standing r j
  | .bared π => .bared π
def Call.back : (x : Call w Dg) → (x.to w').Reply Y → x.Reply Y
  | .hash _, a | .hashKey .., a | .hashPad .., a | .hashStream .., a | .hashWeigh .., a | .hashSeed .., a
  | .corrupt _, a | .erase .., a | .coins .., a | .memory _, a | .carry _, a | .round .., a | .fix _, a | .vote .., a
  | .tail .., a | .testSeed .., a | .testTail .., a | .tailPoint .., a | .standing .., a | .bared _, a => a

def bookTo (b : w.Book) : w'.Book :=
  ⟨b.corrupt, b.wiped, b.cleared, b.exposed, b.exposedTail, b.votes, b.tails, b.seedTests, b.tailTests, b.asked⟩
def State.to (σ : State w Dg) (w' : Frame p Pr (kinds L Sd Cn EK Ct) K G Col k) : State w' Dg :=
  ⟨bookTo w' σ.book, σ.asked, σ.named, σ.mem, σ.log, σ.record, σ.fixed⟩

/-! ## The game. Its state is the list of calls, the newest first. -/
variable [Fintype Pr] (real : Bool) (z : Draws w Dg Y)
def stateOf (xs : List (KCall w Dg)) : State w' Dg :=
  xs.foldr (fun | .game x, σ => step (z.to w') σ Safe (x.to w') | _, σ => σ) {}
/-- The holder's key seed has been read. -/
def Read (b : w'.Book) : Pr ⊕ P → Prop | .inl π => π ∈ b.exposed | .inr a => a ∈ b.corrupt
def answerOf (xs : List (KCall w Dg)) : (x : KCall w Dg) → x.Reply Y
  | .game (.hashKey r v j h κ) => some (z.key r v j h κ)
  | .game (.hashStream r i j κ) => some (z.stream r i j κ)
  | .game x => x.back w' (reply (z.to w') (stateOf w' z xs) real (stateOf w' z (.game x :: xs)) (x.to w'))
  | .publicKey a => w'.ek a
  | .keySeed a => if Read w' (stateOf w' z xs).book a then some (w'.seed a) else none
  | .lasting a => if a ∈ (stateOf w' z xs).book.corrupt then some (w'.lasting a) else none
  | .kemCoins r i j b => if i ∈ w'.exposedIn (stateOf w' z xs).book.exposed r then some (w'.coins r i j b) else none
/-- The same step and answer from a kept state σ. -/
def stepAt (σ : State w' Dg) : KCall w Dg → State w' Dg | .game x => step (z.to w') σ Safe (x.to w') | _ => σ
def answerAt (σ : State w' Dg) : (x : KCall w Dg) → x.Reply Y
  | .game (.hashKey r v j h κ) => some (z.key r v j h κ)
  | .game (.hashStream r i j κ) => some (z.stream r i j κ)
  | .game x => x.back w' (reply (z.to w') σ real (step (z.to w') σ Safe (x.to w')) (x.to w'))
  | .publicKey a => w'.ek a
  | .keySeed a => if Read w' σ.book a then some (w'.seed a) else none
  | .lasting a => if a ∈ σ.book.corrupt then some (w'.lasting a) else none
  | .kemCoins r i j b => if i ∈ w'.exposedIn σ.book.exposed r then some (w'.coins r i j b) else none

variable [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G]
  [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd] [Nonempty Sd] [Fintype Cn]
  [Nonempty Cn] (kem : Kem Sd Cn EK DK Ct K)
instance : Finite (Secrets w × Draws w Dg Y) := by
  have : Finite (w.τ.Run → F → F → Bool → Cn) := inferInstance
  exact Finite.instProd
instance : Fintype (Secrets w × Draws w Dg Y) := .ofFinite _
instance : Fintype ((Secrets w × Draws w Dg Y) × Cn) := .ofFinite _
def kPlay (𝒜 : Prog (KCall w Dg) (KCall.Reply Y) α)
    (E : α → (w' : Frame p Pr (kinds L Sd Cn EK Ct) K G Col k) → Draws w' Dg Y → State w' Dg → Prop) : ℝ :=
  chance (fun (y : Secrets w × Draws w Dg Y) x xs =>
      (answerOf (withSecrets w y.1 (onSeeds kem)) real y.2 xs x, x :: xs)) [] 𝒜
    fun a y xs => E a _ (y.2.to _) (stateOf (withSecrets w y.1 (onSeeds kem)) y.2 xs)

/-! ## The reduction -/
/-- A link goes from a process to another one of its attempt, in the dealing, or to a party, in the file. -/
abbrev Link (Pr F : Type) := Pr × (Pr ⊕ F)
variable (w) in
def links : Finset (Link Pr F) := {c | match c.2 with
  | .inl ρ => w.attempt ρ = w.attempt c.1 | .inr j => j ∈ p.committee (w.attempt c.1)}
variable (c : Link Pr F)
def Link.holder : Pr ⊕ P := c.2.map id (p.party (w'.attempt c.1))
def Link.point : F := c.2.elim w'.point id
/-- The ciphertext (r, i, j, b) is the link's: the run lists the maker at i, and a dealing's receiver at j. -/
def Link.Is (r : w'.τ.Run) (i j : F) (b : Bool) : Prop := r.1 = w'.attempt c.1 ∧ i = w'.point c.1 ∧
  r.2 i = some (w'.keys c.1) ∧ j = c.point w' ∧ b = c.2.isRight ∧ ∀ ρ, c.2 = .inl ρ → r.2 j = some (w'.keys ρ)
/-- The link's key may be known: the maker is exposed, the receiver's seed was read, or an answer showed the coins. -/
def Link.Open (σ : State w' Dg) : Prop := c.1 ∈ σ.book.exposed ∨ Read w' σ.book (c.holder w') ∨
  (c.2.isLeft ∧ ∃ d y, (c.1, d, .answer y) ∈ σ.log ∧ (y (c.point w')).isSome)
/-- The frame with ek as the key of the link's receiver, y as the link's ciphertext and key under the coins m, and dec
for other ciphertexts to this receiver. -/
def planted (x : Secrets w) (m : Cn) (ek : EK) (y : Ct × K) (dec : Ct → K) :
    Frame p Pr (kinds L Sd Cn EK Ct) K G Col k :=
  let sd := x.1 (c.holder w)
  let w₁ := withSecrets w x ⟨fun s => (if s = sd then ek else (kem.keygen s).1, s),
    fun e n => if (e, n) = (ek, m) then y else kem.encaps e n,
    fun s d => if s = sd then (if d = y.1 then y.2 else dec d) else kem.decaps (kem.keygen s).2 d⟩
  { w₁ with coins := fun r i j b => if c.Is w₁ r i j b then m else x.2.2 r i j b }
/-- The ciphertexts that a call hands to a receiver, and the shared key that it hands to H. -/
def KCall.ciphertexts : KCall w Dg → List Ct
  | .game (.round π x) => (p.committee (w.attempt π)).toList.filterMap fun i => ((x i).bind (·.2.1)).map (·.1)
  | .game (.vote _ _ _ _ d) => [d]
  | _ => []
def KCall.key : KCall w Dg → Option K
  | .game (.hashKey _ _ _ _ κ) => some κ | .game (.hashStream _ _ _ κ) => some κ | _ => none
/-- One answer of the reduction for the link c, on the draws d. It has the call's ciphertexts decapsulated, takes the
game's step with the challenge planted, and notes if the call hands the challenge's key to H before the link opens. -/
def kemHost (ek : EK) (y : Ct × K) (d : (Secrets w × Draws w Dg Y) × Cn) (x : KCall w Dg) (st : State w Dg × Bool) :
    Prog Ct (fun _ => K) (x.Reply Y × State w Dg × Bool) :=
  (fun ks : List (Ct × K) =>
    let w' := planted kem c d.1.1 d.2 ek y fun t => ((ks.find? (·.1 = t)).map (·.2)).getD y.2
    let σ := st.1.to w'
    (answerAt w' real d.1.2 σ x, (stepAt w' d.1.2 σ x).to w, st.2 || decide (¬ c.Open w' σ ∧ x.key = some y.2))) <$>
  (x.ciphertexts.filter (· ≠ y.1)).mapM fun t => (fun κ => (t, κ)) <$> call t
def toCca (𝒜 : Prog (KCall w Dg) (KCall.Reply Y) α) (ek : EK) (y : Ct × K) : Prog Ct (fun _ => K) Bool := do
  let d ← sample (unif ((Secrets w × Draws w Dg Y) × Cn))
  let o ← 𝒜.serve (kemHost real kem c ek y d) ({}, false)
  pure o.2.2

/-! ## The claims -/
/-- The added terms for q calls, c rounds among them, which read t = q + (N + 2)^2 c keys and coins at most. Each link
pays Hit, Fail and three guesses, each party a guess of its secret, each call a guess of the key of a ciphertext that
was not made, and each key the chance that half of all coins fail under it. -/
def added (N q c : ℕ) (γ : ℝ) (𝒜 : Prog (KCall w Dg) (KCall.Reply Y) α) : ℝ :=
  let t : ℝ := q + (N + 2) ^ 2 * c
  let n : ℝ := Fintype.card (Pr ⊕ P)
  ∑ l ∈ links w, (|kem.cca (toCca real kem l 𝒜) true - kem.cca (toCca real kem l 𝒜) false| + kem.fails +
    n / Fintype.card Sd + 2 * t / Fintype.card Cn + 2 * t / Fintype.card K) +
  Fintype.card P * (2 * t / Fintype.card K) + 2 * q * γ + 2 * n * kem.fails
variable (w Dg Y)
/-- The claims of the session with a real KEM and real digests. The secrets and the KEM of w itself are read by
Ok.exact alone. -/
def KClaim : Prop := ∀ N B ε η γ, w.Ok N B ε η → Spread kem γ → 2 * N < Fintype.card F →
  Fintype.card Dg ≤ Fintype.card (Point p w.τ) → Fintype.card Dg ≤ Fintype.card (Col → F) →
  (∀ real (𝒜 : Prog (KCall w Dg) (KCall.Reply Y) Unit) (q c n l : ℕ), 𝒜.Calls (fun _ => true) q →
    𝒜.Calls (· matches .game (.round ..)) c → 𝒜.Calls (· matches .game (.hashPad ..)) n →
    𝒜.Calls (· matches .game (.hashWeigh ..)) l →
      kPlay real kem 𝒜 (fun _ _ _ σ => TwoRecords σ) ≤ collide Dg N q c + added real kem N q c γ 𝒜 ∧
      kPlay real kem 𝒜 (fun _ _ z σ => Untrue z σ) ≤
        split (Pr := Pr) N B η l + collide Dg N q c + added real kem N q c γ 𝒜 ∧
      kPlay real kem 𝒜 (fun _ _ z σ => OtherValue z σ) ≤ (n + Fintype.card Pr * Fintype.card V * N ^ 2) * ε +
        split (Pr := Pr) N B η l + collide Dg N q c + added real kem N q c γ 𝒜 ∧
      kPlay real kem 𝒜 (fun _ _ z σ => FalseField z σ) ≤ Fintype.card Pr * Fintype.card V * N ^ 2 * ε +
        split (Pr := Pr) N B η l + collide Dg N q c + added real kem N q c γ 𝒜) ∧
  ∀ (𝒜 : Prog (KCall w Dg) (KCall.Reply Y) Bool) (q c n l m : ℕ), 𝒜.Calls (fun _ => true) q →
    𝒜.Calls (· matches .game (.round ..)) c → 𝒜.Calls (· matches .game (.hashPad ..)) n →
    𝒜.Calls (· matches .game (.hashWeigh ..)) l → 𝒜.Calls (· matches .game (.hashSeed ..)) m →
      |kPlay true kem 𝒜 (fun b _ _ _ => b = true) - kPlay false kem 𝒜 (fun b _ _ _ => b = true)| ≤
        n / Fintype.card K + m / Fintype.card F ^ p.a + split (Pr := Pr) N B η l + 2 * collide Dg N q c +
          added true kem N q c γ 𝒜 + added false kem N q c γ 𝒜
end Seed.Session.Real
