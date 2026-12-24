import Seed.Statement.Game
import Seed.Statement.Kem
/-! # Real capsules: a KEM in place of the ideal ones

In the protocol a helper's capsule to party j is an encapsulation to j's long-term key, and its shared key gives the
short keys of j's place at that helper. This game is the one of Seed.Statement.Game with the capsules made by a KEM.
Encapsulation keys and ciphertexts are public, and a forged capsule is a ciphertext. The helper's file reads the key
that it encapsulated, and party j reads the key that it decapsulates. A corrupt party shows its KEM key seed, and an
exposed helper the coins of its capsules.

The claims are those of the ideal game: uniqueness with the same bound, completeness unless a capsule fails to
decapsulate, and secrecy up to guesses and, for each ordered pair of parties of a session, a failure rate and the
advantage of a written-out reduction against IND-CCA security. So the loss is a factor |S| N^2, for the sessions S that
are run, fixed ahead. At N = 128 and |S| = 2^32 it is 2^46. With ML-KEM-1024, 32-byte keys and 2^64 calls the failures
then sum to 2^-128.8, the guesses to 2^-146, and the other terms to 2^-181.7. Forged ciphertexts are fixed once a
session, so the reduction asks for 2f + 1 distinct decapsulations at most for each session and point of the party. It
draws all its tables whole for brevity, and Seed.Statement.Lazy shows it the same as one that draws them lazily. A
corrupt party keeps its honestly made key, which costs nothing, since capsules to it are open. All else that
Seed.Statement.Game lists stays ideal, the dealing with its own capsules among it. Key seeds are fresh draws here, and
Seed.Statement.LongTerm derives them as the protocol does. -/
noncomputable section
namespace Seed.Setup
open Classical Common
variable {F S U V P K Y Sd Cn EK DK C α : Type} [Field F] (p : Setup F S U V P)

variable (kem : Kem Sd Cn EK DK C K)

/-- The draws: the ideal game's, each party's key seed, and each honest capsule's coins. -/
abbrev RDraws (K Y Sd Cn : Type) := p.Draws K Y × (P → Sd) × (S → F → F → Cn)
/-- The honest capsule from helper h to party j in session s, and its shared key. -/
def capsuleOf (r : p.RDraws K Y Sd Cn) (s : S) (j h : F) : C × K :=
  kem.encaps (kem.keygen (r.2.1 (p.party s j))).1 (r.2.2 s j h)
/-- The ideal draws with each capsule's secret replaced by the KEM's shared key. -/
def realize (r : p.RDraws K Y Sd Cn) : p.Draws K Y :=
  { r.1 with secret := fun | .own a => r.1.secret (.own a) | .capsule s j h => (capsuleOf p kem r s j h).2 }

variable (K C) in
inductive RCall
  | game (x : p.Call K) | fix (s : S) (X : p.Fix C) | capsule (s : S) (j h : F) | kemSeed (a : P)
  | publicKey (a : P) | coins (s : S) (j h : F)
variable {p} (Y Sd Cn EK) in
abbrev RCall.Reply : p.RCall K C → Type
  | .game x => x.Reply Y
  | .fix .. => Option ((F → p.Coin) × ((v : V) → F → F → p.Pair v))
  | .capsule .. => C
  | .kemSeed _ => Option Sd
  | .publicKey _ => EK
  | .coins .. => Option Cn

variable {p kem}
/-- The ideal record of files with the capsules left out, which is the shape that the ideal game's step tests. -/
def shape (X : p.Fix C) : p.Fix K := { X with capsule := fun _ _ => none }
/-- The game's state, and the forged ciphertexts of each session's record. -/
abbrev RState (p : Setup F S U V P) (K C : Type) := p.State K × (S → Option (p.Fix C))
def rStep (rule : p.State K → S → V → Bool → Prop) (x : p.RCall K C) (σ : p.RState K C) : p.RState K C :=
  match x with
  | .game (.fix ..) => σ
  | .game y => (step σ.1 rule y, σ.2)
  | .fix s X => let g := step σ.1 rule (.fix s (shape X))
      (g, if g.fix s ≠ none ∧ σ.1.fix s = none then Function.update σ.2 s (some X) else σ.2)
  | _ => σ
/-- The shared key that party j takes from the listed ciphertext at the place h: it decapsulates the forged ciphertext
o, or else the helper's honest one. -/
def decOf (r : p.RDraws K Y Sd Cn) (s : S) (j h : F) (o : Option C) : K :=
  kem.decaps (kem.keygen (r.2.1 (p.party s j))).2 (o.getD (capsuleOf p kem r s j h).1)
/-- The key that party j derives at the place h, where dec gives the shared key of the listed ciphertext. -/
def rDerived (ω : p.Draws K Y) (dec : F → Option C → K) (X : p.Fix C) (s : S) (v : V) (j h : F) : K :=
  if h = 0 then trueKey ω s v j 0 else ω.key s v j h (dec h (if h ∈ X.forged then X.capsule j h else none))
/-- A vote's answer. -/
def rVote (ω : p.Draws K Y) (dec : F → Option C → K) (σ : p.RState K C) (s : S) (v : V) (j : F) : F → Option K :=
  fun h => (σ.1.deal s).bind fun D => (σ.2 s).bind fun X =>
    if (s, v, j) ∈ σ.1.votes ∧ h ∈ places D (shape (K := K) X) j then some (rDerived ω dec X s v j h) else none
def rReply (real : Bool) (r : p.RDraws K Y Sd Cn) (σ : p.RState K C) : (x : p.RCall K C) → x.Reply Y Sd Cn EK
  | .game (.vote s v j) => rVote (realize p kem r) (decOf (kem := kem) r s j) σ s v j
  | .game (.fix ..) => none
  | .game y => reply σ.1 real (realize p kem r) y
  | .fix s X => reply σ.1 real (realize p kem r) (.fix s (shape X))
  | .capsule s j h => (capsuleOf p kem r s j h).1
  | .kemSeed a => if a ∈ σ.1.corrupt then some (r.2.1 a) else none
  | .publicKey a => (kem.keygen (r.2.1 a)).1
  | .coins s j h => if h ∈ σ.1.exposed s then some (r.2.2 s j h) else none

variable [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype Y]
  [Nonempty Y] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn]
instance : Finite (p.RDraws K Y Sd Cn) := by
  have : Finite (S → F → F → Cn) := Pi.finite
  exact inferInstance
instance : Fintype (p.RDraws K Y Sd Cn) := .ofFinite _
abbrev RAdversary (p : Setup F S U V P) (K Y Sd Cn EK C α : Type) := Prog (p.RCall K C) (RCall.Reply Y Sd Cn EK) α
def rPlay (rule : p.State K → S → V → Bool → Prop) (real : Bool) (𝒜 : p.RAdversary K Y Sd Cn EK C α)
    (E : α → p.RDraws K Y Sd Cn → p.RState K C → Prop) : ℝ :=
  chance (fun r x σ => (rReply (kem := kem) real r (rStep rule x σ) x, rStep rule x σ)) ({}, fun _ => none) 𝒜 E

/-! ## IND-CCA and the reduction -/
/-- The reduction for the capsule c = (s, j, h). It plays the real game for 𝒜 with its own draws, but with the
challenge's encapsulation key as party j's and the challenge's ciphertext and key as capsule c. It reads honest capsules
by the keys that it encapsulated, and forged ones to that party by the oracle (at most 2f + 1 for each vote). The flag
real picks the world of the tests, and the claim uses the second world alone. It stops if party j is corrupted or c's
key becomes known, and says true if before that 𝒜 calls H(key; ·) at an address of c with the challenge's key, or a
forged ciphertext at c's own place decapsulates to it. -/
def toCca (rule : p.State K → S → V → Bool → Prop) (real : Bool) (𝒜 : p.RAdversary K Y Sd Cn EK C α)
    (c : S × F × F) (ek : EK) (x : C × K) : Prog C (fun _ => K) Bool := do
  let r ← sample (unif (p.RDraws K Y Sd Cn))
  let a0 := p.party c.1 c.2.1
  -- The planted capsules: c is the challenge; others to a0 are made under ek with own coins.
  let caps (s : S) (j h : F) : C × K :=
    if (s, j, h) = c then x else if p.party s j = a0 then kem.encaps ek (r.2.2 s j h) else capsuleOf p kem r s j h
  let ω : p.Draws K Y := { r.1 with secret := fun | .own a => r.1.secret (.own a) | .capsule s j h => (caps s j h).2 }
  -- flags: hit (the challenge's key was called while hidden) and stopped.
  let o ← 𝒜.serve (fun y (st : p.RState K C × Bool × Bool) =>
    let σ' := rStep rule y st.1
    let known := Known σ'.1 (.capsule c.1 c.2.1 c.2.2)
    let stop := st.2.2 || known || (a0 ∈ σ'.1.corrupt)
    match y with
    | .game (.hashKey s v j h κ) =>
        pure (ω.key s v j h κ, σ', st.2.1 || (!stop && decide ((s, j, h) = c ∧ κ = x.2)), stop)
    | .game (.vote s v j) =>
        (fun (ks : List (C × K)) => (rVote ω (fun h o => o.elim (ω.secret (.capsule s j h)) fun ct =>
            ((ks.find? (·.1 = ct)).map (·.2)).getD x.2) σ' s v j,
          σ', st.2.1 || (!stop && decide ((s, j) = (c.1, c.2.1) ∧ ((σ'.2 s).bind fun X =>
            if c.2.2 ∈ X.forged then X.capsule j c.2.2 else none).any fun ct => ct ≠ x.1 ∧ (ct, x.2) ∈ ks)), stop)) <$>
        (((σ'.2 s).map fun X => ((X.listed ∩ X.forged).toList.filterMap fun h => X.capsule j h)).getD []).mapM
          fun ct => if p.party s j = a0 then (fun k => (ct, k)) <$> (if ct = x.1 then pure x.2 else call ct)
            else pure (ct, kem.decaps (kem.keygen (r.2.1 (p.party s j))).2 ct)
    | .capsule s j h => pure ((caps s j h).1, σ', st.2.1, stop)
    | .kemSeed a => pure (if a ∈ σ'.1.corrupt ∧ a ≠ a0 then some (r.2.1 a) else none, σ', st.2.1, stop)
    | .publicKey a => pure (if a = a0 then ek else (kem.keygen (r.2.1 a)).1, σ', st.2.1, stop)
    | .coins s j h => pure (if h ∈ σ'.1.exposed s ∧ (s, j, h) ≠ c then some (r.2.2 s j h) else none, σ', st.2.1, stop)
    | .game (.fix ..) => pure (none, σ', st.2.1, stop)
    | .game z => pure (reply σ'.1 real ω z, σ', st.2.1, stop)
    | .fix s X => pure (reply σ'.1 real ω (.fix s (shape X)), σ', st.2.1, stop))
    (({}, fun _ => none), false, false)
  pure o.2.2.1

/-! ## The claims -/
variable (p K Y kem)
/-- Uniqueness with real capsules has the bound of the ideal game, for any KEM, secure or not. -/
def RUnique (N : ℕ) (ε : ℝ) : Prop := p.Ok N ε → ∀ rule real (𝒜 : p.RAdversary K Y Sd Cn EK C Unit) (n : ℕ),
  𝒜.Calls (· matches .game (.hashPad ..)) n →
    rPlay (kem := kem) rule real 𝒜 (fun _ r σ => OtherValue σ.1 (realize p kem r)) ≤
      (n + Fintype.card S * Fintype.card V * N ^ 2) * ε
/-- Secrecy with real capsules: both worlds follow one ideal game. The bound is the ideal game's own guesses and, for
each ordered pair of members of a committee, the reduction's advantage (run in the second world), a failed
decapsulation, and the guesses of its key: by calls of H(key; ·), and by the keys of other capsules to the same party,
which a copy of its ciphertext would read. -/
def RHidden (N : ℕ) (ε : ℝ) : Prop := p.Ok N ε → ∀ (𝒜 : p.RAdversary K Y Sd Cn EK C Bool) (n m : ℕ),
  𝒜.Calls (· matches .game (.hashKey ..) | .game (.hashPad ..)) n → 𝒜.Calls (· matches .game (.hashSeed ..)) m →
    |rPlay (kem := kem) Safe true 𝒜 (fun b _ _ => b = true) - rPlay (kem := kem) Safe false 𝒜 (fun b _ _ => b = true)| ≤
      n / Fintype.card K + m / Fintype.card F ^ p.a +
        ∑ c ∈ Finset.univ.filter (fun c : S × F × F => c.2.1 ∈ p.committee c.1 ∧ c.2.2 ∈ p.committee c.1),
          (|kem.cca (toCca (kem := kem) Safe false 𝒜 c) true - kem.cca (toCca (kem := kem) Safe false 𝒜 c) false| +
            kem.fails + (n + 2 * Fintype.card S * N ^ 2) / Fintype.card K)
/-- Completeness, on any draws. If the capsules of party j's honest listed helpers decapsulate, the keys that j derives
hold a field that passes and gives P_v(j). -/
def RComplete : Prop := ∀ (r : p.RDraws K Y Sd Cn) s (D : p.Deal) (X : p.Fix C) v j,
  X.listed.card = 2 * p.f s + 1 → 0 ∉ X.listed → X.forged.card ≤ p.f s → j ∉ D.forged →
  (∀ h ∈ X.listed \ X.forged, decOf (kem := kem) r s j h none = (capsuleOf p kem r s j h).2) →
    let ω := realize p kem r; let ks := rDerived ω (decOf (kem := kem) r s j) X s v j
    ∃ J, Passes ω s D (shape X) v j J ks ∧ read ω s D (shape X) v j J ks = point ω s D v j
/-- The claims with real capsules. -/
def RClaim : Prop := (∀ N ε, p.RUnique K Y kem N ε ∧ p.RHidden K Y kem N ε) ∧ p.RComplete K Y kem
end Seed.Setup
