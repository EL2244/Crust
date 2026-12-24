import Seed.Statement.SessionSeeded
/-! # The session with signatures on digests

The games of Seed.Statement.SessionSigned and SessionSeeded for schemes that sign as the protocol does: a post through
its digest H(post), a post X of another protocol, such as the root of keys, in the same way, and an outside message O,
such as a vote, whole. The tag of the sum Dp ⊕ O stands for FIPS 204's context string, which keeps the two kinds
apart. H is any fixed function. The claims are those of the two files, with Forge for the schemes on digests and one
more term: two posts that the game checks or signs share a digest. The game itself finds this collision. Secrecy pays
each term twice. At a fixed H the reductions draw no table of H, and Seed.Statement.LazySession covers them, since it
speaks of all schemes. For a random oracle the collision has chance Clash at most (Birthday), and each EUF-CMA term
belongs to one reduction that draws H whole (Joined). No lazy form is proved for it. Seed.Whole.at_size gives the bounds
in the mean over H at 25 parties. At 128 parties, 2^64 calls and 48 bytes Clash is below 2^-238, beside Collide near 2^-236 and
failures near 2^-127. It counts N + 1 posts for each call, so it reaches 1 at about 2^183 calls.

What stays outside. A join with keyed views also holds the phase key, which Seed.Statement.EpochReal carries as a
label of the session key. In the protocol the digest of a dealing or a file is also its id, and the context holds a
digest of the attempt, so these posts are a variant that no claim here covers. H reads posts, so a one-to-one encoding
in bytes, which keeps the protocols' posts apart, is assumed, and malformed posts with valid signatures are outside.
The chain and the draw of seeds stay ideal, EUF-CMA is the game of Seed.Statement.Sig with no instance by ML-DSA, and
adversaries are classical. FIPS 204 (section 5.4) asks for 48 bytes of digest with ML-DSA-65 and 64 with ML-DSA-87.
The session keys sign 48, since one collision term serves all keys and the level aimed at is that of ML-DSA-65. -/
noncomputable section
namespace Seed.Session.Real
open Classical Finset Common Seed.Session.Frame
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col Sd Cn EK DK Ct VK : Type} {k : ℕ} {Y α : Type}
  [Fintype VK] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k} {Dg : Type}
  {Ss SK X O Rn Sg Dp Gs Lg : Type} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K]
  [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd]
  [Nonempty Sd] [Fintype Cn] [Nonempty Cn] [Fintype Ss] [Nonempty Ss] [Fintype Gs] [Nonempty Gs] [Fintype Lg]
  [Nonempty Lg] (sig : Option (Pr ⊕ P) → Sig Ss VK SK (Dp ⊕ O) Rn Sg) (H : Signable w Dg ⊕ X → Dp) (real : Bool)
  (kem : Kem Sd Cn EK DK Ct K)

/-- A post of the session or of another protocol, as a message. -/
def asMsg : Signable w Dg ⊕ X → Msg w Dg (X ⊕ O) := Sum.map id .inl
/-- Posts go through H, and outside messages stay whole. -/
def route : Msg w Dg (X ⊕ O) → Dp ⊕ O
  | .inl m => .inl (H (.inl m)) | .inr (.inl x) => .inl (H (.inr x)) | .inr (.inr o) => .inr o
def hashing (b : Option (Pr ⊕ P)) : Sig Ss VK SK (Msg w Dg (X ⊕ O)) Rn Sg := (sig b).hashed (route H)
/-- A call of xs handed in a signature on m under a holder's key, or had m signed. -/
def Met (sg : Option (Pr ⊕ P) → Sig Ss VK SK (Msg w Dg O) Rn Sg) (y : SDraws w Dg Y Ss) (xs : List (SCall w Dg O Rn Sg))
    (m : Msg w Dg O) : Prop := ∃ x ys, x :: ys <:+ xs ∧
  ((∃ o ∈ offered (keysOf sg y.2) _ y.1.2 (sState sg kem y ys) x, o.2.1 = m) ∨
    ∃ r ∈ asked sg (keysOf sg y.2) _ y.1.2 (sState sg kem y ys) x, r.1.2 = m)
/-- The chance that two posts that the game met share a digest. -/
def clashes (𝒜 : SAdversary w Dg Y Ss (X ⊕ O) Rn Sg α) : ℝ :=
  chance (fun y x xs => (sAnswer (hashing sig H) real kem y xs x, x :: xs)) [] 𝒜 fun _ y xs =>
    ∃ m m', m ≠ m' ∧ H m = H m' ∧ Met kem (hashing sig H) y xs (asMsg m) ∧ Met kem (hashing sig H) y xs (asMsg m')
/-- The reduction for the holder a, against the scheme on digests. -/
def toEufAt (a : Pr ⊕ P) (𝒜 : SAdversary w Dg Y Ss (X ⊕ O) Rn Sg α) :=
  Sig.onDigests (route H) (toEuf (hashing sig H) real kem a 𝒜)
/-- Forge for the schemes on digests, and a collision. -/
def hforge (𝒜 : SAdversary w Dg Y Ss (X ⊕ O) Rn Sg α) : ℝ :=
  ∑ a : Pr ⊕ P, (sig (some a)).euf (toEufAt sig H real kem a 𝒜) + keysMeet sig + clashes sig H real kem 𝒜

variable (Y Gs Lg) in
/-- Each event keeps its chance up to hforge, the reduction asks for the key and one signature a call at most, and the
five bounds hold with hforge for Forge, on drawn and on expanded secrets. -/
def HClaim : Prop := (∀ (α : Type) real (𝒜 : SAdversary w Dg Y Ss (X ⊕ O) Rn Sg α),
    (∀ E, |sPlay (hashing sig H) real kem 𝒜 E - kPlay real kem (unsign (hashing sig H) 𝒜) E| ≤
      hforge sig H real kem 𝒜) ∧
    ∀ a q, 𝒜.Calls (fun _ => true) q → (toEufAt sig H real kem a 𝒜).Calls (fun _ => true) (q + 1)) ∧
  SBounds Y (hashing sig H) kem (fun _ real => hforge sig H real kem) ∧
  XBounds Y Gs Lg (hashing sig H) kem fun _ real => hforge sig H real kem

/-- For schemes of ML-DSA's shape, each with its own expansion g and keyed hash prf, each key pays the game with fresh
coins, a PRF and a generator. -/
def HShaped {Cs Kk Sc : Type} [Fintype Dp] [Fintype O] [Fintype Rn] [Fintype Cs] [Nonempty Cs] [Fintype Kk]
    [Nonempty Kk] [Fintype Sc] [Nonempty Sc] (core : Option (Pr ⊕ P) → Sig Sc VK SK (Dp ⊕ O) Cs Sg)
    (prf : Option (Pr ⊕ P) → Kk → VK × (Dp ⊕ O) × Rn → Cs) (g : Option (Pr ⊕ P) → Ss → Kk × Sc) (Y : Type) [Fintype Y]
    [Nonempty Y] : Prop :=
  let sig b := ((core b).keyed (prf b)).expanded (g b)
  ∀ (α : Type) real (𝒜 : SAdversary w Dg Y Ss (X ⊕ O) Rn Sg α), hforge sig H real kem 𝒜 ≤
    ∑ a : Pr ⊕ P, (core (some a)).shapedBound (prf (some a)) (toEufAt sig H real kem a 𝒜) (g (some a)) +
      keysMeet sig + clashes sig H real kem 𝒜

/-! ## A random oracle in the place of H -/
/-- An adversary that may also call H, with these calls answered. -/
def withHash {Q : Type} {R : Q → Type} (𝒜 : Prog (Q ⊕ Signable w Dg ⊕ X) (Two R fun _ => Dp) α) : Prog Q R α :=
  𝒜.via fun | .inl x => call x | .inr m => pure (H m)
instance : Finite (Signable w Dg) := by
  have : Finite (Pairs p) := Pi.finite
  have : Finite (Point p w.τ) := inferInstance
  have : Finite (F → Option (Cn × Option (Point p w.τ))) := Pi.finite
  have : Finite (F → Option (Ct × Pairs p)) := Pi.finite
  have : Finite (Option ((F → Dg) × Shown p)) := inferInstance
  have : Finite (Body p (τ w Dg)) := .of_injective (β := (EK × (Pr ⊕ VK)) ⊕ ((F → Dg) × (F → Fin k → F)) ⊕
      (F → Option (Bool × Dg)) ⊕ (F → Option (Cn × Option (Point p w.τ))) ⊕ (F → Option (Ct × Pairs p)) ⊕
      Option p.Coin ⊕ Option ((F → Dg) × Shown p) ⊕ Option (Col → F) ⊕ Option Dg)
    (fun | .join a b => .inl (a, b) | .deal d => .inr (.inl d) | .state x => .inr (.inr (.inl x))
         | .answer x => .inr (.inr (.inr (.inl x))) | .file x => .inr (.inr (.inr (.inr (.inl x))))
         | .coin x => .inr (.inr (.inr (.inr (.inr (.inl x)))))
         | .spread x => .inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))
         | .gather x => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))
         | .echo => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr none)))))))
         | .show x => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (some x))))))))) fun a b h => by
      cases a <;> cases b <;> simp_all
  have : Finite (Ctx (S := S) (τ w Dg)) := .of_injective (β := S ⊕ Dg ⊕ Dg ⊕ Dg)
    (fun | .sid s => .inl s | .run r => .inr (.inl r) | .counted c => .inr (.inr (.inl c))
         | .echoed e => .inr (.inr (.inr e))) fun a b h => by cases a <;> cases b <;> simp_all
  exact inferInstance
variable [Fintype Dp] [Nonempty Dp] [Fintype X]
instance : Fintype (Signable w Dg ⊕ X → Dp) := have : Finite (Signable w Dg ⊕ X → Dp) := Pi.finite; .ofFinite _
/-- Adversaries that may call H, on drawn and on expanded secrets. -/
abbrev HAdversary (w : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k) (Dg Y Ss X O Rn Sg Dp α : Type) :=
  Prog (SCall w Dg (X ⊕ O) Rn Sg ⊕ Signable w Dg ⊕ X) (Two (SCall.Reply Y Ss) fun _ => Dp) α
abbrev HXAdversary (w : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k) (Dg Y Ss X O Rn Sg Gs Lg Dp α : Type) :=
  Prog (XCall w Dg (X ⊕ O) Rn Sg Gs Lg ⊕ Signable w Dg ⊕ X) (Two (XCall.Reply Y Ss) fun _ => Dp) α
/-- The mean over a uniform H. -/
def meanH (g : (Signable w Dg ⊕ X → Dp) → ℝ) : ℝ := (∑ H, g H) / Fintype.card (Signable w Dg ⊕ X → Dp)
/-- The term Clash for q calls in committees of at most N: each call hashes N + 1 posts at most. -/
def clash (Dp : Type) [Fintype Dp] (N q : ℕ) : ℝ := ((N + 1) * q) ^ 2 / Fintype.card Dp
/-- The reduction for the holder a that draws H, for the adversaries ℬ H. -/
def toEufDrawn (a : Pr ⊕ P) (ℬ : (Signable w Dg ⊕ X → Dp) → SAdversary w Dg Y Ss (X ⊕ O) Rn Sg α) :=
  sample (unif (Signable w Dg ⊕ X → Dp)) >>= fun H => toEufAt sig H real kem a (ℬ H)
/-- Forge and Clash for a random oracle. -/
def rforge (N q : ℕ) (ℬ : (Signable w Dg ⊕ X → Dp) → SAdversary w Dg Y Ss (X ⊕ O) Rn Sg α) : ℝ :=
  ∑ a : Pr ⊕ P, (sig (some a)).euf (toEufDrawn sig real kem a ℬ) + keysMeet sig + clash Dp N q
variable (w Dg Y X Gs Lg)
/-- For a uniform H, the mean chance of a collision is at most Clash, on drawn and on expanded secrets. -/
def Birthday : Prop := ∀ (α : Type) real N q, 1 ≤ N → (∀ s, #(p.committee s) ≤ N) →
  (∀ 𝒜 : HAdversary w Dg Y Ss X O Rn Sg Dp α, 𝒜.Calls (fun _ => true) q →
    meanH (fun H => clashes sig H real kem (withHash H 𝒜)) ≤ clash Dp N q) ∧
  ∀ 𝒜 : HXAdversary w Dg Y Ss X O Rn Sg Gs Lg Dp α, 𝒜.Calls (fun _ => true) q →
    meanH (fun H => clashes sig H real kem (toSigned (withHash H 𝒜))) ≤ clash Dp N (3 * q)
/-- With a random oracle for H, the mean of the term that HClaim adds is at most rforge, so each event keeps its chance
up to rforge on drawn secrets. On expanded secrets only this mean is bounded, by rforge for 3 q calls. -/
def Joined : Prop := ∀ (α : Type) real N q, 1 ≤ N → (∀ s, #(p.committee s) ≤ N) →
  (∀ 𝒜 : HAdversary w Dg Y Ss X O Rn Sg Dp α, 𝒜.Calls (fun _ => true) q →
    meanH (fun H => hforge sig H real kem (withHash H 𝒜)) ≤ rforge sig real kem N q (withHash · 𝒜) ∧
    ∀ E, |meanH (fun H => sPlay (hashing sig H) real kem (withHash H 𝒜) E) -
      meanH fun H => kPlay real kem (unsign (hashing sig H) (withHash H 𝒜)) E| ≤
        rforge sig real kem N q (withHash · 𝒜)) ∧
  ∀ 𝒜 : HXAdversary w Dg Y Ss X O Rn Sg Gs Lg Dp α, 𝒜.Calls (fun _ => true) q →
    meanH (fun H => hforge sig H real kem (toSigned (withHash H 𝒜))) ≤
      rforge sig real kem N (3 * q) fun H => toSigned (withHash H 𝒜)
end Seed.Session.Real
