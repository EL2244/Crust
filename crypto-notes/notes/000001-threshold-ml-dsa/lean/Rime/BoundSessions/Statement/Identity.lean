import Rime.BoundSessions.Statement.FlagsClaims
import Rime.BoundSessions.Statement.IdentityForgers
import Rime.BoundSessions.Statement.Numbers
import Rime.Proof.Identity.MoreClaims
/-! # Bound sessions: the bounds with identity keys under EUF-CMA of the hedged signer

The right sides are those of Rime.BoundSessions.Statement.Claims, with each sum of terms euf replaced by the sum of
the prices at the hedged advantage of the forger. δ bounds the chance that the signer of identity keys gives up, and d
is the signature that a forger returns when it has none. The closed form adds 2 n ((2 N + 4) δ + (1 + qRun / 2^22) ε)
to each party's terms, as for the plain game. The forgers are quantum programs on each face, with counted requests, by
Rime.BoundSessions.Statement.ForgerRows. In the inner game the step is claimed on typed oracles alone (Terms). The
clauses on typed oracles and on bytes end at the distinguisher of ML-KEM-1024 that draws a seed for each run in its
first step (toPair). -/
open Rime.Encoding Rime.Model.Closed
namespace Rime.BoundSessions.Encoding
export Rime.Encoding (Wire members wide)
end Rime.BoundSessions.Encoding
namespace Rime.BoundSessions.Recorded
export Rime.Recorded (Released heads zero)
end Rime.BoundSessions.Recorded
namespace Rime.BoundSessions.Identity
export Rime.Identity (hedged)
end Rime.BoundSessions.Identity
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Fit HonestParty Pos calls work)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Model
export Rime.Model (Counts Tests setting Identity.Premise Identity.Three Output Released Wired claim counting)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Closed
export Rime.Model.Closed (Advantages Capped eps expo side size)
end Rime.BoundSessions.Model.Closed
namespace Rime.BoundSessions.Model.Flags

end Rime.BoundSessions.Model.Flags
namespace Rime.BoundSessions.Model.Identity
export Rime.Model.Identity (Premise Rarely Three added)
end Rime.BoundSessions.Model.Identity
namespace Rime.BoundSessions.Bound
export Rime.Bound (Choice EachMasked Fit)
end Rime.BoundSessions.Bound
namespace Rime.BoundSessions.Bound

end Rime.BoundSessions.Bound
namespace Rime.BoundSessions.Whole
export Rime.Whole (Wired moved weight)
end Rime.BoundSessions.Whole
namespace Rime.BoundSessions.Wide
export Rime.Wide (hidden of zero)
end Rime.BoundSessions.Wide
noncomputable section
namespace Rime.BoundSessions.Model.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Bound Rime.BoundSessions.Keygen Rime.BoundSessions.Identity
open Rime.BoundSessions.Model.Identity (whole wide heading)
open Rime.Model.Identity (Rarely added)
variable {ρ : Row} {W : World ρ.n}

/-- The terms of the inner game on typed oracles. -/
def termsMasked (δ : ℝ) (d : W.identity.Sig) (C' : PieceSet (setting ρ W)) (y : Choice) (c : Win) (ld : Fin ρ.n) (A : Attacker (signer ρ W))
    (v : Gains) (N : ℕ) : ℝ := whole (signer ρ W) δ d (Share.work ρ) c C' ld A v N (masked C' y)
/-- The adversary of the inner game, from the typed face. -/
def fromTyped (A : Player (_root_.Rime.BoundSessions.Model.typed (signer ρ W)) (Output ρ W)) : Attacker (signer ρ W) := (toTyped ρ W).run ((down ρ W _).run A)
/-- The same from the face on bytes. -/
def fromBytes {C : Whole.Coding (signer ρ W)} {whole : Bool} (A : Player (_root_.Rime.BoundSessions.Model.bytes C whole) (Output ρ W)) : Attacker (signer ρ W) :=
  (Whole.toTyped C whole).run ((toBytes C whole).run ((down ρ W _).run A))
/-- The same from both functions, with SHAKE128 still shown. -/
def fromBoth {C : Whole.Coding (signer ρ W)} (A : Player (_root_.Rime.BoundSessions.Model.both C) (Output ρ W)) : Wide.Attacker (signer ρ W) :=
  (Wide.toWide C).run ((toBoth C).run ((down ρ W _).run A))
section
variable (δ : ℝ) (d : W.identity.Sig) (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) (y : Choice) (weak : Bool)
/-- The right side on typed oracles. -/
def onTyped (A : Player (_root_.Rime.BoundSessions.Model.typed (signer ρ W)) (Output ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  zero W v N + termsMasked δ d C' y (claim weak) ld (fromTyped A) v N
/-- The right side on bytes. -/
def onBytes {w : Wire (setting ρ W)} {whole : Bool} (A : Player (_root_.Rime.BoundSessions.Model.bytes (code w) whole) (Output ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  let u := v.under (Whole.weight whole) 0
  zero W v N + (termsMasked δ d C' y (claim weak) ld (fromBytes A) u N + heading (signer ρ W) δ d (Share.work ρ) (fromBytes A) u N)
/-- The right side for the party h on both functions. -/
def onBoth {w : Wire (setting ρ W)} (A : Player (_root_.Rime.BoundSessions.Model.both (code w)) (Output ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  zero W v N + Wide.hidden v (30 * calls (setting ρ W) (Share.work ρ) N)
    (wide (signer ρ W) δ d (Share.work ρ) C' ld (masked C' y) (claim weak) (fromBoth A) v N +
      heading (signer ρ W) δ d (Share.work ρ) ((Wide.toMat _).run (fromBoth A)) (v.under (· + 1) 0) N)
/-- The sum of these right sides over the honest parties. -/
def onFewest {w : Wire (setting ρ W)} (A : Player (_root_.Rime.BoundSessions.Model.both (code w)) (Output ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  ∑ h ∈ univ \ W.C, onBoth (W := counting W h) δ d C' ld y weak (moved h A) v N
end

/-- Each adversary that the layers make from the forgery game is Hedged. -/
def Faced : Prop := ∀ (ρ : Row) (W : World ρ.n), let P (B : Attacker (signer ρ W)) := Hedged B ∧ Hedged ((Whole.toRec _).run B)
  (∀ A, P (fromTyped A)) ∧ ∀ C : Whole.Coding (signer ρ W), (∀ whole A, P (fromBytes (C := C) (whole := whole) A)) ∧
    ∀ A, P ((Wide.toMat _).run (fromBoth (C := C) A))
/-- The right sides with named rnd are at most the right sides of this module. -/
def Raised : Prop := EachMasked fun ρ W C' ld y => ∀ δ d weak (v : Gains) N, Rarely W.identity δ → Pos v →
  (∀ A, v.Bounds Sum.isLeft A → Sends Sum.isLeft A N → Model.onTyped C' ld y weak A v N ≤ onTyped δ d C' ld y weak A v N) ∧
  ∀ w : Wire (setting ρ W), (∀ whole (A : Player (_root_.Rime.BoundSessions.Model.bytes (code w) whole) _), v.Bounds Sum.isLeft A → Sends Sum.isLeft A N →
    Model.onBytes C' ld y weak A v N ≤ onBytes δ d C' ld y weak A v N) ∧
  ∀ A : Player (_root_.Rime.BoundSessions.Model.both (code w)) _, v.Bounds Sum.isLeft A → Sends Sum.isLeft A N →
    Model.onBoth C' ld y weak A v N ≤ onBoth δ d C' ld y weak A v N ∧
    (Wired w → Model.onFewest C' ld y weak A v N ≤ onFewest δ d C' ld y weak A v N)
/-- In the inner game on typed oracles, the bounds for the three wins hold for Hedged adversaries. -/
def Terms : Prop := EachMasked fun ρ W C' ld y => ∀ δ d A v N, Rarely W.identity δ → Pos v → v.Bounds Call.isOra A →
  Sends Call.isOra A N → Hedged A →
  (∀ c, Bound.termsMasked solvers C' y c ld A v N ≤ termsMasked δ d C' y c ld A v N ∧
    (BoundSessions.game _ c).chance A ≤ termsMasked δ d C' y c ld A v N) ∧
  (Recorded.game _ Recorded.Released).chance A ≤ termsMasked δ d C' y .released ld A v N +
    max 0 (v.search 1 ((16 * ρ.K + 12) * (N + 2)) (1 / 2 ^ 384))
/-- The frame of the bounds, for the adversaries and gains that meet P. -/
def Each (P : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop) : Prop :=
  EachMasked fun ρ W C' ld y => ∀ δ d (x : Tests) (k : Counts) weak (v : Gains) N, Rarely W.identity δ → x.Ok ρ → k.Under W →
    (∀ A, P Sum.isLeft A v → Sends Sum.isLeft A N → chance x (_root_.Rime.BoundSessions.Model.typed _) k False weak A ≤ onTyped δ d C' ld y weak A v N) ∧
    ∀ w, Wired w → (∀ whole A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      chance x (_root_.Rime.BoundSessions.Model.bytes (code w) whole) k False weak A ≤ onBytes δ d C' ld y weak A v N) ∧
    ∀ A, P Sum.isLeft A v → Sends Sum.isLeft A N → chance x (_root_.Rime.BoundSessions.Model.both (code w)) k False weak A ≤ onBoth δ d C' ld y weak A v N ∧
      chance x (_root_.Rime.BoundSessions.Model.both (code w)) k True weak A ≤ onFewest δ d C' ld y weak A v N
/-- The bounds for any gains that bound the adversary. -/
def Bound : Prop := Each fun o A v => Pos v ∧ v.Bounds o A
/-- The bounds for classical adversaries with q oracle calls. -/
def Counted : Prop := Each fun o A v => ∃ q, v = Gains.counted q ∧ ∀ i, Law.Calls o (A i) q
/-- The bounds for the shadow of a quantum adversary with q calls in d layers and h classical calls. -/
def Quantum : Prop := Each fun {I Q α R} o A v =>
  ∃ (F : _root_.Quantum.Attacker I Q R α) (q d h : ℕ), v = Gains.quantum q d h ∧ A = F.shadow ∧ F.Caps o 1 q d h
/-- The bound for the win that counts the adversary's hash calls itself, on both functions. -/
def Printed : Prop := EachMasked fun ρ W C' ld y => ∀ δ d (x : Tests) (k : Counts) weak N, Rarely W.identity δ → x.Ok ρ → k.Under W →
  ∀ w, Wired w → ∀ A out, Sends Sum.isLeft A N →
  printed x (_root_.Rime.BoundSessions.Model.both (code w)) k True weak A ≤ onFewest δ d C' ld y weak (capped k out A) (Gains.counted k.qH) N

section
open Rime.BoundSessions Rime.BoundSessions.Model.Closed
/-- The hedged forger of party i's identity key, from key generation. -/
def hedgedForger (i : HonestParty (setting ρ W)) (d : W.identity.Sig) (B : Inner ρ W) := forger (signer ρ W) i d (keyStage B)
/-- The hedged forger of party i's identity key, from the check of recovery data against the heads. -/
def hedgedForgerHeads (i : HonestParty (setting ρ W)) (d : W.identity.Sig) (B : Inner ρ W) :=
  forger (signer ρ W) i d ((Whole.toRec (signer ρ W)).run (keyStage B))
/-- The numbers cover the advantages of the reductions, with the hedged advantages for the identity keys. -/
structure Covers (d : W.identity.Sig) (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) (weak : Bool) (B : Inner ρ W) (ε : ℝ)
    (a : Advantages) : Prop where
  identity : ∑ i, hedged W.identity (hedgedForger i d B) + ∑ i, hedged W.identity (hedgedForgerHeads i d B) ≤ a.identity
  kem : ∀ r, ∑ j ∈ range (ρ.n ^ 2), ∑ i, cca W.kem (kemDistinguisher weak C' ld r j i B) ≤ a.kem r
  prf : ∀ r, ∑ i, prf W.prf (prfDistinguisher weak C' ld r i B) ≤ a.prf r
  mlwe : ∀ r, mlweAt ρ.dist.exact (mlweDistinguisher 480 weak C' ld r B) ≤ a.mlwe r
  last : ∀ r, selfTarget (selfTargetSolver 480 C' ld r B) ^ expo ≤ a.last r ∨
    forge (fun _ => unif _) (keyOnlyForger 480 C' ld r B) ^ expo + ε ≤ a.last r
/-- The classical bound with numbers. The first part bounds the runs of some honest party, and the second those of the
party h. -/
def Closed : Prop := ∀ ρ ∈ Rime.allowed, ∀ (W : World ρ.n) (C' : PieceSet (setting ρ W)) ld, Bound.Fit C' ld → Capped W →
  ∀ δ d (x : Tests) (k : Counts) weak q N w (A : Player (_root_.Rime.BoundSessions.Model.both (code w)) (Output ρ W)), Rarely W.identity δ → x.Ok ρ → k.Under W →
    Wired w → (∀ i, Law.Calls Sum.isLeft (A i) q) → Sends Sum.isLeft A N → let ε := eps (Closed.size ρ q N)
    (∀ a : Fin ρ.n → Advantages, (∀ h ∉ W.C, Covers (W := counting W h) d C' ld weak (inner h A) ε (a h)) →
      chance x _ k True weak A ≤ ∑ h ∈ univ \ W.C, (Closed.side ρ W weak ε (a h) + added ρ W N δ ε)) ∧
    ∀ a, Covers d C' ld weak (Closed.direct A) ε a → chance x _ k False weak A ≤ Closed.side ρ W weak ε a + added ρ W N δ ε
end

/-- The frame of the bounds, for the adversaries and gains that meet P, with accept bits first. -/
def FlagsEach (P : Premise) : Prop :=
  EachMasked fun ρ W C' ld y => ∀ δ d (x : Tests) (k : Counts) weak (v : Gains) N, Rarely W.identity δ → x.Ok ρ → k.Under W →
    (∀ A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      Flags.chance x (_root_.Rime.BoundSessions.Model.typed _) k False weak A ≤ onTyped δ d C' ld y weak (Flags.lifted A) v N) ∧
    ∀ w, Flags.Wired w → (∀ whole A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      Flags.chance x (_root_.Rime.BoundSessions.Model.bytes (code w) whole) k False weak A ≤ onBytes δ d C' ld y weak (Flags.lifted A) v N) ∧
    ∀ A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      Flags.chance x (_root_.Rime.BoundSessions.Model.both (code w)) k False weak A ≤ onBoth δ d C' ld y weak (Flags.lifted A) v N ∧
      Flags.chance x (_root_.Rime.BoundSessions.Model.both (code w)) k True weak A ≤ onFewest δ d C' ld y weak (Flags.lifted A) v N
/-- Printed, with accept bits first. -/
def FlagsPrinted : Prop := EachMasked fun ρ W C' ld y => ∀ δ d (x : Tests) (k : Counts) weak N, Rarely W.identity δ → x.Ok ρ → k.Under W →
  ∀ w, Flags.Wired w → ∀ A out, Sends Sum.isLeft A N →
  Flags.printed x (_root_.Rime.BoundSessions.Model.both (code w)) k True weak A ≤ onFewest δ d C' ld y weak (capped k out (Flags.lifted A)) (Gains.counted k.qH) N
/-- The claims together. -/
def Claims : Prop := Faced ∧ Raised ∧ Terms ∧ Bound ∧ Counted ∧ Quantum ∧ Printed ∧ Closed ∧
  (Three FlagsEach ∧ FlagsPrinted)
end Rime.BoundSessions.Model.Identity
