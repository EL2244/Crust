import Rime.Mldsa87.Masked.Statement
/-! # The masked form at ML-DSA-87: the bound as a number, at one run of key generation

Sized bounds a quantum adversary's chance in the inner game on typed oracles by 2^-68, within the caps of Capped and
Within, if the reductions' advantages are small. The number is loose. It takes one run of the fixed party h, whose
certification each key needs, so it covers one key generation with no restart. The caps count the adversary's calls
and no lattice work, so the caps and the premise on lattice advantages need not describe one adversary. Identity keys
enter by the game whose forger names rnd, here and in the other numbers for quantum adversaries. Searches for a
32-byte secret or for a challenge stay under the premises (Rime.Mldsa87.Witness.PricedStatement). With advantage taken
as calls over price (security/margins.md), a solver's own calls counted and core-SVP prices, all premises are met for
a classical sieve. For a quantum sieve ML-KEM-1024 comes to as much as 2^-95.6, above 2^-102, at ten rows with six or
more parties (on typed oracles; estimated, code/calc/terms/premise_prices.py). -/
open Rime.Mldsa87.MaskedForm.Recorded
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Bound
open Classical Finset Shared.Games Common Rime.Mldsa87.Keygen
/-- The choices behind the numbers: the order 1,024 for ideal rejection at stock pieces and 64 at Gaussian pieces, the
order 2^18 for masks, and 480 tries for an attempt. -/
def chosen (ρ : Row) : Choice := ⟨if ρ.dist = .uniform then 1024 else 64, 2 ^ 18, 480⟩
/-- One run of the party h, at most 2^24 runs in all and 2^92 offers, and 2^68 commitments and 2^64 sessions under a key. -/
def Capped {n : ℕ} (W : World n) : Prop := W.qG = 1 ∧ W.qRun ≤ 2 ^ 24 ∧ W.qOff ≤ 2 ^ 92 ∧ W.qC ≤ 2 ^ 68 ∧ W.qS ≤ 2 ^ 64
/-- The caps on q quantum calls in d layers, h classical calls and N messages. -/
def Within (q d h N : ℕ) : Prop := d ≤ q ∧ q ≤ 2 ^ 120 ∧ d * q ≤ 2 ^ 150 ∧ h ≤ 2 ^ 90 ∧ N ≤ 2 ^ 93
/-- The advantages against the identity scheme, ML-KEM-1024 and F are at most ε, and for the strong win that in MSIS is at
most δ. -/
def HardKey {G : Setting} (T : Signer G) (c : Win) (C' : PieceSet G) (ld : Party G) (A : Attacker T) (ε δ : ℝ) : Prop :=
  (∀ i, euf G.W.identity ((toSigner G.W.identity i).run ((Shell.toEuf T).run A)) ≤ ε) ∧ ∀ r < G.W.qG, let B := (upper C' ld T r).run A
    (∀ j i, cca G.W.kem ((toPair G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run B)) ≤ ε) ∧
    (∀ i, prf G.W.prf ((toKey G.W.prf i).run ((toPrf T c C' ld).run B) ()) ≤ ε) ∧
    (c = .strong → Strong.msis ((Sess.toMsis T C').run ((toDealt T C' ld r).run A)) ≤ δ)
/-- The advantages in MLWE at the law of a piece and in SelfTargetMSIS are at most δ. -/
def HardBox (F : Core.Frame) (weak : Bool) (E : Core.Caller F.t) (δ : ℝ) : Prop :=
  mlweAt F.dist.exact ((Core.toKey F (.claim weak)).run E) ≤ δ ∧ selfTarget ((Core.toSis F).run E) ≤ δ
/-- Each advantage that termsMasked needs is at most δ in a lattice problem of the key, with the end at SelfTargetMSIS,
and otherwise at most ε. -/
def HardMasked {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n) (c : Win) (A : Attacker (Masked.signer ρ W))
    (ε δ : ℝ) : Prop := HardKey _ c C' ld A ε δ ∧ ∀ r < W.qG,
  HardBox (Core.Many.frame ρ W 480) (c = .weak) ((Core.Many.toIdeal C').run ((Share.toSums C').run ((toDealt _ C' ld r).run A))) δ
/-- The adversary has q quantum calls in d layers, h classical calls and at most N messages, within the caps. -/
def Keeps {G : Setting} {T : Signer G} (A : Foe T) (q d h N : ℕ) : Prop :=
  Within q d h N ∧ A.Caps Call.isOra 1 q d h ∧ Sends Call.isOra A.shadow N
/-- Each win has a chance of at most 2^-68, if the lattice advantages are at most 2^-75, the others at most 2^-102, and a
piece is kept at a rate of 1/2 or more. The rate is 1 except at the seven Gaussian rows with T = N. There no claim
shows the premise, and the measured rate is 0.76 or more. -/
def Sized : Prop :=
  ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)) ld (A : Foe _) q d h N, Fit C' ld → Capped W → Keeps A q d h N →
    1 / 2 ≤ Core.passRate (Masked.setting ρ W) → ∀ c, HardMasked C' ld c A.shadow (1 / 2 ^ 102) (1 / 2 ^ 75) →
    (game _ c).chance A.shadow ≤ 1 / 2 ^ 68 ∧ (c = .released → (Recorded.game _ Released).chance A.shadow ≤ 1 / 2 ^ 68)
/-- The caps of Capped are met with equality. -/
def Full {n : ℕ} (W : World n) : Prop := W.qG = 1 ∧ W.qRun = 2 ^ 24 ∧ W.qOff = 2 ^ 92 ∧ W.qC = 2 ^ 68 ∧ W.qS = 2 ^ 64
/-- The premises of Sized are met at once, with all advantages 0, at a row 2 of 3 with one corrupt party, where the rate
is 1 by definition. The proof takes toy primitives and an adversary that makes no call and sends no message. -/
def Idle : Prop :=
  ∃ ρ ∈ rows, ρ.t = 2 ∧ ρ.n = 3 ∧ ∃ (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n) (A : Foe (Masked.signer ρ W)),
    #W.C = 1 ∧ Fit C' ld ∧ Full W ∧ Keeps A (2 ^ 120) (2 ^ 30) (2 ^ 90) (2 ^ 93) ∧ Core.passRate (Masked.setting ρ W) = 1 ∧
    ∀ c, HardMasked C' ld c A.shadow 0 0
end Rime.Mldsa87.MaskedForm.Bound
