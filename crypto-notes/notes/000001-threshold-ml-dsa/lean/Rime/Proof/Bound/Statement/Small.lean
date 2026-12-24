import Rime.Proof.Bound.Statement
open Rime.Recorded
noncomputable section
namespace Rime.Bound
open Classical Finset Shared.Games Common Rime.Keygen
def chosen : Choice := ⟨1024, 2 ^ 18, 480⟩
def Capped {n : ℕ} (W : World n) : Prop := W.qG = 1 ∧ W.qRun ≤ 2 ^ 24 ∧ W.qOff ≤ 2 ^ 92 ∧ W.qC ≤ 2 ^ 68 ∧ W.qS ≤ 2 ^ 64
def Within (q d h N : ℕ) : Prop := d ≤ q ∧ q ≤ 2 ^ 120 ∧ d * q ≤ 2 ^ 150 ∧ h ≤ 2 ^ 90 ∧ N ≤ 2 ^ 93
def HardKey {G : Setting} (T : Signer G) (c : Win) (C' : PieceSet G) (ld : Party G) (A : Attacker T) (ε δ : ℝ) : Prop :=
  (∀ i, euf G.W.identity ((toSigner G.W.identity i).run ((Shell.toEuf T).run A)) ≤ ε) ∧ ∀ r < G.W.qG, let B := (upper C' ld T r).run A
    (∀ j i, cca G.W.kem ((toPair G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run B)) ≤ ε) ∧
    (∀ i, prf G.W.prf ((toKey G.W.prf i).run ((toPrf T c C' ld).run B) ()) ≤ ε) ∧
    (c = .strong → Strong.msis ((Sess.toMsis T C').run ((toDealt T C' ld r).run A)) ≤ δ)
def HardBox (F : Core.Frame) (weak : Bool) (E : Core.Caller F.t) (δ : ℝ) : Prop :=
  mlweAt F.dist.exact ((Core.toKey F (.claim weak)).run E) ≤ δ ∧ selfTarget ((Core.toSis F).run E) ≤ δ
def HardOpen {ℓ : Line} {W : World ℓ.n} (C' : PieceSet (Open.setting ℓ W)) (ld : Fin ℓ.n) (c : Win) (A : Attacker (Open.signer ℓ W))
    (ε δ : ℝ) : Prop := HardKey _ c C' ld A ε δ ∧ ∀ r < W.qG, let B := (toDealt _ C' ld r).run A; let D := (Sess.toTries C').run B
  HardBox (Core.Single.frame ℓ W (Constants.leastM ℓ) 480) (c = .weak) ((Core.Single.toIdeal ℓ W mark).run D) δ ∧
    streams W.prf ((Sess.toStreams ℓ W (c = .weak)).run D ()) ≤ ε ∧ ∀ j, euf W.identity ((toSigner W.identity j).run ((Sess.toForge C').run B)) ≤ ε
def HardMasked {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n) (c : Win) (A : Attacker (Masked.signer ρ W))
    (ε δ : ℝ) : Prop := HardKey _ c C' ld A ε δ ∧ ∀ r < W.qG,
  HardBox (Core.Many.frame ρ W 480) (c = .weak) ((Core.Many.toIdeal C').run ((Share.toSums C').run ((toDealt _ C' ld r).run A))) δ
def Keeps {G : Setting} {T : Signer G} (A : Foe T) (q d h N : ℕ) : Prop :=
  Within q d h N ∧ A.Caps Call.isOra 1 q d h ∧ Sends Call.isOra A.shadow N
def Sized : Prop := ∀ δ : ℝ, 1 / 2 ^ 73 ≤ δ →
  (∀ ℓ ∈ lines, ∀ (W : World ℓ.n) (C' : PieceSet (Open.setting ℓ W)) ld (A : Foe _) q d h N, Fit C' ld → Capped W → Keeps A q d h N →
    1 / 2 ≤ Core.passRate (Open.setting ℓ W) → ∀ c, HardOpen C' ld c A.shadow (δ / 2 ^ 29) δ →
    (game _ c).chance A.shadow ≤ 32 * δ ∧ (c = .released → (Recorded.game _ Opened).chance A.shadow ≤ 32 * δ)) ∧
  ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)) ld (A : Foe _) q d h N, Fit C' ld → Capped W → Keeps A q d h N →
    1 / 2 ≤ Core.passRate (Masked.setting ρ W) → ∀ c, HardMasked C' ld c A.shadow (δ / 2 ^ 29) δ →
    (game _ c).chance A.shadow ≤ 32 * δ ∧ (c = .released → (Recorded.game _ Released).chance A.shadow ≤ 32 * δ)
def Searched : Prop :=
  ((∀ q d h N n, Within q d h N → n ≤ 2 ^ 146 → (Gains.quantum q d h).search 1 n (2 / 2 ^ 256) ≤ 1 / 2 ^ 102) ∧
    1 / 2 ^ 103 < (Gains.quantum (2 ^ 120) (2 ^ 30) (2 ^ 90)).search 1 0 (2 / 2 ^ 256) ∧
    1 / 2 ^ 104 < (Gains.quantum (2 ^ 120) (2 ^ 30) (2 ^ 90)).search 1 0 (1 / 2 ^ 256)) ∧
  (∀ q d h N n, Within q d h N → n ≤ 2 ^ 146 →
    (Gains.quantum q d h).search 1 n ((1 + 1 / 2 ^ 74) / (Nat.choose 256 49 * 2 ^ 49)) ≤ 1 / 2 ^ 73) ∧
  1 / 2 ^ 74 < (Gains.quantum (2 ^ 120) (2 ^ 30) (2 ^ 90)).search 1 0 (1 / (Nat.choose 256 49 * 2 ^ 49))
def Full {n : ℕ} (W : World n) : Prop := W.qG = 1 ∧ W.qRun = 2 ^ 24 ∧ W.qOff = 2 ^ 92 ∧ W.qC = 2 ^ 68 ∧ W.qS = 2 ^ 64
def Idle : Prop :=
  (∃ ℓ ∈ lines, ℓ.t = 2 ∧ ℓ.n = 3 ∧ ∃ (W : World ℓ.n) (C' : PieceSet (Open.setting ℓ W)) (ld : Fin ℓ.n) (A : Foe (Open.signer ℓ W)),
    #W.C = 1 ∧ Fit C' ld ∧ Full W ∧ Keeps A (2 ^ 120) (2 ^ 30) (2 ^ 90) (2 ^ 93) ∧ Core.passRate (Open.setting ℓ W) = 1 ∧
    ∀ c, HardOpen C' ld c A.shadow 0 0) ∧
  ∃ ρ ∈ rows, ρ.t = 2 ∧ ρ.n = 3 ∧ ∃ (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n) (A : Foe (Masked.signer ρ W)),
    #W.C = 1 ∧ Fit C' ld ∧ Full W ∧ Keeps A (2 ^ 120) (2 ^ 30) (2 ^ 90) (2 ^ 93) ∧ Core.passRate (Masked.setting ρ W) = 1 ∧
    ∀ c, HardMasked C' ld c A.shadow 0 0
end Rime.Bound
