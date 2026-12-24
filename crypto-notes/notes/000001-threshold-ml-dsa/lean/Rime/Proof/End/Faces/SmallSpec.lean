import Rime.Proof.Bound.Statement.Small
/-! # Rime: the bound in numbers against quantum adversaries, ending at key-only forgery -/
open Common Rime.Recorded
noncomputable section
namespace Rime.Bound
open Classical Finset Shared.Games Common Rime.Keygen
/-- Three ways to state the end: under a uniform key, under a key of ML-DSA-65 with all of t shown, or under the
standard's public key. -/
inductive Route | uniform | whole | shown
/-- The advantage of key-only forgery on the route, for the forger D. The routes whole and shown add one term of MLWE. -/
def Route.gain (D : KeyOnly) : Route → ℝ
  | uniform => forge (fun _ => unif _) D
  | whole => forge (fun A => stockKey.map (Common.image A)) D + mlweAt stockKey (judge id D)
  | shown => forge (fun A => stockKey.map fun s => shownHigh (Common.image A s)) (fillLow D) + mlweAt stockKey (judge shownHigh (fillLow D))
def EndBox (e : Route) (F : Core.Frame) (weak : Bool) (E : Core.Caller F.t) (δ : ℝ) : Prop :=
  mlweAt F.dist.exact ((Core.toKey F (.claim weak)).run E) ≤ δ ∧ e.gain (rename ((Core.toMu F).run E)) ≤ δ
def EndOpen (e : Route) {ℓ : Line} {W : World ℓ.n} (C' : PieceSet (Open.setting ℓ W)) (ld : Fin ℓ.n) (c : Win)
    (A : Attacker (Open.signer ℓ W)) (ε δ : ℝ) : Prop := HardKey _ c C' ld A ε δ ∧ ∀ r < W.qG,
  let B := (toDealt _ C' ld r).run A; let D := (Sess.toTries C').run B
  EndBox e (Core.Single.frame ℓ W (Constants.leastM ℓ) 480) (c = .weak) ((Core.Single.toIdeal ℓ W mark).run D) δ ∧
    streams W.prf ((Sess.toStreams ℓ W (c = .weak)).run D ()) ≤ ε ∧ ∀ j, euf W.identity ((toSigner W.identity j).run ((Sess.toForge C').run B)) ≤ ε
def EndMasked (e : Route) {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n) (c : Win)
    (A : Attacker (Masked.signer ρ W)) (ε δ : ℝ) : Prop := HardKey _ c C' ld A ε δ ∧ ∀ r < W.qG,
  EndBox e (Core.Many.frame ρ W 480) (c = .weak) ((Core.Many.toIdeal C').run ((Share.toSums C').run ((toDealt _ C' ld r).run A))) δ
def SizedEnd : Prop := ∀ (e : Route) (δ : ℝ), 1 / 2 ^ 73 ≤ δ →
  (∀ ℓ ∈ lines, ∀ (W : World ℓ.n) (C' : PieceSet (Open.setting ℓ W)) ld (A : Foe _) q d h N, Fit C' ld → Capped W → Keeps A q d h N →
    1 / 2 ≤ Core.passRate (Open.setting ℓ W) → ∀ c, EndOpen e C' ld c A.shadow (δ / 2 ^ 29) δ →
    (game _ c).chance A.shadow ≤ 32 * δ ∧ (c = .released → (Recorded.game _ Opened).chance A.shadow ≤ 32 * δ)) ∧
  ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)) ld (A : Foe _) q d h N, Fit C' ld → Capped W → Keeps A q d h N →
    1 / 2 ≤ Core.passRate (Masked.setting ρ W) → ∀ c, EndMasked e C' ld c A.shadow (δ / 2 ^ 29) δ →
    (game _ c).chance A.shadow ≤ 32 * δ ∧ (c = .released → (Recorded.game _ Released).chance A.shadow ≤ 32 * δ)
def IdleEnd : Prop :=
  (∃ ℓ ∈ lines, ℓ.t = 2 ∧ ℓ.n = 3 ∧ ∃ (W : World ℓ.n) (C' : PieceSet (Open.setting ℓ W)) (ld : Fin ℓ.n) (A : Foe (Open.signer ℓ W)),
    #W.C = 1 ∧ Fit C' ld ∧ Full W ∧ Keeps A (2 ^ 120) (2 ^ 30) (2 ^ 90) (2 ^ 93) ∧ Core.passRate (Open.setting ℓ W) = 1 ∧
    ∀ e c, EndOpen e C' ld c A.shadow 0 0) ∧
  ∃ ρ ∈ rows, ρ.t = 2 ∧ ρ.n = 3 ∧ ∃ (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n) (A : Foe (Masked.signer ρ W)),
    #W.C = 1 ∧ Fit C' ld ∧ Full W ∧ Keeps A (2 ^ 120) (2 ^ 30) (2 ^ 90) (2 ^ 93) ∧ Core.passRate (Masked.setting ρ W) = 1 ∧
    ∀ e c, EndMasked e C' ld c A.shadow 0 0
end Rime.Bound
