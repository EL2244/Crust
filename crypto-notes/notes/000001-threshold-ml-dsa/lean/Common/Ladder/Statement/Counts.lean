import Common.Ladder.Statement.Further
import Common.Ladder.Statement.Stock
import Common.Ladder.Statement.Loss
/-! # Gaussian keys, and the calls that the reductions make -/
noncomputable section
namespace Common.Ladder

/-- **Key-only forgery under a Gaussian key** from ML-DSA-65's own instances. Forgery is a search problem, so the slack
enters as a factor, which is under 2 from width 6.2 on (`KeySizes`). At a sum of `2^-192` both forms are void up to width 3.24 (`LowWidths`). The reduction draws from `restAt` exactly, and the
cost and the error of a real sampler are left out here (`Cost.gaussians` counts them). -/
def GaussianKey : Prop := ∀ (W : World) (a1 a2 : ℝ) u full ω (B : KeyOnly W), W.Consistent → 2 ≤ a1 → 2 ≤ a2 →
  let e := W.mlwe65 (widenM (restAt a1 a2 u) (toMlwe W full ω B)) + W.stmsis65 (toStmsis W full B)
  W.nma full (gaussAt a1 a2 u) ω B ≤ Real.exp (1280 * slack a1 + 1536 * slack a2) * e ∧
  ∀ α : ℝ, 1 < α → W.nma full (gaussAt a1 a2 u) ω B ≤
    Real.exp (α * (640 * slack a1 ^ 2 + 768 * slack a2 ^ 2)) * e ^ (1 - 1 / α)
/-- The factor over all 2,816 coefficients at width 6.2, and the bound on the distance at width 20. At width 19 that
bound is above `2^-128`, so it is the factor that serves there. -/
def KeySizes : Prop := Real.exp (2816 * slack 6.2) ≤ 2 ∧ 1408 * slack 20 ≤ 1 / 2 ^ 128 ∧ 1 / 2 ^ 128 ≤ 1408 * slack 19
/-- **Counts.** If the adversary makes at most `n` marked calls and a call of the hash makes at most `k`, each reduction
makes at most four or eight calls of the hash more. -/
def Counts : Prop := ∀ (W : World) (o : W.Q → Bool) (n k : ℕ), (∀ y, (W.hash y).Calls o k) →
  (∀ ν (D : W.Distinguisher (Vec 6 Fq)), (∀ a t, (D a t).Calls o n) → ∀ a t, (widenM ν D a t).Calls o n) ∧
  (∀ N χ (D : W.Distinguisher (Fin N → Vec 6 Fq)) τ, (∀ a t, (D a t).Calls o n) → ∀ a t, (atSample χ D τ a t).Calls o n) ∧
  (∀ B : KeyOnly W, (∀ x, (B x).Calls o n) → ∀ x, (withRefill B x).Calls o n) ∧
  (∀ (B : Staged W) n' ω, (∀ a, (B.commit a).Calls o n) → (∀ s x, (B.forge s x).Calls o n') →
    (∀ a x, (B.run ω a x).Calls o (n + n' + 4 * k)) ∧ ∀ x, (B.plant x).Calls o (n + n')) ∧
  (∀ (B : Twice W) m, (∀ a, (B a).Calls o n) → W.matrix.Calls o m →
    (∀ a, (toMsis B a).Calls o n) ∧ (toCollision B).Calls o (m + n + 8 * k)) ∧
  (∀ N (B : ManyOnly W N) δ ok ω τ, (∀ a t, (B a t).Calls o n) →
    ∀ a t, (toShift δ ok ω B τ a t).Calls o (n + 4 * k) ∧ (toStmsisShift δ B a t).Calls o (n + 3 * k)) ∧
  ∀ b (B : Finder W), (∀ a t, (B a t).Calls o n) → ∀ a t, (finds b B a t).Calls o n
/-- **Counts for many keys and for the strong form.** Key generation makes at most `c` marked calls and the signer at most
`d`. The forgers for one key ask for no more signatures than `B` does. The last clause counts the solver for MSIS of
`ChosenMessage`. -/
def MoreCounts : Prop := (∀ (Q : Type) (R : Q → Type) (Γ : SigScheme Q R) (o : Q → Bool) (G c d n qs : ℕ) (g : Fin G),
    Γ.keygen.Calls o c → (∀ sk m, (Γ.sign sk m).Calls o d) →
    (∀ B, (∀ k, (B k).Calls o n) → ∀ pk, (atKey Γ g B pk).Calls o (G * c + n)) ∧
    (∀ B : ManyForger Γ G, (∀ k, (B k).Calls (Sum.elim o fun _ => false) n ∧ (B k).Calls Sum.isRight qs) → ∀ pk,
      (atKeyCma Γ g B pk).Calls (Sum.elim o fun _ => false) (G * c + n + d * qs) ∧ (atKeyCma Γ g B pk).Calls Sum.isRight qs) ∧
    ∀ B : OpenForger Γ G, (∀ k, (B k).Calls (Sum.elim (Sum.elim o fun _ => false) fun _ => false) n ∧
        (B k).Calls (Sum.elim Sum.isRight fun _ => false) qs) → ∀ pk,
      (atKeyOpen Γ g B pk).Calls (Sum.elim o fun _ => false) (G * c + n + d * qs) ∧ (atKeyOpen Γ g B pk).Calls Sum.isRight qs) ∧
  ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) χ (L qh qs : ℕ) (B : Chosen (V := V)), B.Counts qh qs →
    ∀ a, (toMsisStrong ν χ L B a).Calls Sum.isLeft (qh + (L + 2) * qs + 3)
/-- **Collisions on 48 bytes** under a random oracle, for a program with `n` classical calls of the hash. This bounds the
last term of `SecondSignature`, where `n` is the forger's count plus 8. It is near `2^-128` at `2^128` calls. -/
def Birthday : Prop := ∀ n : ℕ,
  (∀ B : P (Bytes × Bytes), B.Calls (fun _ => true) n →
    collision World.rom.env (fun x => take 48 <$> World.rom.hash x) B ≤ (n + 2) ^ 2 / 2 ^ 384) ∧
  ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (B : (World.romWith ν).Prog (Bytes × Bytes)), B.Calls Sum.isLeft n →
    collision (World.romWith ν).env (fun x => take 48 <$> (World.romWith ν).hash x) B ≤ (n + 2) ^ 2 / 2 ^ 384
end Common.Ladder
