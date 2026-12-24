import Common.Tools.RingSlots
import LowerBounds.Certificates.Statement.Shares
/-! # Images of long shares do not bind

In FROST the public image of a key share fixes the share, so each response can be checked alone. For ML-DSA the image
is `A s₁ + s₂`, which has a large kernel. A Shamir share is uniform modulo `q`, so no bound on its size cuts the kernel down.

The key `s` is shared with degree `d = T - 1` among all parties, and a set `S` of `T` signers answers. The judge is given
more than a session shows: the images of all shares, and the very share that each signer uses. It may depend on the key.
Images are linear in a uniform share, with points in the field. The image `A s₁` alone binds a share if `A` has a left inverse, as most matrices do (section 1
of proofs/keys.md), but then it also shows the
share, and `T` such images give `s₁`.
Ways out: short shares, a commitment or MAC on each share, or, beside few cheaters, the used shares of more than `T`
holders, which a log of several sessions can show. -/
noncomputable section
namespace LowerBounds.Certificates
open Classical Common Finset Function

variable {F V W ι : Type} [Field F] [AddCommGroup V] [Module F V]

/-- A uniform sharing of `s` of degree `d`: the constant term is `s` and the others are uniform. -/
def deal [Fintype V] (d : ℕ) (s : V) : PMF (Curve V d) := (fun r : Fin d → V => Fin.cons s r) <$> unif (Fin d → V)

/-- The share that party `i` uses when party `j` adds `δ` to its own. -/
def used {d : ℕ} (x : ι → F) (p : Curve V d) (j : ι) (δ : V) (i : ι) : V := p.val (x i) + if i = j then δ else 0

/-- The verdict when signer `j` adds `δ` to its share. The judge reads the public images of all true shares and the shares
that the signers use. -/
def imageVerdict [Fintype V] (M : V → W) (x : ι → F) (d : ℕ) (s : V) (S : Finset ι)
    (judge : (ι → W) → (S → V) → PMF (Option ι)) (j : ι) (δ : V) : PMF (Option ι) := do
  let p ← deal d s
  judge (fun i => M (p.val (x i))) fun i => used x p j δ i

/-- The conclusion for one image map `M` and one shift `δ` by signer `j`. Each used share has its recorded image. The used
shares are no sharing of the key. A judge that names a party other than the one cheater with chance at most `ε`, whoever
cheats and whatever it adds, names anyone at all with chance at most `2ε` after this shift. -/
def Unnamed [Fintype V] (M : V → W) (x : ι → F) (d : ℕ) (s : V) (S : Finset ι) (j : ι) (δ : V) : Prop :=
  (∀ (p : Curve V d) (i : ι), M (used x p j δ i) = M (p.val (x i))) ∧
  (∀ p p' : Curve V d, p 0 = s → p' 0 = s → ∃ i ∈ S, used x p j δ i ≠ p'.val (x i)) ∧
  ∀ (judge : (ι → W) → (S → V) → PMF (Option ι)) (ε : ℝ),
    (∀ k ∈ S, ∀ δ' : V, chance (imageVerdict M x d s S judge k δ') (fun v => ∃ i ≠ k, v = some i) ≤ ε) →
    chance (imageVerdict M x d s S judge j δ) (fun v => v ≠ none) ≤ 2 * ε

/-- **Linear images of long shares do not bind.** Let the image be any linear map, and let `T = d + 1 ≥ 2` signers answer. Each
nonzero shift inside the kernel spoils the key and stays unnamed. -/
def LongImages : Prop :=
  ∀ (F V W ι : Type) [Field F] [AddCommGroup V] [Module F V] [Fintype V] [AddCommGroup W] [Module F W]
    (M : V → W), IsLinearMap F M → ∀ x : ι → F, Injective x → (∀ i, x i ≠ 0) →
      ∀ (d : ℕ) (s : V) (S : Finset ι), 1 ≤ d → S.card = d + 1 →
        ∀ j ∈ S, ∀ δ ≠ 0, M δ = 0 → Unnamed M x d s S j δ

/-- **The same for ML-DSA-65.** For each matrix `A` and each nonzero `e`, the shift `(e, -A e)` stays unnamed under the image
`A s₁ + s₂`. -/
def LongImages65 : Prop :=
  ∀ (ι : Type) (A : Mat) (x : ι → Fq), Injective x → (∀ i, x i ≠ 0) →
    ∀ (d : ℕ) (s : Vec 5 Fq × Vec 6 Fq) (S : Finset ι), 1 ≤ d → S.card = d + 1 →
      ∀ j ∈ S, ∀ e : Vec 5 Fq, e ≠ 0 → Unnamed (fun u : Vec 5 Fq × Vec 6 Fq => A.app u.1 + u.2) x d s S j (e, -A.app e)

end LowerBounds.Certificates
