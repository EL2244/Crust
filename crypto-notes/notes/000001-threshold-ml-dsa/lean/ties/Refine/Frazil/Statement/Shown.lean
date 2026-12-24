import Refine.Frazil.Statement.Honest
/-! # The commitment that honest holders show

Section 5 of specs/frazil.md, on the specification alone. -/
noncomputable section
namespace Refine.Frazil.Honest
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open Common (Bytes Vec modq)
open _root_.Moulin (phase)

/-- The sum of the values y_j at place i of part a, over the panel of the piece that holds this place. -/
def rounded (p : Profile) (sh : ℕ → key.Share) (x : ℕ → items.Nonce) (seed : ℕ → Bytes) (attempt a i : ℕ) : ℤ :=
  ∑ k ∈ Finset.range p.n.val with i ∈ placesOf p a k, let U := panel p a attempt k
    ∑ j ∈ members U, rounding (ringBits p a) (ringShare (sh j) (x j) a U i) (noiseAt p (seed j) a ((sentPlaces p a attempt j).idxOf i))

/-- **The commitment.** Let the points of all holders share μ, and let Y₁ and Y₂ be the sums of the values y_j in both parts. Then the
coordinator finds e = Y₁ - μ and w* = rd(A Y₁ + Y₂ + ε), where the top digits leave an error ε of at most T₂ q / 2^(r + 1) + 1/2. -/
def Shown : Prop := ∀ g (sh : ℕ → key.Share) (x : ℕ → items.Nonce) (layer : ℕ → List Bytes) γ a (seed : ℕ → Bytes) (h : ℕ → Heads)
    (y : ℕ → Bytes × Heads) (μ : Vec 5 Fq), let p := g.profile; let n := p.n.val; let r := p.digits.val
  Listed p → (∀ j < n, (sh j).group = g ∧ (sh j).me.val = j ∧ (∀ l < n, (layer j)[l]! = (layer l)[j]! ∧ h j l = h l j) ∧
    attemptMessage (sh j) (commitTape (sh j) (layer j) γ) (x j) a (seed j) (h j) = some (y j)) →
  (∀ i, SharesN pointQ 0 p.f.val (everyone p) (fun j => (nats (x j).mask.val)[i.val]!) (μ i)) →
  let Y₁ : Vec 5 ℤ := fun i => rounded p sh x seed a 0 i
  let Y₂ : Vec 6 ℤ := fun i => rounded p sh x seed a 1 i
  ∃ ε : Vec 6 ℤ, (∀ i, 2 ^ (r + 1) * |ε i| ≤ panelSize p 1 * q + 2 ^ r) ∧
    addParts g a ((List.range n).map (y · |>.1)) = .ok (modq Y₁ - μ, phase (Common.image (matrix g) (Y₁, Y₂ + ε)))

end Refine.Frazil.Honest
