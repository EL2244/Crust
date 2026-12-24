import RobustTools.Statement.Tallies
/-! # Tools for robust signers on seeds: the steps after a check that fails

After a failed check all preparers open the batch and claim values in the clear, and an honest coordinator searches for a cheater. This
file holds the algebra of some steps in the proof of Lemma B (c), as claims on values: where a false value must show. At a basic wire or
a word an account gives the true point (`AccountVerdict`), and two members of a set that differ go to `KeyDispute`.

Only `FitNames` also shows that no honest party is named. `Statement.BlameHonest` adds the honest identities of levels, the tests on pads and
covers given that honest messages pass them, and a false part in a bundle.
**Not claimed:** that honest claims meet the tests on pads, covers and splits in a program; the place of a false part; the case `X_s ≠ x_s`; own claims; step 5 beyond its sum; malformed messages and false
strings `s_j`; a Join that fails; the error of accounts; and one search on a program of the engine, with its count of rounds. -/
noncomputable section
namespace RobustTools
open Finset Function Classical Common
open SeedEngine (Points Sets Slots Triple signed lag)

/-- How the coordinator cuts a wire of one ring: it is basic, or a constant plus a sum of parts with public coefficients. -/
inductive Cut (K B : Type) | basic (b : B) | sum (e : K) (n : ℕ) (c : Fin n → K) (part : Fin n → Cut K B)

namespace Cut
variable {H K B : Type} [CommRing K] (π : Points H K) (f : ℕ) (C P : Finset H) (pt : B → H → K) (said : List ℕ → H → K)
/-- The true point of a holder. -/
def point : Cut K B → H → K
  | basic b, l => pt b l
  | sum e _ c part, l => e + ∑ i, c i * (part i).point l
/-- Honest claims are true at each part. A part is named by its path. -/
def Truthful : Cut K B → List ℕ → Prop
  | basic b, path => ∀ l ∉ C, said path l = pt b l
  | sum e n c part, path => (∀ l ∉ C, said path l = (sum e n c part).point pt l) ∧ ∀ i, (part i).Truthful (i :: path)
/-- *Fit,* on a wire whose claims do not fit. The coordinator names a party whose claims on the parts do not add up. Else it goes on with
a part that does not fit. At a basic wire it names a party whose claim is not its true point, which stands here
for the verdict of the accounts. -/
def blame : Cut K B → List ℕ → Option H
  | basic b, path => if h : ∃ l ∈ P, said path l ≠ pt b l then some h.choose else none
  | sum e _ c part, path =>
    if h : ∃ l ∈ P, said path l ≠ e + ∑ i, c i * said (i :: path) l then some h.choose
    else if h : ∃ i : Fin _, ¬ Lies π P f (said (i.val :: path)) then (fun i => (part i).blame (i.val :: path)) h.choose else none
end Cut

/-- **Fit gives the true points or a name.** -/
def FitNames : Prop := ∀ (H K B : Type) [CommRing K] (π : Points H K) (f : ℕ) (C P : Finset H) (pt : B → H → K) (said : List ℕ → H → K)
    (w : Cut K B) (path : List ℕ), #C ≤ f → 2 * f + 1 ≤ #P → (∀ b, Lies π Set.univ f (pt b)) → w.Truthful C pt said path →
  (Lies π P f (said path) → ∀ l ∈ P, said path l = w.point pt l) ∧
  (¬ Lies π P f (said path) → ∃ l ∈ P ∩ C, w.blame π f P pt said path = some l)

/-- **A sum that is not zero has a part that is not zero,** for each cut of the rows or senders. -/
def PartsName : Prop := ∀ (I J A : Type) [Fintype J] [AddCommMonoid A] (S : Finset I) (q : I → J) (x : I → A),
  ∑ i ∈ S, x i ≠ 0 → ∃ j, ∑ i ∈ S with q i = j, x i ≠ 0

/-- **Pads at a place that is not packed.** Let the reply be the sum of the messages, and let it differ from the sum of the terms `t`. Then a
message is not its term plus the claimed pads, or the two ends of a pair claim different values. -/
def PadsName : Prop := ∀ (H A : Type) [LinearOrder H] [AddCommGroup A] (S : Finset H) (m t : H → A) (pad : H → H → A),
  ∑ j ∈ S, m j ≠ ∑ j ∈ S, t j → (∃ j ∈ S, m j ≠ t j + ∑ l ∈ S.erase j, signed j l (pad j l)) ∨ ∃ j ∈ S, ∃ l ∈ S, pad j l ≠ pad l j

/-- **Pads at a packed place.** The same for covers from sets `B` of more than `κ` senders, where `w j B` is the claim of the member `j`. -/
def CoversName : Prop := ∀ (H R σ : Type) [CommRing R] [Fintype σ] (π : Points H R) (T : Slots π σ) (M : Finset H)
    (family : Finset (Finset H)) (m t : H → R) (w : H → Finset H → R) (s : σ), (∀ B ∈ family, B ⊆ M ∧ Fintype.card σ < #B) →
  T.decode M m s ≠ T.decode M t s →
    (∃ j ∈ M, m j ≠ t j + T.cover M family (w j) j) ∨ ∃ B ∈ family, ∃ j ∈ B, ∃ l ∈ B, w j B ≠ w l B

/-- **Steps 1 and 2.** If claimed words `L_{j,1} w_j` do not sum to zero, one of them is false. If the entries are those of true points and
their sum is not zero, a tested wire is not zero. -/
def TallyNames : Prop := ∀ (H K S I : Type) [Fintype H] [CommRing K] [Fintype S] [Fintype I] (π : Points H K) (T : Slots π S) (f d : ℕ)
    (s₁ : S) (P : Finset H) (b : I → Sets H f → K) (Δ : H → I → S → K) (Δ₀ : I → S → K) (r : Sets H f → Coeffs H K) (w : H → K),
  (∑ j ∈ P, w j ≠ 0 → ∃ j ∈ P, w j ≠ π.weight (T.a s₁) P j * word T P {s₁} r j) ∧
  (f + d < #P → (∀ i s, π.Shares (T.a s) P d (Δ · i s) (Δ₀ i s)) → ∑ j ∈ P, entry T s₁ P b (Δ j) r j ≠ 0 → ∃ i, ∑ s, Δ₀ i s ≠ 0)

/-- **Step 3.** Let `Γ i m` be the summed claims at level `i` and node `m`. Let them meet the identities between levels and after the last one,
and equal the kept values. If the last error is not zero, then so is the sum of the first claims less the first `Z`. -/
def LevelsName : Prop := ∀ (σ Λ : Type) [Fintype σ] [CommRing Λ] (ν : ℕ → Λ) (s₀ : σ) (bs : List ℕ) (c : Triple σ Λ)
    (step : ℕ → (ℕ → Λ) × Λ) (Γ : ℕ → ℕ → Λ), bs ≠ [] → (∀ b ∈ bs, 1 ≤ b) →
  let d := Triple.levels ν s₀ bs c step
  let b (i : ℕ) := bs.getD i 0
  let out (i : ℕ) := ∑ m ∈ range (2 * b i - 1), lag ν (2 * b i - 1) m (step i).2 * Γ i m
  (∀ i < bs.length, ∀ m ∈ Ico 1 (2 * b i - 1), Γ i m = (step i).1 m) → (∀ i, i + 1 < bs.length → ∑ m ∈ range (b (i + 1)), Γ (i + 1) m = out i) →
  out (bs.length - 1) = ∑ s, d.X s 0 * d.Y s 0 → ∑ s, (d.X s 0 * d.Y s 0 - d.Z s) ≠ 0 → ∑ m ∈ range (b 0), Γ 0 m - ∑ s, c.Z s ≠ 0

end RobustTools
