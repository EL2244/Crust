import Ml87.Glaze.Groups.Statement.Names
/-! # The joined form on small groups: a dealer that reads its draws from seeds

Section 4 of specs/glaze-groups.md and Game 2 of proofs/glaze-joined.md, as section 4 of proofs/glaze-groups.md reads it. In the layers below, the dealer draws
copies, noises, coefficients, pair keys and the matrix from their distributions. Here it draws 64 fresh bytes for a deal and
reads all of them from further random oracles, which the adversary calls too. A party gets its own seed and the seeds of its sets of `h`. The dealer deals again until the check passes, at most `D` times.
If no deal passes, it hands out the key zero, under which anyone can sign, so the bound also covers this chance. The claim holds for each scheme whose parties start from the dealt key.

**Ideal here.** The dealer is trusted, delivers in secret and erases. There is one key, the adversary is classical and starts after the deal, and corruption is static. An oracle for a copy or a noise answers with an exact Gaussian
draw, so the sampler, its failed draws and its price `2^-71.5` are not covered, nor are the steps of ExpandA on bytes.
**Differences from the specification.** One oracle on the fresh bytes stands for the dealer's key and all its draws, so one call draws at most 53,155 seeds. The names did, cd, sid and the salt are fixed labels. A party keeps its copies as values beside its seeds, and no step reads
the seeds (`Loads` shows that they give these copies). The own key, Drawn, tags, the record, the digest over the seeds of a party, verdicts and the places of rejected draws are outside, and all parties hold one class and one list by type. The dealer of Theorem G5 (b), whose pair keys and points hash roots, is not modelled. -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {ρ : Row} {Γ : Setting} {O α : Type} {RO : O → Type} {𝒮 : Scheme (types Γ) O RO}

/-! ## The deal -/
/-- Seeds for some sets of parties. -/
abbrev SeedList (ρ : Row) := Finset (Party ρ) → Option B32
/-- A seed for each single party and each set of `h`: at most 53,155 seeds. -/
abbrev SeedTable (ρ : Row) := {H : Finset (Party ρ) // #H = 1 ∨ #H = ρ.h} → B32
/-- What the fresh bytes expand to: these seeds, the secret of each noise, the coefficients of `f`, the seed of the matrix and the pair keys. -/
abbrev Expanded (ρ : Row) := SeedTable ρ × (Party ρ → Dig) × (Fin (ρ.T - 1) → Response) × Rho × (Party ρ → Party ρ → B32)
/-- The oracles of the deal. `matrix` is ExpandA. -/
inductive Ora₄ (ρ : Row)
  | stream (bytes : Dig) | root (G : Finset (Party ρ)) (l : SeedList ρ) | copy (x : Copy ρ) (root : Dig) | centre (i : Party ρ) (secret : Dig) | matrix (rho : Rho)
abbrev Ora₄.Ans : Ora₄ ρ → Type | stream _ => Expanded ρ | root .. => Dig | copy .. | centre .. => Pair | matrix _ => Mat
def Ora₄.law : (z : Ora₄ ρ) → PMF z.Ans
  | stream _ | root .. | matrix _ => Common.unif _
  | copy x _ => gauss₂ √(ρ.steps #x.set ρ.width.1) √(ρ.steps #x.set ρ.width.2)
  | centre .. => gauss₂ √(8192 * ρ.m ^ 2) √(8192 * ρ.m ^ 2)
namespace Groups
abbrev Drawing (ρ : Row) := Prog (Ora₄ ρ) Ora₄.Ans
def ora (z : Ora₄ ρ) : Drawing ρ z.Ans := call z
/-- One value for each index of a finite type. -/
def every {ι β : Type} [Fintype ι] (f : ι → Drawing ρ β) : Drawing ρ (ι → β) := (· ∘ Fintype.equivFin ι) <$> each _ fun k => f ((Fintype.equivFin ι).symm k)
/-- All seeds, as a list. -/
def entire (s : SeedTable ρ) : SeedList ρ := fun H => if h : #H = 1 ∨ #H = ρ.h then some (s ⟨H, h⟩) else none
/-- The seeds that the root of the group `G` hashes: the own seed of a single party, and else the seeds of all sets of `h` that hold `G`. -/
def under (l : SeedList ρ) (G : Finset (Party ρ)) : SeedList ρ := fun H => if (if #G = 1 then H = G else #H = ρ.h ∧ G ⊆ H) then l H else none
/-- A copy, from the seeds `l`. -/
def copied (l : SeedList ρ) (x : Copy ρ) : Drawing ρ Pair := do ora (.copy x (← ora (.root x.window (under l x.window))))
/-- One deal from fresh bytes. -/
def dealing (ρ : Row) : Drawing ρ (Deal ρ × Expanded ρ) := do
  let x ← ora (.stream (← sample (Common.unif Dig)))
  let n ← every (copied (entire x.1)); let ψ ← every fun i => ora (.centre i (x.2.1 i))
  pure (⟨n, ψ, fun i => modp (Deal.mk n ψ 0).secret.1 + ∑ e, xAt i ^ (e.val + 1) • x.2.2.1 e⟩, x)
/-- The seeds in the store of party `i`. -/
def handed (s : SeedTable ρ) (i : Party ρ) : SeedList ρ := fun H => if H = {i} ∨ #H = ρ.h ∧ i ∈ H then entire s H else none
/-- The table that the reduction starts with, from made-up seeds `s` and roots `κ`. `held i` is what `i` in `C` holds. -/
def written (C : Finset (Party ρ)) (a : Rho × Mat) (held : Party ρ → Deal ρ) (s : SeedTable ρ) (κ : Finset (Party ρ) → Dig) : (z : Ora₄ ρ) → Option z.Ans
  | .matrix rho => if rho = a.1 then some a.2 else none
  | .root G l => if ¬ Disjoint G C ∧ #G ≤ ρ.h ∧ l = under (entire s) G then some (κ G) else none
  | .copy x r => if r = κ x.window then (anyOf fun i => i ∈ C ∩ x.window).map fun i => (held i).copy x else none
  | _ => none
end Groups

/-! ## The scheme with this dealer -/
/-- How a scheme starts from the dealt key: the state of a party from its part of the key, this part read back, and the first state of the resource, drawn apart from the key. -/
structure Begins (𝒮 : Scheme (types Γ) O RO) where
  (load : (scheme Γ).State → 𝒮.State) (key : 𝒮.State → Deal Γ.ρ) (first : PMF 𝒮.Shared)
  setup : 𝒮.setup = do let r ← dealing; pure (r.1, fun i => load (r.2 i), ← sample first)
  loads : ∀ s, key (load s) = s.2.2.key
variable (B : Begins 𝒮) (D : ℕ)
/-- The dealer, with at most `D` deals. If none passes, it hands out the key zero. -/
def Begins.dealer : Groups.Drawing Γ.ρ ((types Γ).Pub × (Party Γ.ρ → 𝒮.State × SeedList Γ.ρ) × 𝒮.Shared) := do
  let r ← firstSome ((fun r => if Γ.Δ.pass r.1 then some r else none) <$> Groups.dealing Γ.ρ) D
  let (d, s, _, _, rho, K) := r.getD (⟨0, 0, 0⟩, 0)
  let A ← Groups.ora (.matrix rho); let k : Public := ((rho, A), image A d.secret)
  pure ((k, 0), fun i => (B.load (dealt k d K i), Groups.handed s i), ← sample B.first)
/-- The scheme with this dealer. -/
abbrev Begins.seeded := reseeded 𝒮 (B.dealer D)
variable {B D}
/-- The adversary of the game with an ideal dealer. It makes up the seeds of the corrupt parties and writes the oracles where these seeds lead. -/
def unseeded (C : Finset (Party Γ.ρ)) (A : Adversary (B.seeded D) α) : Adversary 𝒮 α := fun (pub, st) => do
  let s ← sample (Common.unif _); let κ ← sample (Common.unif _)
  Prod.fst <$> (A (pub, fun i => (st i).map (·, Groups.handed s i))).serve (Game.passing (setup := B.dealer D) Ora₄.law)
    (Groups.written C pub.1.1 (fun i => (st i).elim ⟨0, 0, 0⟩ B.key) s κ)
/-- The chance of a forgery in the model `M`, where `E` answers the oracles of the scheme and those of the deal are answered at random. -/
def seededAdvantage (M : Model 𝒮) (E : Env O RO) (C : Finset (Party Γ.ρ)) (A : Adversary (B.seeded D) (Forgery (types Γ))) : ℝ :=
  let M' : Model (B.seeded D) := sameModel M; E.Pr (aside Ora₄.law (M'.game C (M'.unapproved 0) A))
/-- A call meets a hidden seed, root or secret of one of the deals, whose mean number is at most `R`, or no deal passes. A deal makes at most `2^(N + 2)` calls.
Theorem H of proofs/glaze-groups.md has `R Q_h 2⁻²⁴⁶`. -/
def seedLoss (n : Numbers) (D N : ℕ) : ℝ := n.R * (n.q + D * 2 ^ (N + 2)) / 2 ^ 256 + (1 - 1 / n.R) ^ D
/-- **Seeds cost only their guesses.** -/
def Seeds : Prop := ∀ (Γ : Setting) (O : Type) (RO : O → Type) (𝒮 : Scheme (types Γ) O RO) (B : Begins 𝒮) D (M : Model 𝒮) E C (n : Numbers) (A : Adversary (B.seeded D) _),
  Γ.ρ ∈ keys → Γ.Sound n.R → #C < Γ.ρ.T → Moves n A →
  seededAdvantage M E C A ≤ M.adv E C (M.unapproved 0) (unseeded C A) + seedLoss n D Γ.ρ.N ∧ Moves n (unseeded C A)
/-- **The seeds give the copies again.** After a deal, party `i` reads from its seeds each copy that it holds. -/
def Loads : Prop := ∀ ρ ∈ keys, ∀ (i : Party ρ) (x : Copy ρ), i ∈ x.window → ∀ r ∈ ((Env.random Ora₄.law).law do
    let (d, y) ← Groups.dealing ρ; pure (d.copy x, ← Groups.copied (Groups.handed y.1 i) x)).support, r.2 = r.1

end Glaze.Game.Joined
