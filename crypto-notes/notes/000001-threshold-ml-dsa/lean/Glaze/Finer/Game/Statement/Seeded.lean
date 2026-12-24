import Glaze.Finer.Game.Statement.Extract
-- A copy of `Glaze.Game.Statement.Seeded` for cells of 11 bits and more signers.
/-! # Glaze with a dealer that reads its draws from seeds

Section 5 of specs/glaze.md and Game 2 of proofs/glaze.md. In `Statement/Extract` the dealer draws pieces, noises, pair keys and the matrix from
their distributions. Here it draws one fresh seed for a deal and reads all of them from further random oracles, which the adversary calls too.
It deals again from a fresh seed until the check passes, at most `D` times. If no deal passes, it hands out the key zero, under which anyone
can sign, so the bound also covers this chance. The deal has two forms.

* *With seeds*, as in the proof. Each piece has a seed, which its holders get. A group hashes the seeds that all its members hold into its noise key.
* *From one key*, as in the specification. All pieces and noises are read under one key of the dealer, and no seed is handed out. Pair keys
  that are drawn fresh are the case of an adversary that ignores this part of an answer.

`unseeded` turns an adversary of this game into one of the game with an ideal dealer, and runs it once. It makes up the seeds of the corrupt
parties and writes the oracles where these seeds lead.

**Ideal here.** The dealer is trusted, delivers in secret and erases. There is one key, the adversary is classical, it starts after the deal, and
corruption is static. An oracle for a piece or a noise answers with an exact Gaussian draw, so samplers on bytes, failed draws and the
steps of ExpandA on bytes are not covered. Each call names its piece or group, so it can meet one hidden string only.

**Differences from the specification.** The salt is a fixed label. Seeds have 32 bytes. `ρ` comes from the seed of the deal and not from the dealer's
key. A party holds pieces and estimates, where the specification hands it shares, rests and `κ`. No dealer hands out the key zero, and the term
`(1 - 1/R)^D` pays for this device: at `R ≤ 2` it is at most `2⁻¹⁹²` from 192 deals on. No step runs `load`. Neither dealer nor party makes the test that pair
keys are not zero and differ, which uniform keys fail with a chance under `N³ 2⁻²⁵⁷` a deal, and no claim counts this chance.

**Cost.** The reduction answers a call of `stream` or `whole` by a whole draw, up to 3,850,756 vectors or `2^33.4` values at 17 of 25, with `2^41.5` additions
for the estimates as written. This work is not counted. It passes `2¹⁹²` from about `2¹⁵⁰` calls on, inside the cap of `2¹⁸⁰` calls, so the lattice terms of the
claims with seeds have content only at fewer calls. A call of the specification reads one part of such a stream. `Statement/All` joins this dealer with the engine and the samplers,
and `Statement/Parted` draws one part for a call. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image

/-! ## Another set-up for any scheme -/
section Reseed
variable {τ : Types} {O Z σ α : Type} {RO : O → Type} {V : Z → Type} (S : Scheme τ O RO)
  (setup : Prog Z V (τ.Pub × (τ.Id → S.State × σ) × S.Shared))
/-- `S` with a set-up that calls the further oracles `Z` and hands each party seeds beside its state. No step reads them. -/
abbrev reseeded : Scheme τ (O ⊕ Z) (Two RO V) :=
  { S with
    State := S.State × σ
    setup := setup.via fun z => call (R := Two RO V) (.inr z)
    step i run x c s := (fun r => (r.1, r.2, s.2)) <$> (S.step i run x c s.1).via fun
      | .inl y => call (R := Two (Two RO V) S.Ans) (.inl (.inl y)) | .inr y => call (R := Two (Two RO V) S.Ans) (.inr y)
    ideal bad c x z := onOracles (S.ideal bad c x z)
    verify pub k m s := onOracles (S.verify pub k m s) }
variable {S setup}
/-- The same log, read as one of `S`. -/
def sameLog (w : Log (reseeded S setup)) : Log S :=
  ⟨w.pub, w.events.map fun | .step i run x y n => .step i run x y n | .corrupt i => .corrupt i⟩
/-- The rules of `M`, with static corruption. -/
def sameModel (M : Model S) : Model (reseeded S setup) := { tolerates := M.tolerates, mobile := M.mobile, allows w := M.allows (sameLog w) }
/-- Answers the further oracles from a table, where a point with no value gets a fresh one, and passes the other moves on. -/
def passing (ν : (z : Z) → PMF (V z)) : (x : Move (reseeded S setup)) → ((z : Z) → Option (V z)) →
    Prog (Move S) Move.Reply (x.Reply × ((z : Z) → Option (V z)))
  | .oracle (.inl y), T => (·, T) <$> call (R := Move.Reply) (Move.oracle (S := S) y)
  | .oracle (.inr z), T => (T z).elim ((fun v => (v, update T z (some v))) <$> sample (ν z)) fun v => pure (v, T)
  | .step i run x, T => (·, T) <$> call (R := Move.Reply) (Move.step (S := S) i run x)
  | .corrupt _, T => pure (none, T)
  | .ideal c x, T => (·, T) <$> call (R := Move.Reply) (Move.ideal (S := S) c x)
end Reseed

/-! ## The dealer -/
variable {ρ : Row} {Γ : Setting}
/-- What the seed of a deal expands to: a seed for each piece, the dealer's own key, the seed of the matrix and the pair keys. -/
abbrev Expanded (ρ : Row) := (PieceSet ρ → B32) × B32 × Rho × (Party ρ → Party ρ → B32)
/-- Seeds for some of the pieces. -/
abbrev SeedList (ρ : Row) := PieceSet ρ → Option B32
/-- The seeds of the pieces that all parties of `G` hold. -/
def common (s : PieceSet ρ → B32) (G : Finset (Party ρ)) : SeedList ρ := fun U => if Disjoint U.1 G then some (s U) else none
/-- The oracles of the deal. `matrix` is ExpandA. -/
inductive Ora₄ (ρ : Row)
  | stream (seed : B32) | piece (seed : B32) (U : PieceSet ρ) | noiseKey (G : Finset (Party ρ)) (l : SeedList ρ)
  | noise (key : B32) (G : Finset (Party ρ)) | whole (key : B32) | matrix (rho : Rho)
abbrev Ora₄.Ans : Ora₄ ρ → Type
  | stream _ => Expanded ρ | piece .. | noise .. => Pair | noiseKey .. => B32 | whole _ => Deal ρ | matrix _ => Mat
def Ora₄.law : (z : Ora₄ ρ) → PMF z.Ans
  | stream _ => Common.unif _ | piece .. => wide ρ ρ.α | noiseKey .. => Common.unif _ | noise _ G => (ρ.noise G).elim (pure 0) fun a => wide ρ a
  | whole _ => deal ρ | matrix _ => Common.unif _
abbrev Code₄ (ρ : Row) := Prog (Ora₄ ρ) Ora₄.Ans
def ora₄ (z : Ora₄ ρ) : Code₄ ρ z.Ans := call z
/-- One value for each index of a finite type. -/
def every {ι β : Type} [Fintype ι] (f : ι → Code₄ ρ β) : Code₄ ρ (ι → β) :=
  (· ∘ Fintype.equivFin ι) <$> each _ fun k => f ((Fintype.equivFin ι).symm k)
/-- One deal from a fresh seed, from one key if `oneKey` holds. The noise in `u₀` is read under the dealer's own key. -/
def dealing (ρ : Row) (oneKey : Bool) : Code₄ ρ (Deal ρ × Expanded ρ) := do
  let x ← ora₄ (.stream (← sample (Common.unif B32)))
  if oneKey then (·, x) <$> ora₄ (.whole x.2.1) else
    let s ← every fun U => ora₄ (.piece (x.1 U) U)
    let e ← every fun G => if ρ.noise G = none then pure 0 else do
      let key ← if G = ∅ then pure x.2.1 else ora₄ (.noiseKey G (common x.1 G))
      (∑ U with Disjoint U.1 G, s U + ·) <$> ora₄ (.noise key G)
    pure (⟨s, e⟩, x)
/-- The seeds that party `i` gets. -/
def handed (oneKey : Bool) (s : PieceSet ρ → B32) (i : Party ρ) : SeedList ρ := if oneKey then fun _ => none else common s {i}
/-- Load: party `i` reads its pieces and the estimates of its groups from its seeds `l`, and takes `u₀` from the dealer. -/
def load (i : Party ρ) (l : SeedList ρ) (u₀ : Pair) : Code₄ ρ (Deal ρ) := do
  let s ← every fun U => (l U).elim (pure 0) fun x => ora₄ (.piece x U)
  let e ← every fun G => if G = ∅ then pure u₀ else if i ∉ G ∨ ρ.noise G = none then pure 0 else do
    let key ← ora₄ (.noiseKey G fun U => if Disjoint U.1 G then l U else none)
    (∑ U with Disjoint U.1 G, s U + ·) <$> ora₄ (.noise key G)
  pure ⟨s, e⟩
variable (Γ) (oneKey : Bool) (D : ℕ)
/-- The set-up, with at most `D` deals. -/
def setup₄ : Code₄ Γ.ρ ((types Γ).Pub × (Party Γ.ρ → (scheme₃ Γ).State × SeedList Γ.ρ) × Ideal Γ) := do
  let r ← firstSome ((fun r => if Γ.Δ.pass r.1 then some r else none) <$> dealing Γ.ρ oneKey) D
  let (d, s, _, rho, K) := r.getD (⟨0, 0⟩, 0)
  let A ← ora₄ (.matrix rho); let k : Public := ((rho, A), image A d.secret)
  pure ((k, d.estimate ∅), fun i => (((dealt k d K i, fun _ => none), 0, fun _ => none), handed oneKey s i), {})
/-- Glaze over ideal coins, with this dealer. -/
abbrev scheme₄ := reseeded (scheme₃ Γ) (setup₄ Γ oneKey D)
variable {Γ oneKey D}

/-! ## The reduction -/
/-- The table that the reduction starts with, from made-up seeds `s` and noise keys `κ`. `held i` is the part of the key of `i` in `C`. -/
def written (oneKey : Bool) (C : Finset (Party ρ)) (a : Rho × Mat) (held : Party ρ → Deal ρ) (s : PieceSet ρ → B32)
    (κ : Finset (Party ρ) → B32) : (z : Ora₄ ρ) → Option z.Ans :=
  let member (G : Finset (Party ρ)) := anyOf fun i => i ∈ C ∩ G ∧ ¬ oneKey ∧ ρ.noise G ≠ none
  fun
  | .matrix rho => if rho = a.1 then some a.2 else none
  | .piece x U => (anyOf fun i => i ∈ C \ U.1 ∧ ¬ oneKey ∧ x = s U).map fun i => (held i).piece U
  | .noiseKey G l => if l = common s G then (member G).map fun _ => κ G else none
  | .noise x G => if x = κ G then (member G).map fun i => (held i).estimate G - ∑ U with Disjoint U.1 G, (held i).piece U else none
  | _ => none
variable (C : Finset (Party Γ.ρ))
/-- The adversary of the game with an ideal dealer. -/
def unseeded {α : Type} (A : Adversary (scheme₄ Γ oneKey D) α) : Adversary (scheme₃ Γ) α := fun (pub, st) => do
  let s ← sample (Common.unif _); let κ ← sample (Common.unif _)
  Prod.fst <$> (A (pub, fun i => (st i).map (·, handed oneKey s i))).serve (passing Ora₄.law)
    (written oneKey C pub.1.1 (fun i => (st i).elim ⟨0, 0⟩ (·.1.1.2.2.key)) s κ)

/-! ## The claims -/
variable (n : Numbers) (Qr : ℕ) (A : Adversary (scheme₄ Γ oneKey D) (Forgery (types Γ)))
/-- The chance of a forgery. `aside` answers the oracles of the deal at random, with one table for the dealer and the adversary. -/
def advantage₄ : ℝ := let M : Model (scheme₄ Γ oneKey D) := sameModel (model₃ Γ n.Qa n.Qs Qr)
  (world₃ Γ).Pr (aside Ora₄.law (M.game C (M.unapproved 0) A))
def Counted₄ : Prop := ∀ x, Law.Calls Move.isOracle (A x) n.q ∧ Law.Calls (!·.isOracle) (A x) n.qM
/-- A call meets a hidden seed or key of one of the deals, whose mean number is at most `R`, or no deal passes. The calls are those of the adversary
and of later deals, each with at most `2 ^ (N + 2)`, which covers equal seeds. -/
def seedLoss (D N : ℕ) : ℝ := n.R * (n.q + D * 2 ^ (N + 2)) / 2 ^ 256 + (1 - 1 / n.R) ^ D
/-- **Seeds cost only their guesses.** -/
def Seeds : Prop := ∀ (Γ : Setting) oneKey D (C : Finset (Party Γ.ρ)) (n : Numbers) Qr (A : Adversary (scheme₄ Γ oneKey D) _),
  Γ.ρ ∈ rows → Γ.Δ.Sound n.R → #C < Γ.ρ.T → Counted₄ n A →
  advantage₄ C n Qr A ≤ advantage₃ C n Qr (unseeded C A) + seedLoss n D Γ.ρ.N ∧ Counted₃ n (unseeded C A)
/-- **The four layers joined.** Forgery against Glaze with this dealer reduces to key-only forgery. -/
def SeededToKeyOnly : Prop :=
  ∀ (Γ : Setting) oneKey D (C : Finset (Party Γ.ρ)) (n : Numbers) Qr (U : PieceSet Γ.ρ) j (A : Adversary (scheme₄ Γ oneKey D) _),
  Γ.Fits n → Γ.R.Tame → C ⊆ U.1 → Counted₄ n A → let n' := n.extracted
  advantage₄ C n Qr A ≤ seedLoss n D Γ.ρ.N + proofLoss n Γ.ρ.N + poolLoss n' Qr Γ.ρ.N + n'.realized.bound Γ.ρ.m
    (keyOnly (shownDeal U) (forger n'.realized C U j (realize C n.Qa n.Qs Qr (extracting C n.Qa n.Qs Qr (unseeded C A)))))
/-- The join, with the claim over an ideal dealer as a hypothesis. -/
def SeededJoin : Prop := WholeToKeyOnly → SeededToKeyOnly
/-- **The seeds give the key again.** After a deal with seeds, Load returns the part of the key that the party signs with, unless `t = 0`, as
it is if no deal passes. -/
def Loads : Prop := ∀ (Γ : Setting) D i, ∀ r ∈ ((Env.random Ora₄.law).law do
    let (pub, st, _) ← setup₄ Γ false D
    pure (pub.1.2, (st i).1.1.1.2.2.key, ← load i (st i).2 pub.2)).support, r.1 ≠ 0 → r.2.2 = r.2.1
/-- At 256 deals and up to 25 parties the loss lies under the term `R Q_h 2⁻²⁴⁶` of the proof, from `2²⁶` calls on, if half of all deals pass. From `2²⁸` calls on it
lies under `R Q_h 2⁻²⁴⁸`, the term of the smaller rows. -/
def SeedFigure : Prop := ∀ n : Numbers, ∀ N ≤ 25, 1 ≤ n.R → n.R ≤ 2 →
  (2 ^ 26 ≤ n.q → seedLoss n 256 N ≤ n.R * n.q / 2 ^ 246) ∧ (2 ^ 28 ≤ n.q → seedLoss n 256 N ≤ n.R * n.q / 2 ^ 248)

end Glaze.Game
