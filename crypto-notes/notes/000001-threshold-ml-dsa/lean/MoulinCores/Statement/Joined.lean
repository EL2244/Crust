import MoulinCores.Statement.Sampled
import MoulinCores.Statement.KeyValues
import MoulinCores.Statement.Wire.Translator
import MoulinCores.Statement.Wire.FirstTranslator

/-! # Serac: the opened values of key generation, the chains and the messages, joined

Theorem 3 of proofs/serac-keys.md joins all steps from real messages to key-only forgery. This file joins the steps that stand in
the other files, for one key. The adversary first gets the masked values `e` and `D_i` of key generation (`opened`), honest signers draw their noise by
a sampler, and the steps after the message are ideal (`JoinedNumbers`) or the messages of either kind (`Wire.Joined`, `Wire.First.Joined`).

**Against Theorem 3.** The factor 1.0044 is `κ`, and `exp(T 2^-22)` is `exp Λ_n` at the cap of `2^67` attempts. The term for weights, wraps, locks and tags stands under these
two factors here. The adversary gets the opened values at the start, under each key, also one that fails its test.

**Not joined:** the engine and its error, the program of key generation with its shares and its spoil, pair keys, seeds and private seeds
(the terms for PRFs and ML-KEM), digests and salts, a matrix from ExpandA, many keys, quantum calls, and finite draws in the forger. Calls of the hash are
counted (`JoinedCounts`), and running time is not. So the claims have content only where the rings, panels, maps and coins of the profile are cheap. -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile}

/-- The masked values that key generation opens. -/
abbrev Opened := Vec 5 ℤ × Fp × Fp
/-- The program that draws these values with no key, and then runs `A` once. -/
def feigning {Q α : Type} {Y : Q → Type} (A : Opened → Prog Q Y α) : Prog Q Y α := do A (← sample feigned)
/-- The vault with the sampler `ν`, beside the hash. -/
def sampling {Q : Type} {Y : Q → Type} (hash : Bytes → Prog Q Y Out) (ν : Vec 5 Short → PMF Pair) (key : Key) :
    (x : Bytes ⊕ Ask p) → Vault p → Prog Q Y (Two (fun _ => Out) Ask.Reply x × Vault p)
  | .inl x, V => (·, V) <$> hash x
  | .inr x, V => sample (Vault.sampled ν key x V)
/-- `gameWith` for an adversary that first gets the opened values. -/
def gameShown (ν : Vec 5 Short → PMF Pair) (C : Finset p.Party) (N : Counts) (A : Opened → Adversary p (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (opened key.2.1)
  let (((msg, s), B), _) ← (around C N (A w)).serve (sampling call ν key) {}
  pure ((← accepts call 55 key.pub.pk msg s) ∧ B.key ≠ none ∧ msg ∉ B.signed)
/-- **The opened values cost the factor 1.0044.** -/
def ShownKey : Prop := ∀ (p : Profile) (C : Finset p.Party) (N : Counts) (ν : Vec 5 Short → PMF Pair) (A : Opened → Adversary p (Bytes × Sig)),
  Pr (gameShown ν C N A) ≤ 1.0044 * Pr (gameWith ν C N (feigning A)) ∧ ∀ h m, (∀ w, (A w).Calls h m) → Adversary.Calls (feigning A) h m
/-- The bound of `InNumbers` plus a term `e`, under the factors for the key and the chains. -/
def joinedBound (p : Profile) (N : Counts) (a e y : ℝ) : ℝ := 1.0044 * Real.exp (p.T * bits 22) *
  (e + bits 217 + N.tests * bits 166 + 2 ^ (0.185 + a / 1024) * max y (bits a))
/-- The profile is in bounds, its widths are those of chains that fit, and the counts are under the caps. -/
def Chains.Serve (d : Chains) (p : Profile) (N : Counts) : Prop := p.Ok ∧ d.Fit ∧ p.dev = d.dev ∧ N.tries ≤ 2 ^ 67 ∧ N.tests ≤ 2 ^ 65
/-- **The key and the chains, over the ideal steps.** -/
def JoinedNumbers : Prop := ∀ (p : Profile) (d : Chains) (C : Finset p.Party) (N : Counts) (A : Opened → Adversary p (Bytes × Sig)) (h m : ℕ)
  (a : ℝ), d.Serve p N → #C ≤ p.f → (∀ w, (A w).Calls h m) →
  Pr (gameShown d.draw C N A) ≤ joinedBound p N a 0 (endTerm C N (moving roundings (feigning A)) h m)

/-- The record of the noises after an entry that took the vault from `V` to `V'`. -/
def noted (y : Name → p.Party → Vec 5 Fq) (a : Name) (j : p.Party) (V V' : Vault p) : Name → p.Party → Vec 5 Fq :=
  update y a (update (y a) j (y a j + modq ((V'.tries a).noise.1 - (V.tries a).noise.1)))

/-! ## The second kind on messages -/
namespace Wire
variable {R : Rings p} (ν : Vec 5 Short → PMF Pair) (C C' : Finset p.Party) (N : Counts)
/-- `move`, where an entry draws its noise by `ν`. An entry sends no message. -/
def moveWith (key : Key) : (x : Move R) → State (R := R) → With (R := R) Bytes (fun _ => Out) (x.Reply × State (R := R))
  | .call (.act n (.enter i j E δ)) .., (W, V, y) => (fun o => ((o.1.1, none), { W with book := o.1.2 }, o.2, noted y (n, i) j V o.2)) <$>
      (Book.step C N (.act n (.enter i j E δ)) W.book).serve (sampling (fun z => call (R := Two (fun _ => Out) Table.Val) (.inl z)) ν key) V
  | x, s => move C C' N key x s
/-- `game` with the sampler and the opened values. -/
def gameShown (A : Opened → Player R (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (opened key.2.1)
  let ((msg, σ), W, _) ← aside Table.law ((A w).serve (σ := State) (fun
    | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, s => moveWith ν C C' N key x s) ({}, {}, 0))
  pure ((← accepts call 55 key.pub.pk msg σ) ∧ W.book.key ≠ none ∧ msg ∉ W.book.signed)
/-- The adversary against exact noise. It names a move drawn from `μ` at each entry, at the cost of one draw. -/
def moving {α : Type} (μ : PMF (Vec 5 ℝ)) (A : Player R α) : Player R α :=
  let ask := call (R := Two (fun _ => Out) (Move.Reply (R := R)))
  A.via fun
    | .inr (.call (.act n (.enter i j E _)) x y) => do ask (.inr (.call (.act n (.enter i j E (← sample μ))) x y))
    | x => ask x
/-- **The key, the chains and the messages of the second kind.** With exact noise, an adversary that ignores the opened values wins as often as it
wins `game` with its moves set to zero. -/
def Joined : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (N : Counts),
  (∀ A : Player R (Bytes × Sig), Pr (gameShown (p.noise · 0) C C' N fun _ => A) = Pr (game C C' N (moving (pure 0) A))) ∧
  ∀ (d : Chains) (A : Opened → Player R (Bytes × Sig)) (h h' m : ℕ) (ε a : ℝ), d.Serve p N → R.Ok ε → C ⊆ C' → #C' = p.f →
    (∀ w, (A w).Calls h h' m) → Pr (gameShown d.draw C C' N A) ≤
      joinedBound p N a ((h' + m) * ε) (endTerm C N (translate C C' N (moving roundings (feigning A))) (h + 4 * m) (2 * m))
end Wire

/-! ## The first kind on messages -/
namespace Wire.First
variable {R : Rings p} (panel : p.Crew → Finset p.Party) (ν : Vec 5 Short → PMF Pair) (C C' : Finset p.Party) (N : Counts)
def moveWith (key : Key) : (x : Move R) → State R → Code R (x.Reply × State R)
  | .call (.act n (.enter i j E δ)) .., s => (fun o => ((o.1.1, none, False),
      { s with desk := { s.desk with book := o.1.2 }, vault := o.2, noise := noted s.noise (n, i) j s.vault o.2 })) <$>
      (Book.step C N (.act n (.enter i j E δ)) s.desk.book).serve
        (sampling (fun z => call (R := Two (fun _ => Out) Table.Val) (.inl z)) ν key) s.vault
  | x, s => move panel C C' N key x s
def gameShown (A : Opened → Player R (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (opened key.2.1)
  let ((msg, σ), s) ← aside Table.law ((A w).serve (σ := State R) (fun
    | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, s => moveWith panel ν C C' N key x s) {})
  pure ((← accepts call 55 key.pub.pk msg σ) ∧ s.desk.book.key ≠ none ∧ msg ∉ s.desk.book.signed)
def moving {α : Type} (μ : PMF (Vec 5 ℝ)) (A : Player R α) : Player R α :=
  let ask := call (R := Two (fun _ => Out) (Move.Reply (R := R)))
  A.via fun
    | .inr (.call (.act n (.enter i j E _)) x y z) => do ask (.inr (.call (.act n (.enter i j E (← sample μ))) x y z))
    | x => ask x
/-- **The key, the chains and the messages of the first kind.** The first part is as in the second kind. -/
def Joined : Prop := ∀ (p : Profile) (R : Rings p) (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party) (N : Counts),
  (∀ A : Player R (Bytes × Sig), Pr (gameShown panel (p.noise · 0) C C' N fun _ => A) = Pr (game panel C C' N (moving (pure 0) A))) ∧
  ∀ (d : Chains) (A : Opened → Player R (Bytes × Sig)) (h h' m : ℕ) (ε a : ℝ), d.Serve p N → Ok R panel ε → C ⊆ C' → #C' = p.f →
    (∀ w, (A w).Calls h h' m) → Pr (gameShown panel d.draw C C' N A) ≤
      joinedBound p N a ((h' + 4 * m) * ε) (endTerm C N (translate panel C C' N (moving roundings (feigning A))) (h + 4 * m) m)
end Wire.First

/-- **The calls of the three forgers.** For an adversary with `h` calls of the hash and `m` calls of the game, the key-only forger calls the hash at most
`h + 4m` times over the ideal steps, `h + 12m` times on the messages of the second kind and `h + 8m` times on those of the first. It answers
the `h'` calls for weights, wraps and locks from a table of its own, which is not counted. -/
def JoinedCounts : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (N : Counts) (h h' m : ℕ) (k : Public),
  (∀ A : Opened → Adversary p (Bytes × Sig), (∀ w, (A w).Calls h m) →
    Law.Calls (fun _ => true) (forger N C (moving roundings (feigning A)) k) (h + 4 * m)) ∧
  ∀ R : Wire.Rings p, (∀ A : Opened → Wire.Player R (Bytes × Sig), (∀ w, (A w).Calls h h' m) →
    Law.Calls (fun _ => true) (forger N C (Wire.translate C C' N (Wire.moving roundings (feigning A))) k) (h + 12 * m)) ∧
  ∀ (panel : p.Crew → Finset p.Party) (A : Opened → Wire.First.Player R (Bytes × Sig)), (∀ w, (A w).Calls h h' m) →
    Law.Calls (fun _ => true) (forger N C (Wire.First.translate panel C C' N (Wire.First.moving roundings (feigning A))) k) (h + 8 * m)

end MoulinCores
