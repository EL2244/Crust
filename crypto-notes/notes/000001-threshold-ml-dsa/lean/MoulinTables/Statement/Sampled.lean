import MoulinTables.Statement.KeyValues
import MoulinTables.Statement.Two.Claims
import MoulinTables.Statement.Wire.Translator
import MoulinCores.Statement.Sampled

/-! # Frazil: noise from a finite table and the masked values of key generation, joined

In the other files a member of a panel draws its noise exactly, and key generation shows `ρ`, `A` and `t` alone. Here both parts of the noise come from
Moulin's chains of table draws on a finer grid, and are rounded (`Noise`). The adversary also gets the masked coefficients and the two masked numbers of the test
at the start, also under a key that fails its test. The claims bound these games by those of `Claims`, `Two/Claims` and `Wire/Translator`, for one key.
The messages in two rounds are in `Two/Wire/Sampled`.

**Against proofs/frazil.md.** The factor `exp 2^-88.4` for a party and an attempt holds for all chains that fit. It is paid for all `N` holders, where that file counts the
`M` preparers. The terms for messages and for known errors stand under the factors for the key and for the chains. Theorem 3 of proofs/serac-keys.md, as section
5 of proofs/frazil.md changes it, adds the terms for messages outside these factors.

The bytes that a sampler reads are uniform and unseen, and the forger still draws exactly. **Not joined:** the engine (see `Engine/Joined`), the program of key generation with its
shares, its other opened values (squares, cubes, the bits of the candidates, kept products) and its spoil, honest runs under the
chains, private seeds, pair keys and PRFs, digests, a matrix from ExpandA, many keys and quantum calls. Running time is not counted. The written adversary
draws a move of the centres for each holder, of `1280 n + 1536 (n - 1)` fair bits, at each commit, and on messages at each pass on an attempt. The claims for
any law of moves have content only where it is cheap to draw. The end terms are read at this adversary. The bounds also hold at the widest chains that
fit, where a response is almost never short, and some chain that fits lies under the caps of `Rate` (`Witness/SampledTwo`). -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly Finset Function Classical Moulin.Sampler
open MoulinCores (width Picked bits)

/-! ## Chains -/
/-- The chains `(m; a)` of the two parts. -/
abbrev Chains := MoulinCores.Chains
/-- The shares of a party at the places of both parts, and `none` off its panels. -/
abbrev Shares := Vec 5 (Option ℕ) × Vec 6 (Option ℕ)
/-- A move of the centres. -/
abbrev Shift := Vec 5 ℝ × Vec 6 ℝ
/-- The exact noise on the rings `2^n` and `2^(n - 1)`, with the deviations `σ` and the move `δ`. -/
def exactNoise (n : ℕ) (σ : ℝ × ℝ) (a : Shares) (δ : Shift) : PMF Pair := indep₂
  (fun i => (a.1 i).elim (pure 0) fun a => gauss σ.1 (q * a / 2 ^ n + δ.1 i)) fun i => (a.2 i).elim (pure 0) fun a => gauss σ.2 (q * a / 2 ^ (n - 1) + δ.2 i)
/-- `⌊(q a + e + 2^(n - 1))/2^n⌋`, for `e` from the chain `d`. -/
def rounded (n : ℕ) (d : ℕ × ℕ) (a : ℕ) : PMF ℤ := (fun e => (q * a + e + 2 ^ (n - 1)) / 2 ^ n) <$> wide d
/-- The sampler. -/
def drawn (n : ℕ) (d : Chains) (a : Shares) : PMF Pair :=
  indep₂ (fun i => (a.1 i).elim (pure 0) (rounded n d.first)) fun i => (a.2 i).elim (pure 0) (rounded (n - 1) d.second)
/-- The deviations that the chains give. -/
def devs (n : ℕ) (d : Chains) : ℝ × ℝ := (width d.first / 2 ^ n, width d.second / 2 ^ (n - 1))
/-- What the proof reads: `1 ≤ m ≤ 11` in the wide part and `1 ≤ m ≤ 10` in the narrow part, and each last weight is at most the next weight of the chain. -/
def ChainsFit (d : Chains) : Prop := (1 ≤ d.first.1 ∧ d.first.1 ≤ 11 ∧ d.first.2 ≤ w (d.first.1 + 1)) ∧
  1 ≤ d.second.1 ∧ d.second.1 ≤ 10 ∧ d.second.2 ≤ w (d.second.1 + 1)
/-- The moves `-u/2^n` and `-u/2^(n - 1)`, for uniform integers `u` of `n` and `n - 1` bits around 0. -/
def roundings (n : ℕ) : PMF Shift := do
  let u ← boxInt 5 (-2 ^ (n - 1)) (2 ^ n - 1); let v ← boxInt 6 (-2 ^ (n - 2)) (2 ^ (n - 1) - 1)
  pure (fun i => -(u i : ℝ) / 2 ^ n, fun i => -(v i : ℝ) / 2 ^ (n - 1))
/-- The sampler `ν` has masses of at most `F` times those of a move from `μ` followed by the exact draw. -/
def Under (n : ℕ) (σ : ℝ × ℝ) (ν : Shares → PMF Pair) (μ : PMF Shift) (F : ℝ) : Prop := ∀ a, RatioLe (.ofReal F) (ν a) (μ.bind (exactNoise n σ a))
/-- **The noise** (Lemma 2 of proofs/serac-keys.md, for both parts), for deviations of 3 or more, which a profile in bounds has. -/
def Noise : Prop := ∀ (r : Row) (d : Chains), ChainsFit d → 3 ≤ (devs r.n d).1 → 3 ≤ (devs r.n d).2 →
  Under r.n (devs r.n d) (drawn r.n d) (roundings r.n) (Real.exp (bits 88.4))
/-- **Chains by the rule in section 2 of proofs/serac-keys.md exist and fit,** on each row and for `h₁ = T₁ - f` and `h₂ = T₂ - f` up to 256. -/
def ChainsExist : Prop := ∀ (r : Row) (h₁ h₂ : ℕ), 1 ≤ h₁ → h₁ ≤ 256 → 1 ≤ h₂ → h₂ ≤ 256 → ∃ d : Chains, ChainsFit d ∧
  Picked (2 ^ r.n * √((r.smooth₁ + 32 * 1183 ^ 2) / h₁)) d.first ∧ Picked (2 ^ (r.n - 1) * √((r.smooth₂ + 1200 ^ 2) / h₂)) d.second

/-- The program that draws the masked values with no key, and then runs `A` once. -/
def feigning {Q α : Type} {Y : Q → Type} (A : KeyShown → Prog Q Y α) : Prog Q Y α := do A (← sample feigned)
/-- The factors for the key and for the chains at up to `2^65` attempts among `N` holders. -/
def factors (N : ℕ) : ℝ := 1.0018 * Real.exp (N * bits 23.4)

/-! ## Three rounds, over the ideal steps -/
section Three
variable {p : Profile} (ν : Shares → PMF Pair) (C C' : Finset p.Party) (Q : ℕ)
/-- The shares of party `j` for the nonce `x`. -/
def Split.shares (s : Split p) (a : Name) (x : Pair) (j : p.Party) : Shares :=
  (fun i => if j ∈ p.wide a i then some (s.unit₁ j i * Row.three.k₁ * x.1 i + s.base₁ j i).val else none,
    fun i => if j ∈ p.narrow a i then some (s.unit₂ j i * Row.three.k₂ * x.2 i + s.base₂ j i).val else none)
/-- The answers of the vault if the members draw by `ν`. The moves that a commit names are not read. -/
def Vault.sampled (key : Key) : (x : Ask p) → Vault p → PMF (x.Reply × Vault p)
  | .commit a C split, V => do
    let n := V.nonces a
    let y ← each p.N fun j => if j ∈ C then pure 0 else ν (split.shares a n.x j)
    pure ((modq (∑ j, y j).1 - n.mask, modq (∑ j, y j).2 + key.1.2.app n.mask), V)
  | x, V => Vault.answer key x V
/-- `game` with the sampler and the masked values. -/
def gameShown (A : KeyShown → Adversary p (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (maskedKey key.2)
  let (((msg, s), B), _) ← (around C C' Q (A w)).serve
    (fun | .inl x, V => (·, V) <$> call x | .inr x, V => sample (Vault.sampled ν key x V)) {}
  pure ((← accepts call 55 key.pub.pk msg s) ∧ B.key ≠ none ∧ msg ∉ B.signed)
/-- The adversary against exact noise. It names moves drawn from `μ` at each commit. -/
def moving {α : Type} (μ : PMF Shift) (A : Adversary p α) : Adversary p α :=
  let ask := call (R := Two (fun _ => Out) (Call.Reply (p := p)))
  A.via fun
    | .inr (.commit a s) => do
      let δ ← sample (each p.N fun _ => μ); ask (.inr (.commit a { s with move₁ := fun j => (δ j).1, move₂ := fun j => (δ j).2 }))
    | x => ask x
end Three
/-- **A sampler costs its factor for each holder and attempt, and the masked values cost 1.0018.** The counts of calls stay. -/
def Shown : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (ν : Shares → PMF Pair) (μ : PMF Shift) (F : ℝ)
  (A : KeyShown → Adversary p (Bytes × Sig)), Under 17 p.dev ν μ F →
  Pr (gameShown ν C C' Q A) ≤ 1.0018 * F ^ (Q * p.N) * Pr (game C C' Q (moving μ (feigning A))) ∧
  ∀ h m, (∀ w, (A w).Calls h m) → (moving μ (feigning A)).Calls h m
/-- **With exact noise and unread values the game is `game`,** for an adversary whose moves are set to zero. -/
def Exactly : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (A : Adversary p (Bytes × Sig)),
  Pr (gameShown (exactNoise 17 p.dev · 0) C C' Q fun _ => A) = Pr (game C C' Q (moving (pure 0) A))
/-- **The joined bound in numbers,** in three rounds. The counts of calls are those of `Shown`. -/
def JoinedNumbers : Prop := ∀ (p : Profile) (d : Chains) (C C' : Finset p.Party) (Q : ℕ) (A : KeyShown → Adversary p (Bytes × Sig)) (h m : ℕ) (a : ℝ),
  p.Ok → ChainsFit d → p.dev = devs 17 d → C ⊆ C' → #C' ≤ p.f → Q ≤ 2 ^ 65 → (∀ w, (A w).Calls h m) →
  Pr (gameShown (drawn 17 d) C C' Q A) ≤
    factors p.N * (floor Q h m + 2 ^ (0.19 + a / 256) * max (endTerm C C' Q (moving (roundings 17) (feigning A)) h m) (bits a))

/-! ## Two rounds, over the ideal steps

The definitions are those of three rounds, on the rings of the row. -/
namespace Two
variable {p : Profile} (ν : Shares → PMF Pair) (C C' : Finset p.Party) (Q : ℕ)
def Split.shares (s : Split p) (a : Name) (x : Pair) (j : p.Party) : Shares :=
  (fun i => if j ∈ p.wide a i then some (s.unit₁ j i * p.row.k₁ * x.1 i + s.base₁ j i).val else none,
    fun i => if j ∈ p.narrow a i then some (s.unit₂ j i * p.row.k₂ * x.2 i + s.base₂ j i).val else none)
def Vault.sampled (key : Key) : (x : Ask p) → Vault p → PMF (x.Reply × Vault p)
  | .commit a C split, V => do
    let t := V.attempts a
    let y ← each p.N fun j => if j ∈ C then pure 0 else ν (split.shares a t.x j)
    pure ((modq (∑ j, y j).1 - t.mask, modq (∑ j, y j).2 + key.1.2.app t.mask), V)
  | x, V => Vault.answer key x V
def gameShown (A : KeyShown → Adversary p (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (maskedKey key.2)
  let (((msg, s), B), _) ← (around C C' Q (A w)).serve
    (fun | .inl x, V => (·, V) <$> call x | .inr x, V => sample (Vault.sampled ν key x V)) {}
  pure ((← accepts call 55 key.pub.pk msg s) ∧ B.key ≠ none ∧ msg ∉ B.signed)
def moving {α : Type} (μ : PMF Shift) (A : Adversary p α) : Adversary p α :=
  let ask := call (R := Two (fun _ => Out) (Call.Reply (p := p)))
  A.via fun
    | .inr (.commit a s) => do
      let δ ← sample (each p.N fun _ => μ); ask (.inr (.commit a { s with move₁ := fun j => (δ j).1, move₂ := fun j => (δ j).2 }))
    | x => ask x
/-- **The factors, and the tie to `game`,** as in `Shown` and `Exactly`. The counts of calls stand in the joined bound. -/
def Shown : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ),
  (∀ (ν : Shares → PMF Pair) (μ : PMF Shift) (F : ℝ) (A : KeyShown → Adversary p (Bytes × Sig)), Under p.row.n p.dev ν μ F →
    Pr (gameShown ν C C' Q A) ≤ 1.0018 * F ^ (Q * p.N) * Pr (game C C' Q (moving μ (feigning A)))) ∧
  ∀ A : Adversary p (Bytes × Sig), Pr (gameShown (exactNoise p.row.n p.dev · 0) C C' Q fun _ => A) = Pr (game C C' Q (moving (pure 0) A))
/-- **The joined bound in numbers,** in two rounds. The counts of calls stay. -/
def JoinedNumbers : Prop := ∀ (p : Profile) (d : Chains) (C C' : Finset p.Party) (Q : ℕ) (A : KeyShown → Adversary p (Bytes × Sig)) (h m : ℕ) (a : ℝ),
  p.Ok → ChainsFit d → p.dev = devs p.row.n d → C ⊆ C' → #C' ≤ p.f → Q ≤ 2 ^ 65 → (∀ w, (A w).Calls h m) →
  let B := moving (roundings p.row.n) (feigning A)
  B.Calls h m ∧ Pr (gameShown (drawn p.row.n d) C C' Q A) ≤ factors p.N * (p.row.floor Q h m + 2 ^ (0.21 + a / 256) * max (endTerm C C' Q B h m) (bits a))
end Two

/-! ## Three rounds, on messages -/
namespace Wire
variable {p : Profile} {R : Rings p} (ν : Shares → PMF Pair) (C C' : Finset p.Party) (Q : ℕ)
/-- `move`, where a party draws its noise by `ν`. As there, it draws at all places, and sends on its panels alone. -/
def moveWith (key : Key) : (x : Move R) → Desk R × Vault p → With R Bytes (fun _ => Out) (x.Reply × Desk R × Vault p)
  | .commit j a, (W, V) => if W.Waits j a then do
      let m := W.at' (some (.attempt a)); let x := (V.nonces a).x
      let ((_, B), _) ← booked C Q key C' (.commit a (m.split C' a)) (W, V)
      if a ∈ B.committed then do
        let y ← sample (ν (fun i => some (m.share₁ C' a x.1 j i).val, fun i => some (m.share₂ C' a x.2 j i).val))
        let u ← send C C' (W.setting []) (values key V) y j (.commit a)
        pure (some ⟨.commit a, u⟩, { W with book := B, committed := insert (j, a) W.committed }, V)
      else pure (none, W, V)
    else pure (none, W, V)
  | x, s => move C C' Q key x s
/-- `game` with the sampler and the masked values. -/
def gameShown (A : KeyShown → Player R (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (maskedKey key.2)
  let ((msg, σ), W, _) ← aside Table.law ((A w).serve (σ := Desk R × Vault p) (fun
    | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, s => moveWith ν C C' Q key x s) ({}, {}))
  pure ((← accepts call 55 key.pub.pk msg σ) ∧ W.book.key ≠ none ∧ msg ∉ W.book.signed)
/-- The adversary against exact noise. It names moves of the centres, drawn from `μ`, at each pass on an attempt. -/
def moving {α : Type} (μ : PMF Shift) (A : Player R α) : Player R α :=
  let ask := call (R := Two (fun _ => Out) (Move.Reply (R := R)))
  A.via fun
    | .inr (.call (.hold j (.attempt a)) named) => do
      let δ ← sample (each p.N fun _ => μ)
      ask (.inr (.call (.hold j (.attempt a)) (update named (some (.attempt a))
        { named (some (.attempt a)) with move₁ := fun l => (δ l).1, move₂ := fun l => (δ l).2 })))
    | x => ask x
/-- **The factors on messages, and the tie to `move`:** with exact noise the two hosts agree wherever no move of the centres was named. -/
def Shown : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ),
  (∀ (ν : Shares → PMF Pair) (μ : PMF Shift) (F : ℝ) (A : KeyShown → Player R (Bytes × Sig)), Under 17 p.dev ν μ F →
    Pr (gameShown ν C C' Q A) ≤ 1.0018 * F ^ (Q * p.N) * Pr (game C C' Q (moving μ (feigning A)))) ∧
  ∀ key x (s : Desk R × Vault p), (∀ a, (s.1.at' (some (.attempt a))).move₁ = 0 ∧ (s.1.at' (some (.attempt a))).move₂ = 0) →
    moveWith (exactNoise 17 p.dev · 0) C C' Q key x s = move C C' Q key x s
/-- **The joined bound in numbers,** on messages. The counts of calls stay. -/
def JoinedNumbers : Prop := ∀ (p : Profile) (R : Rings p) (d : Chains) (C C' : Finset p.Party) (Q : ℕ) (A : KeyShown → Player R (Bytes × Sig))
  (h h' m : ℕ) (ε a : ℝ), p.Ok → R.Ok ε → ChainsFit d → p.dev = devs 17 d → C ⊆ C' → #C' = p.f → Q ≤ 2 ^ 65 → (∀ w, (A w).Calls h h' m) →
  let B := moving (roundings 17) (feigning A)
  B.Calls h h' m ∧ Pr (gameShown (drawn 17 d) C C' Q A) ≤ factors p.N * (2 * (h' + m) * ε + floor Q (h + 544 * m) (33 * m) +
    2 ^ (0.19 + a / 256) * max (endTerm C C' Q (translate C C' Q B) (h + 544 * m) (33 * m)) (bits a))
end Wire

end MoulinTables
