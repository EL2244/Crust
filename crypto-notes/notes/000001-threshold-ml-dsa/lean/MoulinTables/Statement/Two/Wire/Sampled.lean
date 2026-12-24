import MoulinTables.Statement.Sampled
import MoulinTables.Statement.Two.Wire.Translator

/-! # Frazil on messages in two rounds, with the chains and the masked values of key generation

The game of `Two/Wire/Game`, where a party draws both parts of its noise by a sampler, and the adversary first gets the masked values of key generation
(`maskedKey`). The definitions are those of three rounds in `Sampled`, on the rings of the row. The limits there and in `Two/Wire/Translator` stay, but for exact
noise. The draws of a garbler for its tables stay ideal, where proofs/frazil.md reads them from the private seed of its noise. -/
noncomputable section
namespace MoulinTables.Two.Wire
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (bits)
variable {p : Profile} {R : Rings p} (ν : Shares → PMF Pair) (C C' : Finset p.Party) (Q : ℕ)

/-- `move`, where a party draws its noise by `ν`. As there, it draws at all places, and sends on its panels alone. -/
def moveWith (key : Key) : (x : Move R) → Desk R × Vault p → With R Bytes (fun _ => Out) (x.Reply × Desk R × Vault p)
  | .commit j a, (W, V) => if W.Waits j a then do
      let m := W.at' (some (.attempt a)); let x := (V.attempts a).x
      let ((_, B), _) ← beside key (Book.step C C' Q (.commit a (m.split C' a)) W.book) V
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
  (∀ (ν : Shares → PMF Pair) (μ : PMF Shift) (F : ℝ) (A : KeyShown → Player R (Bytes × Sig)), Under p.row.n p.dev ν μ F →
    Pr (gameShown ν C C' Q A) ≤ 1.0018 * F ^ (Q * p.N) * Pr (game C C' Q (moving μ (feigning A)))) ∧
  ∀ key x (s : Desk R × Vault p), (∀ a, (s.1.at' (some (.attempt a))).move₁ = 0 ∧ (s.1.at' (some (.attempt a))).move₂ = 0) →
    moveWith (exactNoise p.row.n p.dev · 0) C C' Q key x s = move C C' Q key x s
/-- **The joined bound in numbers,** on messages in two rounds. The counts of calls stay. -/
def JoinedNumbers : Prop := ∀ (p : Profile) (R : Rings p) (d : Chains) (C C' : Finset p.Party) (Q : ℕ) (A : KeyShown → Player R (Bytes × Sig))
  (h h' m : ℕ) (ε a : ℝ), p.Ok → R.Ok ε → ChainsFit d → p.dev = devs p.row.n d → C ⊆ C' → #C' = p.f → Q ≤ 2 ^ 65 → (∀ w, (A w).Calls h h' m) →
  let B := moving (roundings p.row.n) (feigning A)
  B.Calls h h' m ∧ Pr (gameShown (drawn p.row.n d) C C' Q A) ≤ factors p.N * (2 * (h' + m) * ε + p.row.floor Q (h + 1088 * m) (49 * m) +
    2 ^ (0.21 + a / 256) * max (endTerm C C' Q (translate C C' Q B) (h + 1088 * m) (49 * m)) (bits a))

end MoulinTables.Two.Wire
