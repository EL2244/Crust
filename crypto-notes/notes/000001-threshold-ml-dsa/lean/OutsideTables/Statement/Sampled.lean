import OutsideTables.Statement.Wire.Translator
import MoulinTables.Statement.Sampled

/-! # Frazil for outside signers: noise from a finite table and the masked values of key generation, on messages

In the other files a maker draws its noise exactly, and key generation shows `ρ`, `A` and `t` alone. Here both parts of the noise come from the chains of Frazil
(`MoulinTables/Statement/Sampled`), and the adversary first gets the masked values of key generation (`maskedKey`). This gives the factors `κ₀` and `exp Λ_n` of
Theorem 4 for one key. The factor `exp 2^-88.4` is paid for all `M` helpers, where proofs/outside-tables.md counts the `T₂` makers, and the error of the layer stands under the factors,
where that file adds it outside. The bytes of the sampler are uniform and unseen, and the forger still draws exactly. The written adversary draws up to `2^39.2` fair bits at each
hand-off, for 25 helpers and batches of `2^19`. The program of key generation, with its
shares and other opened values, is left out. -/
noncomputable section
namespace OutsideTables.Wire
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (bits)
open MoulinTables (Name Shares Shift ChainsFit Under KeyShown maskedKey feigning exactNoise drawn devs roundings factors floor)
variable {p : Profile} {R : Rings p}
/-- The shares of a maker, and `none` outside `R₁` and `R₂`. -/
def Mine.shares (m : Mine R) (s : Slot R) (n : Name) (a : p.Helper) : Shares :=
  (fun i => if a ∈ p.wide n then some (m.share₁ s n a i).val else none, fun i => if a ∈ p.narrow n then some (m.share₂ s n a i).val else none)
variable (sampler : Shares → PMF Pair) (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ)
/-- `move`, where a maker draws its noise by the sampler. The moves of the centres are not read. -/
def moveWith (key : Key) : (x : Move R) → Desk R × Vault p → With R Bytes (fun _ => Out) (x.Reply × Desk R × Vault p)
  | .hand a b ν, (W, V) => (W.book.orders b).elim (pure (none, W, V)) fun x => if W.Ready C a b x then do
      let ν := W.naming b ν
      let (W, _) ← (List.range x.attempts).foldlM (fun s i => (·.2) <$> booked C Cs cap key True (.commit (nameOf b i) (ν.split C' (nameOf b i))) s) (W, V)
      let W := { W with named := update W.named b (some ν) }
      if ∀ i < x.attempts, nameOf b i ∈ W.book.committed then do
        let m ← points C' key V ν b a
        (fun u => (some u, { W with handed := insert (a, b) W.handed }, V)) <$> hand C Cs m ν W.matrix a (fun n => sampler (m.shares (ν.slot n) n a)) b x
      else pure (none, W, V)
    else pure (none, W, V)
  | x, s => move C C' Cs cap key x s
/-- `game` with the sampler and the masked values. -/
def gameShown (P' : KeyShown → Player R (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (maskedKey key.2)
  let ((msg, σ), W, _) ← aside Table.law ((P' w).serve (σ := Desk R × Vault p) (fun
    | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, s => moveWith sampler C C' Cs cap key x s) ({}, {}))
  pure ((← accepts call 55 key.pub.pk msg σ) ∧ W.book.key ≠ none ∧ msg ∉ W.book.signed)
/-- The adversary against exact noise. It names moves of the centres, drawn from `μ`, at each hand-off. -/
def moving {α : Type} (μ : PMF Shift) (P' : Player R α) : Player R α :=
  let ask := call (R := Two (fun _ => Out) (Move.Reply (R := R)))
  P'.via fun
    | .inr (.hand a b ν) => do
      let δ ← sample (each p.most fun _ => each p.M fun _ => μ); ask (.inr (.hand a b { ν with move n := beyond δ n.unpair.2 }))
    | x => ask x
/-- **A sampler costs its factor for each helper and attempt, and the masked values cost 1.0018.** With exact noise and no move of the centres the two hosts agree. -/
def Shown : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ),
  (∀ (sampler : Shares → PMF Pair) (μ : PMF Shift) (F : ℝ) (P' : KeyShown → Player R (Bytes × Sig)), Under 17 p.dev sampler μ F →
    Pr (gameShown sampler C C' Cs cap P') ≤ 1.0018 * F ^ (cap * p.M) * Pr (game C C' Cs cap (moving μ (feigning P')))) ∧
  ∀ key x (s : Desk R × Vault p), (∀ a b ν, x = .hand a b ν → (s.1.naming b ν).move = 0) →
    moveWith (exactNoise 17 p.dev · 0) C C' Cs cap key x s = move C C' Cs cap key x s
/-- **The joined bound in numbers,** on messages. The counts of calls stay. -/
def JoinedNumbers : Prop := ∀ (p : Profile) (R : Rings p) (d : MoulinTables.Chains) (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ)
  (P' : KeyShown → Player R (Bytes × Sig)) (h g m u : ℕ) (ε ε' a : ℝ), Fine C C' Cs R ε ε' → ChainsFit d → p.dev = devs 17 d → cap ≤ 2 ^ 65 →
  (∀ w, (P' w).Calls h g m u) → let B := moving (roundings 17) (feigning P'); let h' := h + 34 * m; let m' := 3 * m + p.most * u
  B.Calls h g m u ∧ Pr (gameShown (drawn 17 d) C C' Cs cap P') ≤ factors p.M * (layer p cap g u ε ε' + m' * bits 256 + floor cap h' m' +
    2 ^ (0.19 + a / 256) * max (endTerm C Cs cap (translate C C' Cs cap B) h' m') (bits a))

end OutsideTables.Wire
