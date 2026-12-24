import MoulinMajority.Counted.Library
/-! # Witnesses: the hypotheses of Library can be met

The scheme in the proof of Figure never misses and hides nothing. -/
open Cost MoulinMajority.ManyKeys
noncomputable section
set_option exponentiation.threshold 1100
namespace MoulinMajority.Counted.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
open Cost.Data (code)
open MoulinMajority.ManyKeys (Hosts Ask)
variable {G : Setup}

/-- The hypotheses of Given. -/
def Hyps (k : Kit G) (D : Val → PMF ℤ) (x : Caps) : Prop := k.Ok ∧ 1 / 2 ^ 1000 ≤ x.ε ∧ Samples D x.ε ∧
  G.n + G.maxRuns + G.maxKeys + G.maxBatches + G.maxReshares + G.maxAttempts + k.m + x.M + x.B < 2 ^ 256 ∧ (∀ j, G.committee j < 2 ^ 256) ∧ (∀ ρ, G.threshold ρ < 2 ^ 256) ∧
  ∀ s, (k.K.gen s).1.length ≤ 4096 ∧ (k.K.gen s).2.length ≤ 4096
/-- Given asks for no more. -/
def Opens : Prop := ∀ claim, Given claim → ∀ (G : Setup) (k : Kit G) D x, Hyps k D x → claim G k x (library k D)
/-- The hypotheses are met at the caps of the concrete bound, with one corrupt party of three. -/
def Figure : Prop := ∃ (G : Setup) (k : Kit G) (D : Val → PMF ℤ), G.maxRuns = 2 ^ 64 ∧ G.maxKeys = 2 ^ 23 ∧ G.maxBatches = 2 ^ 64 ∧ G.maxAttempts = 2 ^ 60 ∧
  G.n = 3 ∧ #(G.members 0 ∩ G.corrupt) = 1 ∧ k.m = 2 ^ 80 ∧ k.K.fail = 0 ∧ k.K.clash ≤ 1 / 2 ^ 256 ∧
  ∀ M B, M + B < 2 ^ 255 → Hyps k D ⟨M, B, 1 / 2 ^ 1000⟩
abbrev Quantum (G : Setup) (α : Type) := Quantum.Attacker (Party G → Bytes) (BlockCall G) BlockCall.Reply α
def Wins : Prop := ∃ (G : Setup) (k : Kit G) (D : Val → PMF ℤ) (Q : Quantum G Win), let x : Caps := ⟨85, 2 ^ 30, 1 / 2 ^ 1000⟩
  Hyps k D x ∧ (G.maxRuns ≤ 2 ^ 64 ∧ G.maxKeys ≤ 2 ^ 23 ∧ G.maxBatches ≤ 2 ^ 64 ∧ G.maxAttempts ≤ 2 ^ 60) ∧ Brief x Q.shadow ∧ Q.Caps BlockCall.isOra 1 0 0 0 ∧
  (∀ i, Law.Calls BlockCall.isOra (Q.shadow i) 0) ∧ ∀ b, 0 < win k (adversaryWins b) Q.shadow
def Slot : Prop := ∀ (G : Setup) (α : Type) [Data α] (a : α) (x : Caps), (code a).size ≤ x.B → ∃ Q : Quantum G α,
  Q.Caps BlockCall.isOra 1 1 1 0 ∧ ¬ Q.Caps BlockCall.isOra 1 0 1 0 ∧ Brief x Q.shadow ∧ ∀ i, ¬ Law.Calls BlockCall.isOra (Q.shadow i) 0

abbrev Inj (α : Type) [Data α] : Prop := Injective (code : α → Val)
/-- Each code is one to one. -/
def Apart : Prop := ∀ (G : Setup) (k : Kit G),
  (Inj (Party G → Bytes) ∧ Inj (BlockCall G) ∧ (∀ z : BlockCall G, Inj z.Reply) ∧ Inj Win ∧ Inj Unit) ∧
  (Inj (Hosts k → Bytes) ∧ Inj (ManyKeys.Ask (Hosts k)) ∧ (∀ z : ManyKeys.Ask (Hosts k), Inj z.Reply) ∧ Inj Bool) ∧
  (Inj (Mat × Vec 6 Fq) ∧ Inj Bytes ∧ Inj Out ∧ Inj Solution) ∧ (Inj Mat ∧ Inj ℤ ∧ Inj (Fin 135 × ℤ)) ∧
  (Inj (Party G) ∧ Inj (ℕ × ℕ × Prop × Party G) ∧ Inj ℕ ∧ Inj (ℕ × Moulin.Proof.Class × List (Party G))) ∧
  Inj Dig ∧ Inj (Bytes × Bytes) ∧ Inj (Bytes × Coins) ∧ Inj Coins ∧ Inj Prop ∧ Inj Empty
/-- Each reply from below has at most 2^14 bits, and each input at most 2^20 + 2^16 n. -/
def Fits : Prop := ∀ (G : Setup) (k : Kit G) D x, Hyps k D x →
  ((∀ o : Out, (code o).size ≤ 2 ^ 14) ∧ (∀ y m (key : Coins), (code (some ((k.K.enc y m).1, key))).size ≤ 2 ^ 14) ∧
    (code (none : Option (Bytes × Coins))).size ≤ 2 ^ 14 ∧ ∀ r : Option Coins, (code r).size ≤ 2 ^ 14) ∧
  (∀ s : Hosts k → Dig, (code fun i => (k.K.gen (s i)).1).size ≤ 2 ^ 20 + 2 ^ 16 * G.n) ∧
  ∀ i : Mat × Vec 6 Fq, (code i).size ≤ 2 ^ 20
def Claims : Prop := (Opens ∧ Figure) ∧ (Wins ∧ Slot) ∧ Hop.Meets ∧ Apart ∧ Fits
end MoulinMajority.Counted.Witness
