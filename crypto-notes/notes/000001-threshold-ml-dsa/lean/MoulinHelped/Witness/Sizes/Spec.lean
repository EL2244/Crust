import MoulinHelped.Statement
/-! # The main bound at the sizes of the note

The premises of `Unforgeable` hold together for committees of 25 at 13 and 17 signers with f = 12 and plain batches, and at 9 signers with f = 8 and five
slots, with all f corrupt parties among the signers and caps that serve 2^64 attempts if no batch fails. For one key and a classical adversary the loss is under one bit, a factor 1.9, once the advantage, with
its hash term, reaches twice the floor of the bound, and at 2^64 runs, 2^90 moves and 2^200 calls the floor is under 2^-104.9. No run that signs at these sizes is shown,
and no adversary whose advantage reaches twice the floor. -/
noncomputable section
namespace MoulinHelped.Witness.Sizes
open Common Finset MoulinMajority

/-- A fit committee of 25 with a valid batch of 32 attempts, k slots and w holders. The caps allow one key, 2^64 attempts, the 2^59 batches that hold
them, and a run for each party in each batch and in key generation. -/
def Sized (T f k w : ℕ) : Prop := ∃ (G : Setup) (t : Task G), G.Ok ∧ Clean.Sizes G (2 ^ 90) ∧ G.n = 25 ∧ G.members 0 = univ ∧ G.threshold 0 = T ∧ G.f 0 = f ∧
  G.maxKeys = 1 ∧ G.maxAttempts = 2 ^ 64 ∧ G.maxAttempts ≤ 32 * G.maxBatches ∧ 25 * (G.maxBatches + 1) ≤ G.maxRuns ∧ G.maxRuns = 2 ^ 64 ∧
  t.Ok ∧ t.committee = 0 ∧ t.attempts = 32 ∧ t.slots = k ∧ #t.holders = w ∧ #t.signers = T ∧ #(t.signers ∩ G.corrupt) = f
/-- The terms that no advantage enters, for one key. -/
def floor (G : Setup) (n M : ℕ) : ℝ := G.maxRuns / 2 ^ 329 + G.maxRuns / 2 ^ 169 + 1 / 2 ^ 133 + collision n M
/-- For one key, a forgery has at most 1.9 times the chance x of the key-only forger with its hash term, once x is at least twice the floor. -/
def OneBit : Prop := ∀ G A n M, Classical G A n M → G.maxKeys = 1 → let x := World.rom.nma65 true (forger G 0 A) + fixedPoint n M
  2 * floor G n M ≤ x → forgery G A ≤ 1.9 * x
/-- At 2^64 runs, 2^90 moves and 2^200 calls the floor is at most 1.01 · 2^-105, and the hash term at most 2^-311. -/
def Floor : Prop := ∀ (G : Setup) n M, G.maxRuns ≤ 2 ^ 64 → n ≤ 2 ^ 200 → M ≤ 2 ^ 90 → floor G n M ≤ 1.01 / 2 ^ 105 ∧ fixedPoint n M ≤ 1 / 2 ^ 311
def All : Prop := (Sized 13 12 0 25 ∧ Sized 17 12 0 25 ∧ Sized 9 8 5 17) ∧ OneBit ∧ Floor
end MoulinHelped.Witness.Sizes
