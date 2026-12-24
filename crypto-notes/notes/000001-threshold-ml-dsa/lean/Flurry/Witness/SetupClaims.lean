import Flurry.Statement.Setup
import Flurry.Witness.Claims
/-! # Witnesses for the full game -/
noncomputable section
open Common
namespace Flurry.Wit
open Classical Finset Function Setup Strong

/-- Byte forms that are apart exist for any KEM with countably many ciphertexts. -/
def StringsExist : Prop := ∀ (G : Setting) (K : Kem Bytes (fun _ => Out) PairKey), Countable K.CT → ∃ S : Strings G K, S.Apart
/-- A KEM whose ciphertext is its key, and a scheme whose signature is its message. They serve to run the game, and hide nothing. -/
abbrev openKem : Kem Bytes (fun _ => Out) PairKey :=
  ⟨Unit, Unit, PairKey, pure ((), ()), fun _ => (fun k => (k, k)) <$> sample (unif _), fun _ c => pure c⟩
abbrev echo : SigScheme Bytes fun _ => Out := ⟨Unit, Unit, Bytes, pure ((), ()), fun _ m => pure (some m), fun _ m s => pure (s = m)⟩
/-- Stock ML-DSA-65 on ideal draws meets the bound on calls, with `L` passes of the signer's loop. -/
def StockBounded : Prop := ∀ full L, Bounded (World.rom.mldsa full Stock.key L 55) openKem (2 * L + 4)

section
variable {P : ℕ} {π1 π2 : ℝ} {piece : PMF Pair} {row : ℕ → Row}
/-- An honest coordinator in the full game. It fixes the list, lets the two honest parties join, makes a key on the true sums,
collects both vouches and runs one session on the message 0. It hands in the certificate with the message and signature that
`out` makes of the session's signature. It stops at the first refused move, and reads a missing response as 0. -/
def coordinator (out : Sig → Bytes × Sig) : Adversary (group P π1 π2 piece row) echo openKem 1 := fun i =>
  let move (x : Move (group P π1 π2 piece row) echo openKem) : OptionT (Prog _ Move.Reply) x.Value := OptionT.mk (call x)
  (·.getD ⟨⟨⟨∅, 0, [], []⟩, ⟨0, 0, 0⟩, [], 0, Nat.zero_le _, Fin.elim0⟩, ∅, fun _ => []⟩) <$> OptionT.run do
    let c ← move (.list [] (fun _ => ()) fun _ => ())
    move (.join 0 fun _ => (0, [])); move (.join 1 fun _ => (c 0 1).elim (0, []) fun y => (y.1, y.2.getD []))
    let k ← keyRun (fun x => move (.core x)) i.1.1 i.1.2
    let v0 ← move (.vouch 0); let v1 ← move (.vouch 1)
    let x := out (← signRun (fun x => move (.core x)) i.1.2 k [0])
    pure ⟨⟨k.r, ⟨i.1.1, i.1.2, high k.t⟩, x.1, 1, le_rfl, fun _ => x.2⟩, {0, 1}, ![v0.getD [], v1.getD [], []]⟩
end
/-- The probability of an event of the full game on these two schemes. -/
def ends {G : Setting} (S : Strings G openKem) (𝒜 : Adversary G echo openKem 1)
    (E : Many G 1 × Prop × Desk G echo openKem → Prop → Mem G → Prop) : ℝ := Pr do
  let own ← sample (unif _)
  run call (keyed (fun _ => ()) fun _ => ()) (front S False (fun _ => ()) own (fun _ => ()) 𝒜) E
/-- The certificate passes on vouches that the honest parties made for that key. -/
def Certified {G : Setting} (y : Many G 1 × Prop × Desk G echo openKem) (m : Mem G) : Prop :=
  y.2.1 ∧ (∀ x ∈ y.2.2.passed, (x.1, x.2.1) ∈ y.2.2.signed) ∧ m.Backs y.1.r
/-- On the samplers of the specification the honest run ends in a certificate that passes. Nothing is said of responses. A guess, with `z = 0` on the message 1, wins
the game with a positive probability. -/
def SetupLives : Prop := ∀ S : Strings (small 640) openKem, let 𝒜 := coordinator fun _ => ([1], ⟨take 48 0, 0, fun _ => false⟩)
  ends S 𝒜 (fun y _ m => Certified y m) = 1 ∧ 0 < Setup.chance S 𝒜
/-- **An honest run of the full game signs.** For any distributions of short pieces and nonces, the certificate and the session's
signature pass with certainty, the limit of 55 hints apart, and both signers answered the request. The identity scheme and the KEM
are the two toy ones, and the rows of the specification are outside this claim. -/
def SetupSigns : Prop := ∀ piece nonce, Short piece 1000 150 → Short nonce 200000 20000 → ∀ S : Strings (brief piece nonce) openKem,
  ends S (coordinator fun sg => ([0], sg)) (fun y ok m => Certified y m ∧ ok ∧ y.1.m = 1 ∧
    ∃ ct ∈ complete m y.1.r y.1.msg, ∀ i ∈ ct.S, (i, ct) ∈ m.answered) = 1

/-! ## The control on the number of corrupt parties -/
/-- A scheme in which the key `true` accepts every signature and the key `false` none. Honest keys are `false`, so nobody forges
under them. -/
abbrev picky : SigScheme Bytes fun _ => Out :=
  ⟨Bool, Unit, Unit, pure (false, ()), fun _ _ => pure none, fun k _ _ => pure (k = true)⟩
/-- Two of three on the rows of the specification, with the corrupt set `C` and no opened offer. -/
abbrev trio (C : Finset (Fin 3)) : Setting :=
  ⟨3, 2, 0, 640, C, ShortLived.Draw.spread [1, 7], ShortLived.Draw.spread [1, 3], ShortLived.Draw.pair [1, 7] [1, 3], Rows.row true⟩
/-- Two corrupt parties vouch for a key of their own with `t₁ = 0`, under which `z = 0` signs. -/
def forger : Adversary (trio {1, 2}) picky openKem 1 := fun i => do
  let H (y : Bytes) : Prog (Move (trio {1, 2}) picky openKem) Move.Reply Out :=
    (fun o : Option Out => o.getD 0) <$> call (Move.core (.h y))
  let _ ← call (Move.list [] (fun _ => true) fun _ => ())
  let pk : PK := ⟨i.1.1, i.1.2, 0⟩
  let ct := take 48 (← H ((← digest H pk []) ++ w1Encode 0))
  pure ⟨⟨⟨{1, 2}, 0, pk.encode, []⟩, pk, [], 1, le_rfl, fun _ => ⟨ct, 0, fun _ => false⟩⟩, {1, 2}, fun _ => ()⟩
/-- **The premise on `C` is needed.** The group meets the premises with one corrupt party. With two, all other premises hold,
the forger wins with certainty, and the bound is under `2^-200`. The control tests the count of vouches, with no opened offer. -/
def NeedsThreshold : Prop := (trio {2}).Fit (1 / 2 ^ 77) ∧ (trio {1, 2}).Keeps 25 6 ∧ Bounded picky openKem 0 ∧
  Moves forger 1 0 0 ∧ (∀ i, Law.Calls Move.isHash (forger i) 3) ∧ ∀ S : Strings (trio {1, 2}) openKem,
    Setup.chance S forger = 1 ∧ bound S (1 / 2 ^ 77) 25 6 0 forger 1 0 0 (.counted 3) < 1 / 2 ^ 200
end Flurry.Wit
