import Block.Active.Free.Statement
import Block.Active.Bought.Statement
/-! # With no command, a block with one honest signer signs

The relay of `Block/Active/Bought` without its command to take up the block, in the game of `Block/Active/Free`. Three parties hold the key at `T = 2`, party 2 is
corrupt, and parties 0 and 2 sign. Party 0 passes the test of its share, the block enters, and a valid signature is noted. A forger
that bets on `t₁ = 0` wins. The chances are shown to be positive along one path, on which the key, the matrix and the nonce are 0
and the hash is constant. They show that the tests and the screen let these runs end, and nothing on how often. No resharing is played. -/
noncomputable section
namespace MoulinBlock.Active.Free
open Common Common.Threshold Common.Channels Moulin Block Block.Joined
open MoulinUnaided (Octets offsetVec)
open MoulinBlock.Engine (Piece)
open Block.Active.Played (G₃ caps limits com Moves Codes oracle handing)
open Block.Active.Bought (request opening block)
variable [Params]

/-- Key generation, then the block on the engine, the load and one attempt. -/
def relay (T : Tools G₃) (num : MoulinBlock.EngineWire.Name G₃ → ℕ → Piece → ℕ) (msg : Bytes) : Moves T (Session τ × Request τ) :=
  (fun r => let x := r.getD (keyOf 0 0); (⟨⟨x, com⟩, 0, 4⟩, request x msg)) <$> OptionT.run do
    let (key, old, s, sh, sq) ← opening T num
    block key old s sh sq msg
/-- After key generation, the forger bets that `t₁ = 0` and hands in a short `z` with no hints. -/
def forger (T : Tools G₃) (num : MoulinBlock.EngineWire.Name G₃ → ℕ → Piece → ℕ) (msg : Bytes) : Moves T (Forgery τ) := do
  let key := (← (opening T num).run).elim (keyOf 0 0) (·.1)
  let A ← oracle (.expandA key.1)
  let mu ← Prog.via oracle (digest (fun y => call (IdealSigner.Oracle.hash y)) ⟨key.1, A, key.2⟩ msg)
  let y ← oracle (.hash (mu ++ w1Encode (highBits (A.app (offsetVec 0)))))
  pure ⟨⟨key, com⟩, msg, take 48 y, offsetVec 0, fun _ => false⟩
/-- An honest coordinator notes a valid signature under a key that an honest party generated, on a request of whose signers all but one are corrupt.
The honest signer released its first message of the attempt, which it does only on a live attempt of a block that entered. -/
def signed {O : Type} {RO : O → Type} (S : Scheme τ O RO) : Goal S (Session τ × Request τ) := fun x g => open Classical in
  if g.log.Started x.1.i x.1.run (.coordinate x.2) then do
    pure ((← g.log.signed x.1 x.2) ∧ g.log.Born x.2.share ∧ ∃ i ∈ x.2.signers, (∀ j ∈ x.2.signers, g.log.Corrupt j ↔ j ≠ i) ∧ g.log.Answered i x.2)
  else pure False
def Plays : Prop := ∀ T num msg (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin 3) (F₀ : K₀ → Half κ σ (MoulinUnaided.KeyChain.Context (plan T) κ σ X) → Octets 32) Ψ a b, Codes T num →
  party (σ.host a) = 1 → party (σ.host b) = 0 → κ.failure < 1 / 2 →
  0 < chance party F₀ Ψ (Q := caps) (L := limits) (n := 4) (signed _) (handing a b (relay T num msg)) ∧
    0 < chance party F₀ Ψ (Q := caps) (L := limits) (n := 4) (Plain.early _) (handing a b (forger T num msg))
omit [Params] in
/-- **Both runs pass with no command**, at both parameter sets. -/
def Passes : Prop := @Plays .small ∧ @Plays .large
omit [Params] in
/-- **Both meet the counts of the figure.** `Block.Active.Played.Meets` has the other premises, for the same list of committees. -/
def Meets : Prop := ∀ [Params], AtCaps caps limits 4 64 (64 + caps.blocks) 4 256 2048 ∧
  ∀ T num msg (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) (a b : Fin σ.n),
    Keyed.Few (handing (κ := κ) (X := X) a b (relay T num msg)) 64 64 4 256 1024 1024 2 ∧
    Keyed.Few (handing (κ := κ) (X := X) a b (forger T num msg)) 64 64 4 256 1024 1024 2
end MoulinBlock.Active.Free
