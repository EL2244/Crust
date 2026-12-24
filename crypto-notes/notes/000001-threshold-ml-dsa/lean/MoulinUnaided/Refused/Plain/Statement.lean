import MoulinUnaided.Refused.Active.Statement
import MoulinUnaided.Witness.ActivePlay
/-! # The level of the game on real messages

The bounds of Active and Refused/Active stay true if the win is read at a lower level, where more messages count as signed. Here the win is written out with no level: a valid signature
under a key that an honest party generated and that no party was asked to move, where each request on the message that a party answered has an honest signer that did not. The bounds cover this win,
and it can be reached on a message that level 2 counts as signed. The scheme has no tokens, so levels 3 and 4 are one. Keys that move are left to the claims as they stand. -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Plain
open Common Common.Threshold Common.Channels Moulin Finset Classical MoulinUnaided.Joined
open OneKey (Tools)
open OneKey.Played (G₃ caps limits com loaded request Moves Net Codes round vow both go need padOf opening inEngine oracle)
open EngineWire.Played (nonces)
open IdealSigner (Oracle)

section
variable {O : Type} {R : O → Type} {S : Scheme τ O R} (w : Log S) (f : Forgery τ)
/-- The key was born in a committee with fewer than T corrupt parties, and no party took a command to move it. -/
def Kept : Prop := w.Born f.origin ∧ #{c ∈ f.origin.com.parties | w.Corrupt c} < f.origin.com.T ∧ ∀ i n c a, ¬ w.Started i n (.reshare f.origin c a)
def Unsigned : Prop := ∀ r : Request τ, r.share = f.origin → r.msg = f.msg → (∃ c, w.Answered c r) → ∃ c ∈ r.signers, ¬ w.Corrupt c ∧ ¬ w.Answered c r
def won (P : Log S → Forgery τ → Prop) : Goal S (Forgery τ) := fun f g => do
  pure ((← S.verify g.log.pub f.origin.key f.msg f.sig) ∧ Kept g.log f ∧ Unsigned g.log f ∧ P g.log f)
end
/-- **Both chances of a forgery cover this win**, with any further condition on the log. -/
def Covered : Prop := ∀ Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)]
  (party : Fin σ.U → Fin Z.n) F₀ Ψ (A : Active.Player Q T L n κ σ X (Forgery τ)) P,
  Active.chance party F₀ Ψ (won P) A ≤ Active.forgery party F₀ Ψ A ∧ Active.chance party F₀ Ψ (won P) A ≤ Active.Refused.forgery party F₀ Ψ A

variable (T : Tools G₃) (num : EngineWire.Name G₃ → ℕ → Engine.Piece → ℕ) (msg : Bytes)
/-- Key generation, a batch of parties 0 and 1 and its load, as in WholePlay. Then party 0 alone gets the request and sends round 1. -/
def asking : Net T Key := do
  let (key, old, s) ← opening T num
  let sid := num (loaded old, nonces (loaded old) 2) 0
  let (passed, _, d, _) ← OptionT.lift ((EngineWire.Played.session T.wider (loaded old) 2 s (rules 4) ((Layout.kindOf (loaded old)).last + 4)
    fun d => (⟨sid d, key, 0, 0⟩ : Entry)).via inEngine)
  need passed
  let (_, _, v) ← round 1 (.inl (.other (.batch (sid d) old {0, 1} .small))) (fun _ => .none) 0
  let y := In.loaded (v .load) (v .dw)
  let (e, _) ← vow 1 y (Place.at ⟨sid d, .batch old ⟨key, com⟩ {0, 1} .small, none, [y]⟩, []) 0
  both 1 .go e
  let _ ← need (padOf (← go 0 2 (.inl (.sign (request key (sid d) msg))) .none).2)
  pure key
/-- Then the bet of the forger of WholePlay, on the message of this request. -/
def halfway : Moves T (Forgery τ) := do
  let key := (← (asking T num msg).run).getD (keyOf 0 0)
  let A ← oracle (.expandA key.1)
  let mu ← Prog.via oracle (digest (fun y => call (Oracle.hash y)) ⟨key.1, A, key.2⟩ msg)
  let y ← oracle (.hash (mu ++ w1Encode (highBits (A.app (offsetVec 0)))))
  pure ⟨⟨key, com⟩, msg, take 48 y, offsetVec 0, fun _ => false⟩
/-- **The win can be reached on a message that level 2 counts as signed**: party 0 answered, and with the corrupt party 2 it reaches T = 2. The chance is positive along one path, on which
the key, the matrix and the nonce are 0. -/
def Split : Prop := ∀ T num msg (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin 3) (F₀ : K₀ → Half κ σ (KeyChain.Context (Active.plan T) κ σ X) → Octets 32) Ψ a b, Codes T num →
  party (σ.host a) = 1 → party (σ.host b) = 0 → κ.failure < 1 / 2 →
  0 < Active.chance party F₀ Ψ (won fun w f => (Active.board caps T limits 4).Trivial w w.Answered true f.origin f.msg 2) (Active.Played.handing a b (halfway T num msg))
/-- **This forger, with its batch and its request, keeps the counts** under which Active.Played.Meets meets the other premises. -/
def Within : Prop := ∀ T num msg (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) (a b : Fin σ.n),
  Active.Bounded (Active.Played.handing (κ := κ) (X := X) a b (halfway T num msg)) 8 32 256 512 512 2
end MoulinUnaided.Plain
