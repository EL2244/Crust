import Block.Controls.Statement
import Block.Statement.Composed
/-! # A broken scheme that loses the game on forgery

The wide masks hide `s₁` in share conversion. In the weakened scheme a party converts with masks 0. A printed thief plays the corrupt
party and the network of key generation as the relay of `Statement` does, reads `s₁` from the first sum and `t` from the last, and
signs a message of its choice as the stock signer does. No party is asked to sign. The game, the corrupt set, the caps and the goal are
those of `Block.secure`, and the thief meets the counts that this bound asks for. -/
noncomputable section
namespace Block.Controls
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open MoulinTracked.Signer (Kit)
open IdealSigner (Oracle)
variable [kit : Kit] [NeZero kit.m] {R : Resource}

/-- No wide masks: a party's own masks and its points of the dealt masks are 0. -/
def noMasks (f : Fetched) : Fetched := { f with wide := 0, dealt := (f.dealt.1, 0) }
/-- The opened `t~` in the last view of a key generation. -/
def tilde : List In → Vec 6 Fp | _ :: .opened _ _ t :: _ => t | _ => 0
/-- A program on the hash alone, as moves. -/
def hashing {α : Type} (p : Prog Bytes (fun _ => Out) α) : Net R α :=
  OptionT.lift (p.via fun y => call (Move.oracle (S := upon caps R) (.hash y)))
/-- Key generation, and then up to `n` passes of the stock signer on what the sums show. -/
def steal (n : ℕ) (msg : Bytes) : Net R (Forgery τ) := do
  name 0 (.keygen (com 0))
  let (L, _, dq, key) ← keying 0 (.keygen (com 0)) (.keygen (com 0) (.keygen 0)) fun _ => pure 0
  let A ← move (.oracle (.expandA key.1))
  let σ ← hashing (Stock.sign call 55 n (key.1, A) (dq, centred (reduceQ (tilde L) - A.app (modq dq))) msg)
  pure ⟨⟨key, com 0⟩, msg, σ.getD ⟨[], 0, fun _ => false⟩⟩
def thief (n : ℕ) (msg : Bytes) : Adversary (upon caps R) (Forgery τ) := fun _ =>
  (·.getD ⟨⟨default, com 0⟩, msg, [], 0, fun _ => false⟩) <$> (steal n msg).run
/-- The chance of a forgery over the resource `R`. -/
def forgeryOn (R : Resource) (A : Adversary (upon caps R) (Forgery τ)) : ℝ :=
  (capped (upon caps R) caps).adv (.random Oracle.law) {1, 3} ((capped _ caps).unanswered 4) A
/-- The key passes its test, and each coefficient of `t~` is below `2^20 q`. -/
def Trial.Kept (r : Trial) : Prop := Moulin.Kept (testBits r.s) (maskedImage r.A r.s r.x.κ)
/-- **Without the wide masks** the thief with `2^17` passes forges on each message whenever the key is kept, but for the stock signer's rate of failure.
By a crude bound on the first event, this is a chance of `2^-15` at least. Over the scheme's own resource the chance is the one
that `Block.secure` bounds, and the thief is within its counts. -/
def MasksNeeded : Prop := (∀ msg, chance [] Trial.Kept - 1 / 2 ^ 171 ≤ forgeryOn (edited caps noMasks) (thief (2 ^ 17) msg) ∧
    1 / 2 ^ 15 ≤ forgeryOn (edited caps noMasks) (thief (2 ^ 17) msg) ∧ Within caps (thief (R := (protocol caps).ideal) (2 ^ 17) msg) 4096 (2 ^ 18 + 3) 15) ∧
  ∀ A, forgeryOn (protocol caps).ideal A = forgery caps {1, 3} A
end Block.Controls
