import Block.Controls.Statement.Forges
/-! # A scheme that does not bind the message to its approval loses the game on forgery

In the weakened scheme a party that is told to sign runs the four rounds on a fixed message, whatever message its application approved.
A printed relay plays key generation, the join, the coin, a block and one attempt as the relay of `Statement` does, with no resharing, builds
the signature as a coordinator would and hands it in as a forgery. -/
noncomputable section
namespace Block.Controls
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open MoulinTracked.Signer (Kit)
open IdealSigner (Oracle)
variable [kit : Kit] [NeZero kit.m] {R : Resource}

/-- A command to sign, with the message `m` in place of its own. -/
def reworded (m : Bytes) : Command τ ⊕ In → Command τ ⊕ In | .inl (.sign r) => .inl (.sign { r with msg := m }) | x => x
/-- The parties sign `m` on each command to sign. -/
abbrev unbound (R : Resource) (m : Bytes) : Scheme τ Oracle Oracle.Answer :=
  { upon caps R with step := fun i n x => (upon caps R).step i n (reworded m x) }
/-- A move, as the same move against the weakened scheme, but that a command to sign names the message `asked`. -/
def asking (m asked : Bytes) : (x : Move (upon caps R)) → Prog (Move (unbound R m)) Move.Reply x.Reply
  | .oracle z => call (Move.oracle (S := unbound R m) z)
  | .step i n x => call (Move.step (S := unbound R m) i n (reworded asked x))
  | .corrupt i => call (Move.corrupt (S := unbound R m) i)
  | .ideal c x => call (Move.ideal (S := unbound R m) c x)
/-- Key generation, a block and one attempt on `msg`, and the signature from the sum of the responses. -/
def gathering (msg : Bytes) : Net R (Forgery τ) := do
  let (key, dq) ← keygen; let (W, _, Z) ← sign 0 0 key 0 dq msg 0
  let A ← move (.oracle (.expandA key.1))
  let p ← OptionT.mk ((Core.pickOn call key msg (unpack W)).via fun z => call (Move.oracle (S := upon caps R) z))
  let z := reduce Z + offsetVec p.offset
  pure ⟨⟨key, com 0⟩, msg, p.ct, z, hintsFor ⟨key.1, A, key.2⟩ p.c z (bucket (offsetBy A (unpack W) p.offset))⟩
def gatherer (msg : Bytes) : Adversary (upon caps R) (Forgery τ) := fun _ =>
  (·.getD ⟨⟨default, com 0⟩, msg, [], 0, fun _ => false⟩) <$> (gathering msg).run
/-- **Without the binding** the relay has another message approved, and forges on `msg` whenever the attempt passes. Against the scheme,
where it must have `msg` approved for this run, it never wins. -/
def BindingNeeded : Prop := ∀ msg, (∀ asked ≠ msg, chance msg Trial.Passes ≤
    (capped (unbound (protocol caps).ideal msg) caps).adv (.random Oracle.law) {1, 3} ((capped _ caps).unanswered 4)
      fun i => (gatherer (R := (protocol caps).ideal) msg i).via (asking msg asked)) ∧
  forgery caps {1, 3} (gatherer msg) = 0
end Block.Controls
