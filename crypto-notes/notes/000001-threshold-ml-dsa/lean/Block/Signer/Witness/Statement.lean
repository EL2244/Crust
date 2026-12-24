import Block.Signer.Statement
import Moulin.Witness.Test
/-! # The two games can be played and won

These callers draw coins, make blocks on files, run attempts to their release and hand in one fixed signature. Each win is a blind guess of the
commitment hash of that signature, whose chance lies far below the floor of the bounds. So the callers test the games and the counts, and not the
solvers' terms. How often an honest attempt is released is not stated here, and no rule here lowers the count of hints. -/
noncomputable section
namespace BlockSigner.Witness
open Common Moulin Classical
open IdealSigner (Oracle Output)

/-- One coin for each parameter set, `n` attempts and no resharing. -/
def caps (n : ℕ) : Caps := ⟨0, n, fun _ => 1⟩
/-- At key set 4 the rule has `v₀ = 1` and `v₁ = 0`, with any `Centre`. The other key sets read no rule. -/
def Spread (D : KeySet) (R : Rule) : Prop := D = .four → (R.v₀ = fun _ => Pi.single 0 1) ∧ R.v₁ = fun _ => 0
/-- The fixed signature on `msg`, with `z = 0` and no hints, if the condition holds. -/
def hand (msg : Bytes) (yes : Prop) : Output := ⟨if yes then some (msg, ⟨take 48 Moulin.Witness.answer, 0, fun _ => false⟩) else none, []⟩
/-- Code on the oracles, run through the signer's oracle calls. -/
def asking {β : Type} (p : Prog Oracle Oracle.Answer β) : Prog Call Call.Reply β := p.via fun z => call (Call.oracle z)
/-- A key generation, and then code that reads `ρ` and `t`. -/
def keyed (k : Rho → Vec 6 Fq → Prog Call Call.Reply Output) : Adversary := fun _ => do
  let _ ← call (Call.mask 0 0); let sd ← call (Call.seed 0); let t ← call Call.publish
  k (sd.getD 0).rho (reduceQ (t.elim 0 Prod.snd))
variable (D : KeySet) (R : Rule) (k : Params) (file : Bytes) (j : Slot)
/-- A coin for the set `k`, its block on the file, and the opening of attempt `j` on the empty message. -/
def opening : Prog Call Call.Reply (Option (Vec 6 Fq)) := do
  let _ ← call (Call.coin (0, k)); let _ ← call (Call.block (0, k) file 0); call (Call.commit (0, k) j [] 0 0)
/-- The pick for the empty message, from `ρ`, `t` and the honest part of `w`. -/
def picking (rho : Rho) (t w : Vec 6 Fq) : Prog Oracle Oracle.Answer (Option Pick) := do
  let A ← call (Oracle.expandA rho); let mu ← digest (call <| Oracle.hash ·) (.of (rho, A) t) []
  pick D (moved D R file A (rounded w 0 0)) (call <| Oracle.hash ·) mu
/-- The opening, the test on the challenge of the pick and the release. It gives the verdict, if the release is answered. -/
def attempt (rho : Rho) (t : Vec 6 Fq) : Prog Call Call.Reply (Option Bool) := do
  let w ← opening k file j; let p ← asking (picking D R file rho t (w.getD 0))
  let _ ← call (Call.test (0, k) j (p.elim 0 Pick.c)); let z ← call (Call.release (0, k) j)
  pure (z.map Option.isSome)
/-- One key of key set 4 signs in a block of the first set and in a block of the second, and the caller then forges on another message. -/
def both (file' : Bytes) : Adversary := keyed fun rho t => do
  let b ← attempt .four R .first file j rho t; let b' ← attempt .four R .second file' j rho t
  pure (hand [0] (b = some true ∧ b' = some true))
/-- A caller that runs one attempt, and hands in the signature on `msg` if the verdict is `b`. -/
def finisher (b : Bool) (msg : Bytes) : Adversary := keyed fun rho t => do pure (hand msg ((← attempt D R k file j rho t) = some b))
/-- A caller that opens one attempt, leaves it and hands in the signature on its message. -/
def leaver : Adversary := keyed fun _ _ => do pure (hand [] (← opening k file j).isSome)

/-- The callers meet the counts, and responses can be released at each set that a key meets, at key set 4 for two sets under one key. -/
def Releases : Prop :=
  (∀ R file j file', (∀ i, Law.Calls Call.isOracle (both R file j file' i) 70) ∧ Sends Call.isOracle (both R file j file') 13 ∧
    (Spread .four R → 0 < (game .four R (caps 2) .message).chance (both R file j file'))) ∧
  ∀ D R, Spread D R → ∀ k ∈ D.sets, ∀ file j, 0 < (game D R (caps 1) .message).chance (finisher D R k file j true [0])
/-- All four games can be won by a forgery alone. The late games can be won on a message whose attempt was left or rejected, and the same callers
never win the signing games. Control: no late game is won on a message after its release. -/
def Forges : Prop := (∀ (F : Form) D R C new, 0 < (F.game D R C new).chance (keyed fun _ _ => pure (hand [] True))) ∧
  ∀ D R, ∀ k ∈ KeySet.sets D, ∀ file j new,
    (0 < (lateGame D R (caps 1) new).chance (leaver k file j) ∧ (game D R (caps 1) new).chance (leaver k file j) = 0) ∧
    ((Spread D R → 0 < (lateGame D R (caps 1) new).chance (finisher D R k file j false [])) ∧
      (game D R (caps 1) new).chance (finisher D R k file j false []) = 0) ∧
    (lateGame D R (caps 1) new).chance (finisher D R k file j true []) = 0
/-- Control: with `v₀ = 0` each opening at key set 4 repeats, so no release is answered. -/
def Repeated : Prop := ∀ R : Rule, (R.v₀ = fun _ => 0) → (∀ file A w, Repeats .four (moved .four R file A w)) ∧
  ∀ (F : Form) C new k file j b msg, (F.game .four R C new).chance (finisher .four R k file j b msg) = 0
/-- Control: a coin for a set that the key does not meet, past its cap or under a used name is refused, and so are a block with no coin and a
second block on one coin. -/
def Refused : Prop := ∀ D R C s (no : Name) σ,
  (no.2 ∉ KeySet.sets D ∨ C.coins no.2 ≤ σ.coins.countP (·.1.2 = no.2) ∨ σ.coins.lookup no ≠ none → answer D R C s (.coin no) σ = pure (none, σ)) ∧
  (σ.coins.lookup no = none ∨ σ.blocks.lookup no ≠ none → ∀ file a, answer D R C s (.block no file a) σ = pure (none, σ))
/-- An adversary with one quantum call of `H`, on a register for two points. -/
def probing : Quantum.Attacker Unit Call Call.Reply Output where
  S := { X := Bool, V := ZMod 2, W := Unit, K := 1 }
  start := Pi.single (fun _ => false, fun _ => 0, ()) 1
  tree _ := .layer {0} (fun x => .ask (.oracle (.hash [if x then 1 else 0])) fun o => .ret ((o 0).val : ZMod 2)) (.ret ⟨none, []⟩)
/-- It meets the caps that `Holds` asks of quantum adversaries. -/
def Probes : Prop := probing.Caps Call.isOracle 1 1 1 0 ∧ Sends Call.isOracle probing.shadow 0
end BlockSigner.Witness
