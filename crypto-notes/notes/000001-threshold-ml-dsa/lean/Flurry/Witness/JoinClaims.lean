import Flurry.Witness.SetupClaims
import Flurry.Witness.At
/-! # Controls for the two tests of Join and for the hash of pair keys, and a quantum adversary that meets the counts

The plays hold for any identity scheme and any KEM that never fail, and break neither. This leaves out ML-DSA-65, whose signer may
give up, and ML-KEM, which may fail to decapsulate. Each play uses one key or one ciphertext of its own. -/
noncomputable section
open Common
namespace Flurry.Wit
open Classical Finset Function Setup
variable {G : Setting} {I : SigScheme Bytes fun _ => Out} {K : Kem Bytes (fun _ => Out) PairKey} {α : Type}

/-- Join, with the test of signatures if `sigs` holds, and the test that the ciphertexts differ if `apart` holds. -/
def joinBy (sigs apart : Prop) (S : Strings G K) (own : Party G → PairKey) (j : Party G) (c : Party G → K.CT × I.Sig) :
    Act (Desk G I K) (Below G I K) Unit := do
  let d ← get; let h ← need d.h
  test (j ∉ G.C ∧ j ∉ d.joined ∧ (apart → Set.InjOn (fun i => (c i).1) {i | i < j}))
  let _ ← each G.N fun i => if sigs ∧ i < j then passes i (S.pair h (i, j, (c i).1)) (c i).2 else pure ()
  let row ← each G.N fun i => if i = j then pure (own j) else if j < i then pure ((d.sent j i).elim 0 (·.2))
    else ext (.decaps h i j (c i).1)
  below (.name j row); modify fun d => { d with joined := insert j d.joined }
def hostBy (sigs apart : Prop) (S : Strings G K) (ek : Party G → K.EK) (own : Party G → PairKey) :
    (x : Move G I K) → Act (Desk G I K) (Below G I K) x.Value
  | .join j c => joinBy sigs apart S own j c
  | x => host S False ek own x
/-- A step with lasting keys, as `Setup.run` makes it. -/
def lasting (sk : Party G → I.SK) (dk : Party G → K.DK) (x : Ext G K) : Prog (Bytes ⊕ GIn G) (Low G) (x.Ans I) :=
  ((keyed sk dk x).via fun y => call (Sum.inl y)) >>= x.hashed fun s h i j => call (Sum.inr (keyAt s h i j))
/-- The parties' code and their lasting keys, below the layer. -/
def keyedBelow (sk : Party G → I.SK) (dk : Party G → K.DK) (a : Rho × Mat) : (x : Call G ⊕ Ext G K) → Mem G × Secrets G →
    Prog (Bytes ⊕ GIn G) (Low G) (Below G I K x × Mem G × Secrets G)
  | .inl x, s => (step (real a.2) a.1 a.2 x).run s
  | .inr x, s => (·, s) <$> lasting sk dk x
abbrev Play (G : Setting) (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey) (α : Type) :=
  (Party G → K.EK) → (Party G → I.PK) → Prog (Move G I K) Move.Reply α
/-- An event of the play's result, the desk and the rows of keys, in the full game up to its last check. -/
def played (sigs apart : Prop) (S : Strings G K) (p : Play G I K α) (E : α → Desk G I K → (Party G → Party G → PairKey) → Prop) :
    Prog (Bytes ⊕ GIn G) (Low G) Prop := do
    let id ← (each G.N fun _ => I.keygen).via fun y => call (Sum.inl y)
    let kem ← (each G.N fun _ => K.keygen).via fun y => call (Sum.inl y)
    let own ← sample (unif _); let a ← sample (unif (Rho × Mat))
    let r ← ((p (fun i => (kem i).1) fun i => (id i).1).serve (fun x => (hostBy sigs apart S (fun i => (kem i).1) own x).run)
      ⟨none, fun i => (id i).1, fun _ _ => none, ∅, [], []⟩).serve (keyedBelow (fun i => (id i).2) (fun i => (kem i).2) a)
      (.empty, ⟨Mem.named, 0, 0, 0⟩)
    pure (E r.1.1 r.1.2 r.2.1.named)
/-- The probability of the event. -/
def after (sigs apart : Prop) (S : Strings G K) (p : Play G I K α) (E : α → Desk G I K → (Party G → Party G → PairKey) → Prop) : ℝ :=
  Pr (aside GIn.law (played sigs apart S p E))
/-- The adversary runs an algorithm of the schemes by its own calls of `H`. -/
def byCalls (p : P α) : Prog (Move G I K) Move.Reply α :=
  p.via fun y => (fun o : Option Out => o.getD 0) <$> call (Move.core (.h y))
/-- Under each function `H` and on each path, signatures are made and pass, and ciphertexts decapsulate to their keys. -/
def NeverFail (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey) : Prop := ∀ H : Bytes → Out,
  At H (fun k => ∀ m, At H (fun s => ∃ u, s = some u ∧ At H id (I.verify k.1 m u)) (I.sign k.2 m)) I.keygen ∧
  At H (fun k => At H (fun c => At H (· = c.2) (K.decaps k.2 c.1)) (K.encaps k.1)) K.keygen
/-- No signature of an honest party passed on a string that the party did not sign. -/
def Unforged (d : Desk G I K) : Prop := ∀ x ∈ d.passed, x.1 ∉ G.C → (x.1, x.2.1) ∈ d.signed

/-- Parties 0 and 1 are honest, and the list has the name `h`. The play keeps the signature of party 0, puts a ciphertext of its own beside it, lets party 1 join,
and outputs `G` on its own secret. -/
def swapping (h : Bytes) : Play (trio {2}) I K (Option PairKey) := fun ek vk => do
  let c ← call (Move.list h vk ek); let x ← byCalls (K.encaps (ek 1))
  ((c.bind (· 0 1)).bind (·.2)).elim (pure none) fun u => do
    let _ ← call (Move.join 1 fun _ => (x.1, u)); call (Move.core (.g (keyAt x.2 h 0 1)))
/-- Party 0 is corrupt. It signs the ciphertext from party 1 to party 2 as its own, and lets party 2 join on it twice. -/
def copying (S : Strings (trio {0}) K) (h : Bytes) : Play (trio {0}) I K Unit := fun ek _ => do
  let k ← byCalls I.keygen; let c ← call (Move.list h (fun _ => k.1) ek)
  (c.bind (· 1 2)).elim (pure ()) fun y => do
    let t ← byCalls (I.sign k.2 (S.pair h (0, 2, y.1)))
    (y.2.bind fun u => t.map (u, ·)).elim (pure ()) fun u =>
      (fun _ => ()) <$> call (Move.join 2 fun i => (y.1, if i = 0 then u.2 else u.1))
/-- **What Join's two tests change.** The plays end at the rows of keys, and neither wins the game. The second test serves the reduction
to the KEM, which may not decapsulate its challenge, and no control shows a harm without it. With both tests the layer is that of the game. Without the test of signatures the adversary knows the
key that party 1 holds for its honest peer, with no forgery. With the test, a join with no forgery gives the key that the peer
made. Without the test that ciphertexts differ, party 2 decapsulates its honest peer's ciphertext for the corrupt party too. Under
each `H` and `G` its two keys are then `G` on one secret under two senders, which `Replays` prices. With the test it refuses. -/
def JoinTests : Prop := NeverFail echo openKem ∧
  (∀ G I K (S : Strings G K) ek own, hostBy (I := I) True True S ek own = host S False ek own) ∧ ∀ I K, NeverFail I K → ∀ h,
  (∀ S : Strings (trio {2}) K,
    after False True S (swapping (I := I) h) (fun k d row => 1 ∈ d.joined ∧ Unforged d ∧ k = some (row 1 0)) = 1 ∧ (S.Apart →
    after True True S (swapping (I := I) h) (fun _ d row => 1 ∈ d.joined → Unforged d → (d.sent 0 1).map (·.2) = some (row 1 0)) = 1)) ∧
  ∀ S : Strings (trio {0}) K,
    (∀ g, At g id (played True False S (copying (I := I) S h) fun _ d row => 2 ∈ d.joined ∧ Unforged d ∧
      ∃ s, row 2 0 = g (.inr (keyAt s h 0 2)) ∧ row 2 1 = g (.inr (keyAt s h 1 2)))) ∧
    after True True S (copying (I := I) S h) (fun _ d _ => 2 ∉ d.joined) = 1

/-- Party `i` encapsulates to `j` on the list `h`, and `j` decapsulates that ciphertext as one from `i'` on the list `h'`, under the same
KEM key. This is the chance that the two steps give one key. -/
def replayed (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey) (h h' : Bytes) (i i' j : Party G) : ℝ :=
  Pr (aside GIn.law do
    let id ← I.keygen.via fun y => call (Sum.inl y); let k ← K.keygen.via fun y => call (Sum.inl y)
    let c ← lasting (I := I) (fun _ => id.2) (fun _ => k.2) (.encaps h i j k.1)
    pure ((← lasting (I := I) (fun _ => id.2) (fun _ => k.2) (.decaps h' i' j c.1)) = c.2))
/-- **A replayed ciphertext gives another key.** Under its own list and sender the ciphertext gives the key that the sender holds, so
both steps hash one secret. Under another list or another sender the keys agree with chance `2^-256`. -/
def Replays : Prop := ∀ G I K, NeverFail I K → ∀ (h h' : Bytes) (i i' j : Party G),
  replayed I K h h' i i' j = if h = h' ∧ i = i' then 1 else 1 / 2 ^ 256
/-- One hidden uniform secret is hashed under two labels. The adversary reads the key from `i'` on the list `h'`, as from the storage of
`j`, calls `H` and `G`, and guesses the key from `i` on the list `h`. -/
def guessed (h h' : Bytes) (i i' j : Party G) (A : PairKey → Prog (Bytes ⊕ GIn G) (Low G) PairKey) : ℝ :=
  let key (s : PairKey) (h : Bytes) (i : Party G) : Prog (Bytes ⊕ GIn G) (Low G) PairKey :=
    (Ext.decaps (K := openKem) h i j 0).hashed (I := echo) (fun s h i j => call (Sum.inr (keyAt s h i j))) s
  Pr (aside GIn.law do let s ← sample (unif PairKey); let x ← A (← key s h' i'); pure (x = (← key s h i)))
/-- **The key under one label hides the key under another.** A classical adversary with `q` calls guesses it with chance at most
`(q + 1)/2^256`, and under one label the key that it read is the key. This is what the hash adds, for one secret and an ideal KEM. No game
with two lists is played. There the adversary picks the ciphertext at a label late, so the proof for quantum calls in `proofs/flurry-quantum.md` counts each
secret as a candidate for an input of `G`, while the classical one in `proofs/flurry.md` counts one. -/
def Hides : Prop := ∀ (G : Setting) (h h' : Bytes) (i i' j : Party G), guessed h h i i j pure = 1 ∧
  ∀ A q, (∀ k, Law.Calls (fun _ => true) (A k) q) → ¬ (h = h' ∧ i = i') → guessed h h' i i' j A ≤ (q + 1) / 2 ^ 256

/-- The registers of the witness: one slot, whose input is a bit and whose answer is a bit. -/
abbrev probeRegs : Quantum.Regs := { X := Bool, V := ZMod 2, W := Unit, K := 1 }
/-- The projection on the basis states whose input is the bit `b`. -/
def onInput (b : Fin 2) : Matrix probeRegs.Basis probeRegs.Basis ℂ := Matrix.diagonal fun z => if z.1 0 = (b = 1) then 1 else 0
/-- One slot over two points of `H`, called on both inputs at once from the state (|0⟩ + |1⟩)/√2, which adds a bit of the answer.
Then the input is measured, and a token is asked for under the measured bit, which is 0 or 1 with chance 1/2 each. -/
def probing (o : Output G I 0) : Quantum.Attacker ((Rho × Mat) × (Party G → I.PK) × (Party G → K.EK)) (Move G I K) Move.Reply
    (Output G I 0) where
  S := probeRegs
  start z := if z.2 = (fun _ => 0, ()) then ((Real.sqrt 2)⁻¹ : ℂ) else 0
  tree _ := .layer {0} (fun x => .ask (.core (.h [if x then 1 else 0])) fun r => .ret (((r.getD 0) 0).val : ZMod 2))
    (.act 1 onInput fun b => .ask (.core (.commit b.val)) fun _ => .ret o)
/-- It meets the two premises of the quantum claims together, with one call in superposition over both inputs and one move, and
not with fewer. Its first vector rests on two basis states. -/
def Probes : Prop := ∀ G I K (o : Output G I 0), let 𝒜 := probing (K := K) o
  (∃ z z', z ≠ z' ∧ 𝒜.start z ≠ 0 ∧ 𝒜.start z' ≠ 0) ∧ 𝒜.Caps Move.isHash 1 1 1 0 ∧ Moves 𝒜.shadow 1 1 0 ∧
    ∀ i, ¬ (𝒜.tree i).Caps Move.isHash (Law.Plain Move.isHash · 1) 0 1 0 ∧ ¬ (𝒜.shadow i).Calls (!·.isHash) 0
end Flurry.Wit
