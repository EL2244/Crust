import Selection.Spec.Digest
/-!
# A small selection signature, to test the definitions

Schnorr's protocol with an oracle for the group. The key is `w`, the public part of a presignature is `E(r)`, the
hidden value is a nonce of `k` field elements, and the opening is `r + ch·w`. The oracle `mk(ch, z) = E(z + ch·w)`
is public. Only key generation is meant to call `secret`.
-/
namespace Selection.Toy
open Faest Scheme
open Faest.Prog hiding pure bind

inductive Q (lam h : Nat) where
  | secret
  | mk (ch : BitVec h) (z : GF lam)

abbrev O (lam h : Nat) : Sig := ⟨Q lam h, fun _ => GF lam⟩

def element {S : Sig} (lam : Nat) : Prog S (GF lam) := do pure ⟨← bits lam⟩
def embed {h : Nat} (lam : Nat) (ch : BitVec h) : GF lam := ⟨ch.setWidth lam⟩

variable (lam h k d γ : Nat)

def verChain (pub : GF lam) : List (Fin d) → Bits → Prog (VerSig (O lam h) d γ 1 h) Bits
  | [], v => pure v
  | j :: js, v => .query (.g j (v ++ toBits pub.val)) fun (y : BitVec γ) => verChain pub js (toBits y)

abbrev scheme : Scheme where
  lam := lam
  O := O lam h
  PK := Unit
  Pub := GF lam
  Ch := BitVec h
  Signature := GF lam × Vector (GF lam) k × GF lam
  r := 1
  k := k
  l := 2
  d := d
  γ := γ
  c := 1
  h := h
  gen := .query .secret fun w => pure ((), #v[w])
  pre _ w := do
    let r ← element lam
    let a ← vec (element lam) k
    .query (.mk 0 r) fun pub => pure (pub, a, #v[r, w[0]])
  link _ pub _ v := v ++ toBits pub.val
  place j x := x.take (if j = 0 then k * lam else γ)
  place_link _ _ _ _ _ e := List.take_left' e
  sel R := pure (some R[0])
  sel_det _ := trivial
  rows ch := [#v[1, embed lam ch]]
  enc pub a _ _ z := pure (pub, a, z.headD 0)
  verify _ _ σ := do
    let v ← verChain lam h d γ σ.1 (List.finRange d) (vecBits σ.2.1)
    .query (.last (v ++ toBits σ.1.val) 0) fun (ch : BitVec h) =>
      .query (.other (.mk ch σ.2.2)) fun (y : GF lam) => pure (decide (y = σ.1))

variable {lam h k d γ}

def world (w : GF lam) (E : GF lam → GF lam) : (scheme lam h k d γ).Others
  | .secret => w
  | .mk ch z => E (z + embed lam ch * w)

/-- The mean over uniform `w` and uniform affine `E`. -/
def mean (F : (scheme lam h k d γ).Others → Rat) : Rat :=
  (element lam).expect fun w => (element lam).expect fun u => (element lam).expect fun v =>
    F (world w fun x => u * x + v)

def isSecret : Q lam h → Bool | .secret => true | _ => false
def isMk : Q lam h → Bool | .mk .. => true | _ => false

def sim : (scheme lam h k d γ).Simulator := fun _ ch => do
  let z ← element lam
  let a ← vec (element lam) k
  .query (.mk (ch.getD 0) z) fun pub => pure (pub, a, ch.elim [] fun _ => [z])

/-- A simulator whose outputs are unrelated, and a test of the verifier's equation. -/
def farSim : (scheme lam h k d γ).Simulator := fun _ _ => do
  pure (← element lam, ← vec (element lam) k, [0])

def testEquation : (scheme lam h k d γ).Distinguisher
  | _, [(R, pub, _, [z])] => .query (.mk R[(0 : Fin 1)] z) fun (y : GF lam) => pure (decide (y = pub))
  | _, _ => pure false

/-- Sign with the key. -/
def signer (μ : Bits) (_ : Unit) : Prog (scheme lam h k d γ).All (Bits × (scheme lam h k d γ).Signature) := do
  let S := scheme lam h k d γ
  let (pk, w) ← S.others S.gen
  pure (μ, ← S.fin (← S.others (S.pre pk w)) μ)

/-- Ask for an opening at `μ` and offer it for `μ'`. -/
def transfer (pub : GF lam) (μ μ' : Bits) : Prog (scheme lam h k d γ).PreSig (Bits × (scheme lam h k d γ).Signature) :=
  .query (.fin 0 μ) fun
    | some (a, z) => pure (μ', pub, a, z.headD 0)
    | none => pure (μ', pub, .replicate k 0, 0)

def replay (μ : Bits) : (scheme lam h k d γ).PreForger := fun _ => .query (.pre false) fun pub => transfer pub μ μ

/-- Search for two strings with one challenge, guessing that `ι` is the public part alone. -/
def search (pub : GF lam) : Nat → List (BitVec h × Bits) →
    Prog (scheme lam h k d γ).PreSig (Bits × (scheme lam h k d γ).Signature)
  | 0, _ => transfer pub [] []
  | m + 1, seen =>
    let μ := List.replicate m true
    .query (.fn (.last (toBits pub.val) μ (0 : Fin 1))) fun (ch : BitVec h) =>
      match seen.lookup ch with
      | some μ' => transfer pub μ μ'
      | none => search pub m ((ch, μ) :: seen)

def birthday (m : Nat) : (scheme lam h k d γ).PreForger := fun _ => .query (.pre false) fun pub => search pub m []

/-- Sign with the key in the game with presignatures. -/
def preSigner (μ : Bits) : (scheme lam h k d γ).PreForger := fun pk =>
  (signer μ pk).lift fun q => ask (S := (scheme lam h k d γ).PreSig) (.fn q)

/-- Open two presignatures, try the first one again and one that does not exist, and verify. -/
def twoSessions (μ₀ μ₁ : Bits) : Prog (scheme lam h k d γ).All Bool := do
  let S := scheme lam h k d γ
  let (pk, w) ← S.others S.gen
  let calls : Prog S.PreSig _ :=
    .query (.pre false) fun pub₀ => .query (.pre false) fun pub₁ => .query (.fin 1 μ₁) fun y₁ => .query (.fin 0 μ₀) fun y₀ =>
      .query (.fin 0 μ₁) fun again => .query (.fin 2 μ₁) fun absent => pure (pub₀, pub₁, y₀, y₁, again, absent)
  match (← calls.simulate (S.preOracles pk w) {}).1 with
  | (pub₀, pub₁, some (a₀, [z₀]), some (a₁, [z₁]), none, none) =>
    pure ((← S.check pk μ₀ (pub₀, a₀, z₀)) && (← S.check pk μ₁ (pub₁, a₁, z₁)))
  | _ => pure false

/-- Sign only if the last hash differs at two strings. -/
def signIfApart (pk : Unit) : Prog (scheme lam h k d γ).All (Bits × (scheme lam h k d γ).Signature) :=
  .query (.last [] [] (0 : Fin 1)) fun (y : BitVec h) => .query (.last [] [true] (0 : Fin 1)) fun (y' : BitVec h) =>
    if y = y' then pure ([], 1, .replicate k 0, 0) else signer [] pk

end Toy
open Faest Scheme Toy

/-- The hypotheses of `PreFromKeyOnly` and `StringsFromMessages` hold, with a perfect simulator. -/
def ToyHypotheses : Prop := ∀ lam h k d γ w E,
  let S := scheme lam h k d γ
  S.Unpredictable (world w E) sim (1 / 2 ^ (k * lam)) ∧ (∀ n D, S.advZk (world w E) sim n D = 0) ∧ S.IgnoresString

/-- Signatures verify, so both key-only games are won with the key. A signature on a string sent to `Fin` does not win
the game with presignatures. -/
def ToyWins : Prop := ∀ lam h k d γ w E μ,
  let S := scheme lam h k d γ
  S.probROM (world w E) (S.nmaGame (signer μ)) = 1 ∧
  (∀ n, S.probMsgROM n (world w E) (S.nmaMsgGame n (S.msgForger n (signer μ))) = 1) ∧
  S.probROM (world w E) (S.preGame (replay μ)) = 0

/-- The oracles answer as described, and the bounds on calls count what they name. -/
def ToyOracles : Prop := ∀ lam h k d γ w E μ μ',
  let S := scheme lam h k d γ
  S.probROM (world w E) (twoSessions μ μ') = 1 ∧
  S.probROM (world w E) (S.preGame (preSigner μ)) = 1 ∧ S.Bounded (preSigner μ) (d + 1) 0 ∧
  ¬S.Bounded (preSigner μ) d 0 ∧ S.Bounded (replay μ) 0 1 ∧ ¬S.Bounded (replay μ) 0 0 ∧
  S.Strings (signer μ ()) [] 1 ∧ ¬S.Strings (signer μ ()) [] 0 ∧
  S.Strings (signIfApart ()) [] 2 ∧ ¬S.Strings (signIfApart ()) [] 1

def ToyDigestCalls : Prop := ∀ lam h k d γ n μ,
  let B := (scheme lam h k d γ).msgForger n (signer μ) ()
  ¬B.AtMost MsgQ.isDigest 0 ∧ ¬B.AtMost (MsgQ.calls Query.isHash) d ∧
  ¬B.AtMost (MsgQ.calls (Query.otherIn isSecret)) 0

def ToyFarSimulator : Prop := ∀ lam h k d γ w E,
  let S := scheme lam h k d γ
  S.Unpredictable (world w E) farSim (1 / 2 ^ (k * lam)) ∧
  S.advZk (world w E) farSim 1 testEquation = 1 - 1 / 2 ^ lam

/-- Key-only forgery is hard with one call of `mk` and none of `secret`. -/
def ToyKeyOnly : Prop := ∀ h k d γ, h ≤ 128 →
  let S := scheme 128 h k d γ
  ∀ (B : Unit → Prog S.All (Bits × S.Signature)) (q : Nat), (B ()).AtMost Query.isLast q →
    (B ()).AtMost (Query.otherIn isMk) 1 → (B ()).AtMost (Query.otherIn isSecret) 0 →
    mean (fun f => S.probROM f (S.nmaGame B)) ≤ (q + 1) / 2 ^ h + (q + 2) / 2 ^ 128

/-- With a hidden value of 256 bits, one presignature does not help a forger that calls neither `mk` nor `secret`. -/
def ToyHidden : Prop := ∀ h, h ≤ 128 →
  let S := scheme 128 h 2 0 0
  ∀ (A : S.PreForger) (q : Nat), S.Bounded A q 1 → (A ()).AtMost PreQ.isOther 0 →
    mean (fun f => S.probROM f (S.preGame A)) ≤ (q + 1) / 2 ^ h + (q + 2) / 2 ^ 128 + (q + 1) / 2 ^ 256

/-- If the hidden value is empty, or the last `g_j` has no output, a birthday search wins, while by `ToyKeyOnly`
key-only forgery with as many calls has probability at most `1/60`. So both parts of `guessTerm` are needed. -/
def ToyPublic : Prop := ∀ k d γ, (if d = 0 then k = 0 else γ = 0) →
  let S := scheme 128 16 k d γ
  S.Bounded (birthday 1024) 1024 1 ∧ (birthday 1024 () : Prog S.PreSig _).AtMost PreQ.isOther 0 ∧
  (∀ w E, 999 / 1000 ≤ S.probROM (world w E) (S.preGame (birthday 1024))) ∧
  mean (fun f => S.probROM f (S.nmaGame (S.nmaForger sim (birthday 1024)))) ≤ 1 / 60

/-- The term for collisions of `H₀` is needed. -/
def ToyCollision : Prop := ∀ lam h k d γ, 0 < lam →
  let S := scheme lam h k d γ
  S.probROM (world 0 id) (S.nmaGame signIfApart) = 1 - 1 / 2 ^ h ∧
  S.probMsgROM 0 (world 0 id) (S.nmaMsgGame 0 (S.msgForger 0 signIfApart)) = 0

/-- `IgnoresString` is needed: a verifier that accepts the empty string only. -/
def ToyReadsString : Prop := ∀ lam h k d γ n, 0 < n →
  let S := { scheme lam h k d γ with verify := fun _ μ _ => pure μ.isEmpty }
  ∀ f, S.probROM f (S.nmaGame fun _ => pure ([], 0, .replicate k 0, 0)) = 1 ∧
  ∀ B, S.probMsgROM n f (S.nmaMsgGame n B) = 0

end Selection
