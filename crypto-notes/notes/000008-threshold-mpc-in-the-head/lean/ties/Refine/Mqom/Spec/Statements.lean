import Rust.Mqom.Funs
import Refine.Mqom.Spec.Wire
import Standards.Fips202.Lemmas
/-!
# The crate mqom, as translated, computes `Mqom.scheme`

`f x = ok y` says that the call returns `y`, without a panic or an overflow.
-/
namespace Refine.Mqom
open Aeneas Aeneas.Std Result Faest Selection Selection.Mqom TfCore mqom
open scoped Standards
open Standards.Fips202 (KECCAK_p absorb)
variable {P : Params}

/-- The two parameter sets of the crate. -/
inductive Set : Params → params.Params → Prop where
  | fast : Set .fast params.FAST
  | short : Set .short params.SHORT

abbrev Digest := Std.Array U8 32#usize

def dig (d : Digest) : BitVec 256 := ofBits 256 (bits d.val)
def pkOf (P : Params) (k : keys.PublicKey) : PK P := .parse P (bits k.seed.val) (bits k.y.val)
def keyOf (x : Digest) : Vector K 2 := #v[blockAt (bits x.val) 0, blockAt (bits x.val) 1]
def pair (a : Std.Array K 2#usize) : K × K := (a.val[0]!, a.val[1]!)

/-- A field element as the crate holds it. -/
def word (a : L P) : U16 := ⟨a.val.setWidth 16⟩
/-- The list holds the `n` elements `g 0, g 1, …`. -/
def Words (l : List U16) (n : Nat) (g : Nat → L P) : Prop := l = tab n fun i => word (g i)
/-- The layout of `Vectors`: coordinate 0 of each of `count` vectors, then coordinate 1, and so on. -/
def Lanes (l : List U16) (count : Nat) (v : Nat → Vector (L P) P.n) : Prop :=
  Words l (64 * count) fun t => (v (t % count)).getD (t / count) 0

/-- The sponge has absorbed `x`: all whole blocks, and the rest without the permutation. -/
def Absorbed (s : hash.Sponge) (x : Bits) : Prop :=
  8 * s.position.val = x.length % 1344 ∧
  s.state.val = words (absorb (KECCAK_p 1600 24) 1344 (by decide) x ^^^
    Vector.ofFn fun i : Fin 1600 => x.getD (x.length / 1344 * 1344 + i) false)

/-- The states of `Hash₁` and `Hash₂` before the hidden value and before `com₂`. -/
def PrefixOf (s : hash.Prefix) (pub : Pub P) : Prop :=
  Absorbed s.answers (toBits 1#8 ++ link 0 pub []) ∧ Absorbed s.identifier (toBits 2#8 ++ link 1 pub [])

/-- What the crate keeps of `pub`. -/
structure PublicOf (s : presignature.Public) (pub : Pub P) : Prop where
  params : Set P s.params
  salt : s.salt = pub.salt
  sums : s.commitment_sums.val.map pair = pub.coms.toList.map fun t => ((t.map (·.1)).sum, (t.map (·.2)).sum)
  corrections : s.corrections.val = pub.aux.toList
  alpha1 : s.alpha1.val = pub.alphas.toList.map (·.2)
  «prefix» : PrefixOf s.prefix pub

/-- The crate puts entry 0 of the table last. -/
def TableOf (s : List K) (x : Vector K P.entries) : Prop := s = x.toList.rotateLeft

structure PresigOf (s : presignature.Presignature) (p : (scheme P).Presig) : Prop where
  «public» : PublicOf s.public p.1
  hidden : s.hidden.val = p.2.1.toList
  table : TableOf s.table.val p.2.2

def ChallengeOf (id : Digest) : Option challenge.Challenge → Option (scheme P).Ch → Prop
  | none, none => True
  | some c, some ch => c.id = id ∧ c.nonce.bv = ch.1 ∧ c.hidden.val.map (·.val) = ch.2.toList.map (·.toNat)
  | _, _ => False

/-! ## The single signer -/

def Generates : Prop := ∀ P p D x seed, Set P p → ∃ sk, keys.SecretKey.new p x seed = ok sk ∧
  sk.x = x ∧ sk.public.params = p ∧ Gives D ((scheme P).others (publicKey (keyOf x) (dig seed))) (pkOf P sk.public)

def EncodesKeys : Prop := ∀ P (k : keys.PublicKey), Set P k.params → ∃ b, k.to_bytes = ok b ∧
  bits b.val = (pkOf P k).bits ∧ keys.PublicKey.from_bytes k.params b = ok k

/-- `sign_with` panics if no counter is admissible. -/
def Signs : Prop := ∀ P (sk : keys.SecretKey) D seed salt (msg : Slice U8), Set P sk.public.params → ∃ σ,
  Gives D (signWith (pkOf P sk.public) (keyOf sk.x) seed salt (bits msg.val)) σ ∧
  match σ with
  | some σ => ∃ b, sk.sign_with seed salt msg = ok b ∧ bits b.val = σ.bits
  | none => sk.sign_with seed salt msg = fail .panic

def Verifies : Prop := ∀ P (k : keys.PublicKey) D (msg sig : Slice U8), Set P k.params → ∃ b,
  k.verify msg sig = ok b ∧
  Gives D (do (scheme P).check (pkOf P k) (← digest P (bits msg.val)) (Signature.parse P (bits sig.val))) b

/-- The crate's verifier accepts the crate's signatures. -/
def SignaturesVerify : Prop := ∀ P p x seed sk coins salt msg b, Set P p → keys.SecretKey.new p x seed = ok sk →
  sk.sign_with coins salt msg = ok b → sk.public.verify msg b.deref = ok true

/-! ## The two steps -/

def Digests : Prop := ∀ P D (msg : Slice U8), ∃ μ, hash.message msg = ok μ ∧ Gives D (digest P (bits msg.val)) (bits μ.val)

def Presigns : Prop := ∀ P (sk : keys.SecretKey) D salt (roots : Vector K P.tau) (r : Slice K),
  Set P sk.public.params → r.val = roots.toList → ∃ s p, sk.presign r salt = ok s ∧
  Gives D ((scheme P).others (preFrom (pkOf P sk.public) (keyOf sk.x) salt roots)) p ∧ PresigOf s p

def Finishes : Prop := ∀ P D pk w salt roots (p : (scheme P).Presig) s (μ : Digest),
  Gives D ((scheme P).others (preFrom pk w salt roots)) p → PresigOf s p → ∃ b σ,
  s.finish μ = ok b ∧ Gives D ((scheme P).fin p (bits μ.val)) σ ∧ b.map (bits ·.val) = σ.map Signature.bits

/-! ## The parts that the two rounds and the coordinator call -/

def StoresPublic : Prop := ∀ P (k : keys.PublicKey) (pub : Pub P) (leaves : Slice U8) (aux : alloc.vec.Vec K)
    (com₁ : Slice Digest) (answers : Slice K), Set P k.params → pub.pk = pkOf P k →
  bits leaves.val = pub.coms.toList.flatMap (·.toList.flatMap pairBits) → aux.val = pub.aux.toList →
  com₁.val.map dig = pub.com₁.toList → answers.val = pub.alphas.toList.flatMap (fun a => [a.1, a.2]) →
  ∃ s, presignature.Public.new k pub.salt leaves aux com₁ answers = ok s ∧ PublicOf s pub

def EncodesPublic : Prop := ∀ P s (pub : Pub P), PublicOf s pub → ∃ b, s.to_bytes = ok b ∧
  presignature.Public.from_bytes s.params b.deref = ok (some s)

/-- Any string of the right length is read, and `encode` then returns on any hidden value and any selected values. -/
def ReadsPublic : Prop := ∀ P p (b : Slice U8), Set P p → ∃ o, presignature.Public.from_bytes p b = ok o ∧
  (o = none ↔ b.val.length ≠ 16 * (4 * P.tau - 1) + 400) ∧ ∀ s, o = some s →
  (∀ hidden μ, ∃ id, s.prefix.signature_id hidden μ = ok id) ∧
  ∀ hidden id c (ch : (scheme P).Ch) (y : Slice K), ChallengeOf id (some c) (some ch) → y.val.length = P.tau * P.ell →
  ∃ σ, s.encode hidden c y = ok σ

/-- A signer's stored states are read, whatever they hold. -/
def ReadsPrefix : Prop := ∀ P p b, Set P p → ∃ s, hash.Prefix.from_bytes p b = ok s ∧
  ∀ hidden μ, ∃ id, s.signature_id hidden μ = ok id

/-- The row and the challenge of `Fin`. -/
def Challenges : Prop := ∀ P p D s (pub : Pub P) (a : Vector K 4) hidden (μ : Digest), Set P p → PrefixOf s pub →
  hidden.val = a.toList → ∃ id c ch, s.signature_id hidden μ = ok id ∧ challenge.Challenge.find p id = ok c ∧
  Gives D ((scheme P).challenge pub a (bits μ.val)) (#v[dig id], ch) ∧ ChallengeOf id c ch

/-- `φ_ch` of any table, so also of a share of one. -/
def Selects : Prop := ∀ P p id c (ch : (scheme P).Ch) (table : Slice K) x, Set P p → ChallengeOf id (some c) (some ch) →
  TableOf table.val x → ∃ y, tree.select p c.hidden.deref table = ok y ∧ y.val = (scheme P).phi (some ch) x

/-- `enc` on the values that the challenge selects from the table of `Pre`. -/
def Encodes : Prop := ∀ P D pk w salt roots (p : (scheme P).Presig) s hidden id c ch μ (y : Slice K),
  Gives D ((scheme P).others (preFrom pk w salt roots)) p → PublicOf s p.1 → hidden.val = p.2.1.toList →
  Gives D ((scheme P).others ((scheme P).sel #v[dig id])) (some ch) → ChallengeOf id (some c) (some ch) →
  y.val = (scheme P).phi (some ch) p.2.2 → ∃ b σ, s.encode hidden c y = ok b ∧
  Gives D ((scheme P).others ((scheme P).enc p.1 p.2.1 μ #v[dig id] y.val)) (some σ) ∧ bits b.val = σ.bits

end Refine.Mqom
